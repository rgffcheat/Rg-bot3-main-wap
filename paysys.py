"""
PAYMENT SYSTEM  (Settings -> Payment System) - ONE of these is ON at a time:

  PAYTM GATEWAY  your payment-gateway website (API docs: POST /api/v1/payment/create, GET /api/v1/payment/status/<id>).
                 The bot needs only  Server URL + API token. Paytm MID / UPI ID / shop name are saved on the gateway site.
                 The QR is made from the upi_uri the gateway returns; the bot polls the status and delivers the key /
                 credits the wallet only when status == SUCCESS and the amount matches.

  FAMPAY         Gmail + 16-letter Gmail App Password + UPI ID + Shop name (unchanged): QR from your UPI ID, payment
                 detected from the "money received" e-mail (sender 'fam', DKIM pass, one mail pays ONE order).

Both: the QR lives for the "Payment valid for (minutes)" setting, then the bot sends PAYMENT EXPIRED.
Same functions as before:  configured()  gateway_name()  create()  check()  connect_test()
"""
import re, time, email, random, hashlib, json, imaplib, threading, requests
from decimal import Decimal
from datetime import datetime, timezone, timedelta
from urllib.parse import quote
from email.header import decode_header, make_header
from email.utils import parsedate_to_datetime
import db

UPI_RE = re.compile(r"^[\w.\-]{2,}@[A-Za-z0-9]{2,}$")
GMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
_AMT = re.compile(r"(?:₹|Rs\.?|INR)\s*([0-9][0-9,]*(?:\.[0-9]{1,2})?)", re.I)
_UTR = re.compile(r"\b(\d{12})\b")
_MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
STATE = {"fp_err": "", "gw_err": "", "fp_last": 0.0}      # shown in Settings


# ------------------------------------------------------------------ settings
def _g(k):
    return (db.get(k) or "").strip()


def active():
    """'paytm' | 'fampay' | '' - the ON one, only if its details are complete"""
    a = _g("ps_active")
    if a == "paytm":                      # old "Paytm" setting = the Paytm gateway now
        a = "gateway"
    if a == "gateway" and _gw_base() and _g("ps_gw_token"):
        return "gateway"
    if a == "fampay" and GMAIL_RE.match(_g("ps_fp_gmail")) and len(_pw()) == 16 and UPI_RE.match(_g("ps_fp_upi")):
        return "fampay"
    return ""


def configured():
    return bool(active())


def gateway_name():
    return active() or _g("ps_active") or "paytm"


def _pw():
    return re.sub(r"\s", "", _g("ps_fp_pw"))


def shop():
    return _g("ps_fp_shop") or db.brand()


# ------------------------------------------------------------------ GATEWAY (your own payment-gateway website: URL + API token)
# The gateway site holds the Paytm / FamPay details and does the checking from ITS server, so Paytm's HTTP 403 block
# on the bot's server no longer matters. The bot only needs  Gateway URL + API token  (+ which gateway: paytm / fampay).
_gw_tl = threading.local()
_gw_gap = {}


def _gw_base():
    u = _g("ps_gw_url").rstrip("/")
    return u if re.match(r"^https?://[^\s/]+", u) else ""


def _gw_type():
    return "paytm"


def _gw_call(method, path, body=None, timeout=(6, 20)):
    s = getattr(_gw_tl, "s", None)
    if s is None:
        s = _gw_tl.s = requests.Session()
    hdr = {"X-API-Key": _g("ps_gw_token"), "Accept": "application/json", "User-Agent": "RGBot/1.0"}
    url = _gw_base() + path
    try:
        if method == "POST":
            r = s.post(url, json=body or {}, headers=hdr, timeout=timeout)
        else:
            r = s.get(url, headers=hdr, timeout=timeout)
    except requests.RequestException as e:
        raise RuntimeError("Cannot reach your gateway: " + str(e)[:90])
    try:
        j = r.json()
    except ValueError:
        j = None
    if not isinstance(j, dict):
        raise RuntimeError("Gateway sent a page instead of data (HTTP %d) - check the Gateway URL." % r.status_code)
    if r.status_code == 401:
        raise RuntimeError("Invalid API token (gateway said 401).")
    if r.status_code == 403:
        raise RuntimeError("Gateway: " + str(j.get("error") or "forbidden (plan / gateway not allowed)")[:120])
    if r.status_code >= 400:
        raise RuntimeError("Gateway error %d: %s" % (r.status_code, str(j.get("error") or j.get("message") or "")[:120]))
    return j


def _gw_create(pay_no, amount):
    amt = round(float(amount), 2)
    j = _gw_call("POST", "/api/v1/payment/create", {"amount": amt, "order_id": pay_no, "gateway": _gw_type()})
    if not j.get("success"):
        raise RuntimeError(str(j.get("error") or "gateway refused")[:120])
    uri = j.get("upi_uri") or ""
    purl = j.get("payment_url") or ""
    if not uri and not purl:
        raise RuntimeError("Gateway sent no QR / payment link - is Paytm set up and enabled on the gateway site?")
    return {"ok": True, "upi_uri": uri, "pay_url": "" if uri else purl, "ref": str(j.get("pay_id") or pay_no),
            "pay_amount": round(float(j.get("amount") or amt), 2), "err": ""}


def _gw_check(p):
    now = time.time()
    if now - _gw_gap.get(p["pay_no"], 0) < 2:
        return "pending", "", 0.0
    _gw_gap[p["pay_no"]] = now
    if len(_gw_gap) > 3000:
        _gw_gap.clear()
    try:
        j = _gw_call("GET", "/api/v1/payment/status/" + quote(p["pay_no"], safe=""), timeout=(5, 12))
        STATE["gw_err"] = ""
    except Exception as e:
        STATE["gw_err"] = str(e)[:200]
        return "pending", "", 0.0
    st = str(j.get("status", "")).upper()
    if st == "FAILED":
        return "failed", "", 0.0
    if st != "SUCCESS":
        return "pending", "", 0.0
    want = Decimal(str(p["pay_amount"] or p["amount"])).quantize(Decimal("0.01"))
    try:
        got = Decimal(str(j.get("amount", "0"))).quantize(Decimal("0.01"))
    except Exception:
        return "pending", "", 0.0
    if got != want:                           # never auto-complete a different amount (admin can approve by hand)
        return "pending", "", 0.0
    return "paid", str(j.get("transaction_id") or j.get("pay_id") or ""), float(got)


def _gw_test():
    if not _gw_base():
        return False, "Enter the server link (https://your-bot.onrender.com)."
    if not _g("ps_gw_token"):
        return False, "Paste the API token (gateway site -> API Keys)."
    try:
        a = _gw_call("GET", "/api/v1/account")
        g = _gw_call("GET", "/api/v1/gateways")
    except Exception as e:
        return False, str(e)[:260]
    me = {x.get("gateway"): x for x in (g.get("gateways") or []) if isinstance(x, dict)}.get(_gw_type())
    if not me or not me.get("enabled"):
        return False, ("Gateway reached (account %s) but the %s gateway is not set up / not enabled on it. "
                       "Open the gateway site -> Gateways -> %s -> save -> Enable.") % (a.get("username", "?"), _gw_type().upper(), _gw_type().upper())
    return True, "Gateway connected - account %s - %s is ON. Make a Rs 1 test payment to confirm." % (a.get("username", "?"), _gw_type().upper())


# ------------------------------------------------------------------ FAMPAY (Gmail)
_CREDIT = re.compile(r"(received|credited|paid you|sent you|payment from)", re.I)
_DEBIT = re.compile(r"(debited|you paid|you sent|paid to|sent to)", re.I)
_AMT = re.compile(r"(?:₹|Rs\.?|INR)\s*([\d,]+(?:\.\d{1,2})?)", re.I)
_UTR = re.compile(r"\b(\d{12})\b")
_scan_lock = threading.Lock()
_alloc_lock = threading.Lock()
_conn = {"m": None, "t": 0.0}
_box = {"uidv": None, "last": 0, "items": []}      # parsed credit mails of the last day
_fails = {"n": 0, "until": 0.0}
_seen_ready = {"ok": False}


def _seen_init():
    if _seen_ready["ok"]:
        return
    with db.conn() as c:
        c.execute("CREATE TABLE IF NOT EXISTS ps_seen(msgid TEXT PRIMARY KEY, pay_no TEXT, ts REAL)")
    _seen_ready["ok"] = True


def _mail_text(msg):
    parts = []
    for p in (msg.walk() if msg.is_multipart() else [msg]):
        ct = p.get_content_type()
        if ct not in ("text/plain", "text/html"):
            continue
        try:
            s = p.get_payload(decode=True).decode(p.get_content_charset() or "utf-8", "ignore")
        except Exception:
            continue
        parts.append(re.sub(r"<[^>]+>", " ", s) if ct == "text/html" else s)
    return re.sub(r"\s+", " ", " ".join(parts))


def _parse(raw):
    """a 'money received' mail -> {key, paise, ts, utr}; anything else (debit, fake, other sender) -> None"""
    msg = email.message_from_bytes(raw)
    frm = str(make_header(decode_header(msg.get("From", "")))).lower()
    subj = str(make_header(decode_header(msg.get("Subject", ""))))
    if (_g("ps_fp_sender") or "fam").lower() not in frm:
        return None
    body = subj + " " + _mail_text(msg)
    if not _CREDIT.search(body) or _DEBIT.search(subj):
        return None
    auth = " ".join(msg.get_all("Authentication-Results") or []).lower()
    if "dkim=pass" not in auth:                       # fake / spoofed mail: never counts
        return None
    m = _AMT.search(body)                              # FIRST amount only (later ones can be balances)
    if not m:
        return None
    try:
        paise = int((Decimal(m.group(1).replace(",", "")) * 100).to_integral_value())
        ts = parsedate_to_datetime(msg.get("Date"))
        ts = (ts if ts.tzinfo else ts.replace(tzinfo=timezone.utc)).timestamp()
    except Exception:
        return None
    mid = msg.get("Message-ID") or raw[:200].decode("latin1")
    key = hashlib.sha1(mid.encode()).hexdigest()[:24]
    ut = _UTR.search(body)
    return {"key": key, "paise": paise, "ts": ts, "utr": ut.group(1) if ut else "MSG" + key[:12].upper()}


def _imap():
    m = _conn["m"]
    if m and time.time() - _conn["t"] < 20:
        return m                                       # fresh connection: no extra round trip
    if m:
        try:
            m.noop()
            _conn["t"] = time.time()
            return m
        except Exception:
            _drop()
    m = imaplib.IMAP4_SSL("imap.gmail.com", 993, timeout=20)
    m.login(_g("ps_fp_gmail"), _pw())
    _conn["m"], _conn["t"] = m, time.time()
    return m


def _drop():
    m = _conn["m"]
    _conn["m"] = None
    if m:
        try:
            m.logout()
        except Exception:
            pass


def _fetch_new(m):
    m.select("INBOX", readonly=True)
    try:
        uidv = (m.response("UIDVALIDITY")[1] or [None])[0]
    except Exception:
        uidv = None
    if _box["uidv"] != uidv:
        _box.update(uidv=uidv, last=0, items=[])
    if _box["last"]:
        typ, data = m.uid("SEARCH", None, "UID", f"{_box['last'] + 1}:*")
    else:
        since = (datetime.now(timezone.utc) - timedelta(days=1)).strftime("%d-%b-%Y")
        typ, data = m.uid("SEARCH", None, "SINCE", since)
    uids = sorted(int(x) for x in (data[0].split() if typ == "OK" and data and data[0] else []))
    uids = [u for u in uids if u > _box["last"]][-80:]
    if uids:
        t, d = m.uid("FETCH", ",".join(map(str, uids)), "(BODY.PEEK[])")     # all new mails in ONE request
        for part in (d if t == "OK" and d else []):
            if isinstance(part, tuple) and part[1]:
                r = _parse(part[1])
                if r and all(x["key"] != r["key"] for x in _box["items"]):
                    _box["items"].append(r)
        _box["last"] = max(uids)
    cut = time.time() - 86400
    _box["items"] = [x for x in _box["items"] if x["ts"] >= cut]


def _scan(force=False):
    """read the Gmail ONCE for every open order. Never raises."""
    now = time.time()
    if not force and (now - STATE["fp_last"] < 0.8 or now < _fails["until"]):
        return
    if not _scan_lock.acquire(blocking=False):           # someone is already reading: use their result
        return
    try:
        STATE["fp_last"] = time.time()
        _seen_init()
        try:
            _fetch_new(_imap())
        except (imaplib.IMAP4.abort, OSError):           # connection dropped: reconnect once
            _drop()
            _fetch_new(_imap())
        _fails.update(n=0, until=0.0)
        STATE["fp_err"] = ""
    except imaplib.IMAP4.error:
        _drop()
        _fails["n"] += 1
        _fails["until"] = time.time() + min(60, _fails["n"] * 5)
        STATE["fp_err"] = "Gmail login failed - check Gmail / 16-letter app password / IMAP enabled."
    except Exception as e:
        _drop()
        _fails["n"] += 1
        _fails["until"] = time.time() + min(60, _fails["n"] * 5)
        STATE["fp_err"] = "Gmail check error: " + str(e)[:100]
    finally:
        _scan_lock.release()


def _fp_check(p):
    _scan()
    _seen_init()
    want = int((Decimal(str(p["pay_amount"] or p["amount"])) * 100).to_integral_value())
    lo = (p["created"] or 0) - 30
    for x in sorted(list(_box["items"]), key=lambda r: r["ts"]):
        if x["paise"] == want and x["ts"] >= lo:
            try:
                with db.conn() as c:                       # a mail can pay ONE order only
                    got = c.execute("INSERT OR IGNORE INTO ps_seen(msgid,pay_no,ts) VALUES(?,?,?)",
                                    (x["key"], p["pay_no"], time.time())).rowcount
            except Exception:
                return "pending", "", 0.0
            if got:
                return "paid", x["utr"], want / 100
    return "pending", "", 0.0


def _fp_amount(base_paise, pay_no):
    """first free amount: exact, then +1 paise, +2 ... so two open orders never share one amount"""
    with db.conn() as c:
        rows = c.execute("SELECT amount, pay_amount FROM pay_orders WHERE status='pending' AND method='qr' AND pay_no<>?",
                         (pay_no,)).fetchall()
    used = {int((Decimal(str(r["pay_amount"] or r["amount"])) * 100).to_integral_value()) for r in rows}
    for i in range(0, 80):
        if base_paise + i not in used:
            return base_paise + i
    return None


# ------------------------------------------------------------------ public API (same as the old gateway.py)
def create(pay_no, amount, user, return_url="", webhook_url=""):
    """Returns {"ok","upi_uri","pay_url","ref","pay_amount","err"}"""
    a = active()
    if not a:
        return {"ok": False, "err": "Payment System is not set up (Settings -> Payment System)."}
    try:
        if a == "gateway":
            res = _gw_create(pay_no, amount)
            db.pay_update(pay_no, gw_ref=res["ref"], pay_amount=res["pay_amount"])
            return res
        with _alloc_lock:
            base = int((Decimal(str(amount)) * 100).to_integral_value())
            paise = _fp_amount(base, pay_no)
            if paise is None:
                return {"ok": False, "err": "Too many open payments for this amount, try again in a minute."}
            pay_amt = paise / 100
            db.pay_update(pay_no, pay_amount=pay_amt)       # reserve it before the lock opens
        uri = (f"upi://pay?pa={quote(_g('ps_fp_upi'))}&pn={quote(shop())}&am={pay_amt:.2f}&cu=INR&tn={quote(pay_no)}")
        return {"ok": True, "upi_uri": uri, "pay_url": "", "ref": pay_no, "pay_amount": pay_amt, "err": ""}
    except Exception as e:
        return {"ok": False, "err": "Payment System error: " + str(e)[:100]}


def check(pay_no):
    """Returns ("paid"|"pending"|"failed", txn_id, amount). Never raises."""
    try:
        p = db.pay_get(pay_no)
        if not p:
            return "pending", "", 0.0
        if p["status"] == "paid":
            return "pending", "", 0.0
        a = active()
        if a == "gateway":
            return _gw_check(p)
        if a == "fampay":
            return _fp_check(p)
    except Exception:
        pass
    return "pending", "", 0.0


def connect_test():
    """'Save & Connect' button. Returns (ok, message)."""
    a = _g("ps_active")
    if a in ("gateway", "paytm"):
        return _gw_test()
    if a == "fampay":
        if not GMAIL_RE.match(_g("ps_fp_gmail")):
            return False, "FamPay: enter your Gmail."
        if len(_pw()) != 16:
            return False, "FamPay: the Gmail app password must be 16 letters/digits."
        if not UPI_RE.match(_g("ps_fp_upi")):
            return False, "FamPay: enter a valid UPI ID (name@bank)."
        try:
            m = imaplib.IMAP4_SSL("imap.gmail.com", 993, timeout=15)
            m.login(_g("ps_fp_gmail"), _pw())
            m.logout()
        except imaplib.IMAP4.error:
            return False, "Gmail login failed. Check the Gmail, the 16-letter app password and that IMAP is enabled."
        except Exception as e:
            return False, "Could not reach Gmail: " + str(e)[:100]
        _drop()
        _box.update(uidv=None, last=0, items=[])
        _fails.update(n=0, until=0.0)
        return True, f"FamPay connected · Gmail OK · UPI {_g('ps_fp_upi')}"
    return False, "Choose Paytm Gateway or FamPay as ON first."


def status_line():
    a = active()
    err = STATE["gw_err"] if a == "gateway" else (STATE["fp_err"] if a == "fampay" else "")
    return a, err
