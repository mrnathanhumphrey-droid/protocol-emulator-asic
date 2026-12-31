"""The draw of the flexibility trial. Python 3, standard library only.

  python draw.py <round>       ranks the names in POOL with the randomness of that round of drand's quicknet chain
  python draw.py --time <round>  prints when that round is published

score(name) = sha256(randomness as 64 lower-case hex characters + "|" + name), lowest first.
The first five are the trial. AVR PDI and AVR TPI are siblings: whichever ranks second of the two is skipped.
"""
import datetime, hashlib, json, sys, urllib.request
CHAIN = "52db9ba70e0cc0f6eaf7803dd07447a1f5477735fd3f661792ba94600c84e971"
GENESIS, PERIOD = 1692803367, 3
RELAYS = ("https://api.drand.sh", "https://drand.cloudflare.com")
POOL = ("AM2302", "AVR PDI", "Oregon Scientific", "SD native mode", "S/PDIF", "STM8 SWIM", "USB Power Delivery",
        "Wiegand 26", "UNI/O", "AVR TPI", "IrDA SIR", "HD44780")
DRAWN, SIBLINGS = 5, ("AVR PDI", "AVR TPI")


def when(rnd):
    return datetime.datetime.fromtimestamp(GENESIS + (rnd - 1) * PERIOD, datetime.timezone.utc)


def rank(randomness):
    order = sorted(POOL, key=lambda n: hashlib.sha256((randomness + "|" + n).encode()).hexdigest())
    skipped = max(SIBLINGS, key=order.index)
    return [n for n in order if n != skipped], skipped


def fetch(rnd):
    got = []
    for r in RELAYS:
        q = urllib.request.Request("%s/%s/public/%d" % (r, CHAIN, rnd), headers={"User-Agent": "curl/8"})
        d = json.load(urllib.request.urlopen(q, timeout=20))
        assert d["round"] == rnd and hashlib.sha256(bytes.fromhex(d["signature"])).hexdigest() == d["randomness"]
        got.append(d["randomness"])
    assert len(set(got)) == 1, "the relays disagree"
    return got[0]


if __name__ == "__main__":
    if sys.argv[1] == "--time":
        print(when(int(sys.argv[2])).isoformat())
    else:
        rnd = int(sys.argv[1])
        x = fetch(rnd)
        names, skipped = rank(x)
        print("round", rnd, when(rnd).isoformat(), "\nrandomness", x)
        for i, n in enumerate(names, 1):
            print("%2d  %s%s" % (i, n, "   <- DRAWN" if i <= DRAWN else ""))
        print("skipped as a sibling:", skipped)
