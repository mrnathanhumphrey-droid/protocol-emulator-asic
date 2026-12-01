"""recall_arm -- held-out recall of the order-and-bounds golden (Wilson's item 3, 11-24).

Wilson: "the golden never emits an order or bound that a real transaction violates. Recall on
held-out real transactions is 1.00 on every protocol and every seed tried."

Moved from the 11-17 model study (scratch hsearch/study.py), made deterministic: fixed seeds,
every set / dict iterated in sorted order (PYTHONHASHSEED-independent). Captures are generated
from the protocol definitions at message level; each generator's transaction strings are the
truth (a regular language over one-letter message kinds, recorded in PROTOS).

  learn(flat, alpha)  every ordered pair of kinds, both operators, through golden.infer on the
                      FLAT capture (the golden sees no transaction boundaries, as on a wire)
  breaks(stmt, s)     does one held-out transaction violate an emitted ORDER statement (the
                      golden's own pairing: nth-to-nth for `->`, next-in-alphabet for `|>`)
  recall              held-out positives no ORDER statement breaks / held-out positives
  rejection           held-out negatives (mutants the truth rejects) some ORDER breaks / negatives
"""
from __future__ import annotations

import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import golden as G  # noqa: E402

SEEDS = (1, 2, 3, 4, 5)
N_CAPTURE, N_HELD, N_NEG = 120, 300, 300
LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def g_uart(r):
    return [("C", 0), ("K", r.randint(20, 40))]


def g_spi(r):
    return ([("F", 0), ("M", r.randint(4, 8))] + [("D", r.randint(16, 18))
                                                  for _ in range(r.randint(1, 4))]
            + [("R", r.randint(4, 8))])


def g_i2c(r):
    s = [("S", 0), ("A", r.randint(36, 40)), ("G", r.randint(36, 40))]
    if r.random() < 0.5:     # read: repeated start, address+R, bytes
        s += [("T", r.randint(10, 14)), ("B", r.randint(36, 40))]
        s += [("Q", r.randint(36, 40)) for _ in range(r.randint(1, 3))]
    else:                    # write: bytes
        s += [("W", r.randint(36, 40)) for _ in range(r.randint(1, 3))]
    return s + [("P", r.randint(8, 12))]


def g_usb(r):
    k = r.choice("OIS")
    if k == "I":             # IN: device answers DATA (host ACKs) or NAK
        return ([("I", 0), ("D", r.randint(14, 30)), ("A", r.randint(14, 30))]
                if r.random() < 0.7 else [("I", 0), ("N", r.randint(14, 30))])
    end = "A" if k == "S" or r.random() < 0.7 else "N"   # OUT / SETUP: DATA, then ACK / NAK
    return [(k, 0), ("D", r.randint(4, 8)), (end, r.randint(14, 30))]


def g_modbus(r):
    """foreign: request, then a response, an exception, or silence and a retry (<= 2 retries)"""
    s = [("Q", 0)]
    for _ in range(2):
        if r.random() < 0.25:
            s.append(("Q", r.randint(200, 260)))
        else:
            break
    s.append(("R" if r.random() < 0.8 else "E", r.randint(40, 120)))
    return s


#: name -> (alphabet, truth regex, generator); insertion order is the report order
PROTOS = {
    "uart":   ("CK", r"CK", g_uart),
    "spi":    ("FMDR", r"FMD{1,4}R", g_spi),
    "i2c":    ("SAGTBQWP", r"SAG(TBQ{1,3}|W{1,3})P", g_i2c),
    "usb":    ("OISDAN", r"(IDA|IN|[OS]DA|ODN)", g_usb),
    "modbus": ("QRE", r"Q{1,3}[RE]", g_modbus),
}


def capture(gen, n, r):
    """n transactions with idle gaps -> (flat [(t, kind)], [transaction strings])"""
    t, flat, txs = 0, [], []
    for _ in range(n):
        tx = gen(r)
        t += r.randint(300, 600)
        s = ""
        for k, g in tx:
            t += g
            flat.append((t, k))
            s += k
        txs.append(s)
    return flat, txs


def negatives(alpha, truth, pos, r, n):
    """mutants of positives (swap / drop / insert / substitute) that the truth rejects, sorted"""
    rx = re.compile(truth)
    out = set()
    tries = 0
    while len(out) < n and tries < 50 * n:
        tries += 1
        s = list(r.choice(pos))
        m = r.randrange(4)
        i = r.randrange(len(s))
        if m == 0 and len(s) > 1:
            j = min(i + 1, len(s) - 1)
            s[i], s[j] = s[j], s[i]
        elif m == 1 and len(s) > 1:
            del s[i]
        elif m == 2:
            s.insert(i, r.choice(alpha))
        else:
            s[i] = r.choice(alpha)
        w = "".join(s)
        if not rx.fullmatch(w):
            out.add(w)
    return sorted(out)


def _k(c):
    return G.key("Byte", LETTERS.index(c))


def learn(flat, alpha):
    """-> [record] for every ordered pair of distinct kinds, both operators (golden.infer)"""
    ev = {}
    for t, c in flat:
        ev.setdefault(_k(c), []).append(t)
    cands = [(_k(a), op, _k(b)) for a in sorted(alpha) for b in sorted(alpha) if a != b
             for op in ("->", "|>")]
    inv = {_k(c): c for c in alpha}
    recs = G.infer(ev, cands, hz=60_000_000)
    for r in recs:
        r["la"], r["lb"] = inv[r["a"]], inv[r["b"]]
    return recs


def breaks(rec, s):
    """does transaction `s` violate ORDER record `rec` (the golden's pairing, per transaction)"""
    a, b = rec["la"], rec["lb"]
    A = [i for i, c in enumerate(s) if c == a]
    B = [i for i, c in enumerate(s) if c == b]
    if rec["op"] == "->":
        return any(tb <= ta for ta, tb in zip(A, B))
    m = sorted([(i, "A") for i in A] + [(i, "B") for i in B])
    return any(x == "A" and j + 1 < len(m) and m[j + 1][1] != "B" for j, (_i, x) in enumerate(m))


def run_one(name, seed):
    """-> dict: recall, rejection, emitted / refused records, broken statements with an example"""
    alpha, truth, gen = PROTOS[name]
    idx = list(PROTOS).index(name)
    flat, _txs = capture(gen, N_CAPTURE, random.Random(1000 * seed + idx))
    _f, held = capture(gen, N_HELD, random.Random(2000 * seed + idx))
    neg = negatives(alpha, truth, held, random.Random(3000 * seed + idx), N_NEG)
    recs = learn(flat, alpha)
    orders = [r for r in recs if r["verdict"] == "ORDER"]
    refused = [r for r in recs if r["verdict"] == "REFUSED"]

    def acc(s):
        return not any(breaks(r, s) for r in orders)
    rec_ = sum(1 for s in held if acc(s)) / len(held)
    rej = sum(1 for s in neg if not acc(s)) / max(len(neg), 1)
    broken = []
    for r in orders:
        bad = [s for s in held if breaks(r, s)]
        if bad:
            broken.append((r, len(bad), bad[0]))
    return {"recall": rec_, "rejection": rej, "orders": orders, "refused": refused,
            "broken": broken, "n_neg": len(neg)}


def stmt(r):
    return "%s %s %s" % (r["la"], r["op"], r["lb"])


def run(seeds=SEEDS, verbose=False):
    """-> (rows [(name, seed, result)], problems [str]): a problem is any seed with recall < 1."""
    rows, probs = [], []
    for name in PROTOS:
        for seed in seeds:
            res = run_one(name, seed)
            rows.append((name, seed, res))
            if res["recall"] < 1.0:
                probs.append("recall %s seed %d: %.2f (%s broken)"
                             % (name, seed, res["recall"],
                                ", ".join("%s by %d e.g. %s" % (stmt(r), n, ex)
                                          for r, n, ex in res["broken"][:3])))
    return rows, probs


def report(rows):
    print("  protocol seed  recall  reject  emitted  refused  broken statements")
    for name, seed, res in rows:
        print("  %-7s  %d    %.2f    %.2f    %3d      %3d    %s"
              % (name, seed, res["recall"], res["rejection"], len(res["orders"]),
                 len(res["refused"]),
                 "; ".join("%s (%d, e.g. %s)" % (stmt(r), n, ex) for r, n, ex in res["broken"])
                 or "-"))


if __name__ == "__main__":
    rows, probs = run()
    report(rows)
    print("recall problems: %d" % len(probs))
