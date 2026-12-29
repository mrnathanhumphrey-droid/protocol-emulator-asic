"""THE WRITTEN BIT LAYOUT CANNOT DRIFT FROM THE ENCODER OR THE RTL.

WHY. docs/ENCODING.md is the written specification of the 512-byte image: every header
and action-word field with its bit range, the RTL line that decodes it, the reserved
values, and a worked decode of a shipped image. Before it, the layout was written only
in code (test/pe_isa.py's HDR_FIELDS / ACT_FIELDS and the RTL's decode slices), and the
one prose description of the header's mode bits called them "header bits 0-1" when they
are bits 0-1 of the `flags` field (header word bit 0 is `order`). A compiler written
from the documents alone would have put HALF_HIGH on the bit-order bit.

THE CHECK, all on the tracked files:
  1. The image table: header region, MAGIC, action region, word stride and word count
     == pe_isa (HDR_REGION, MAGIC, ACT_BASE, ACT_BYTES, STORE_BYTES) == the RTL's own
     localparams (ACT_BASE, BR_NWORDS, HDR_BYTES, ACT_BYTES, 2**AW), evaluated from
     src/pe_engine.v with src/project.v's top-level parameters.
  2. The header and action tables: names, order and widths == pe_isa.HDR_FIELDS /
     ACT_FIELDS; the bit ranges == MSB-first packing, and pe_isa's own `_pack` / `hdr`
     / `act` put each field's bits exactly there (one field at a time, big-endian);
     header `base` is a WORD index (hdr() given byte 32 + 4k writes k).
  3. Every RTL decode a row cites: the cited line (active, not a mutant arm) holds the
     expression and, within 4 lines, the signal; the expression, evaluated with the
     RTL's parameters, selects exactly the row's bits. Same for the flags bits and the
     reused sub-fields (branch target, immediates, W, SHIFTI, WIN).
  4. Coverage: every `hsh_n[...]` / `cur_act[...]` slice on an active line of
     src/pe_engine.v falls inside one documented field (or is a documented reused
     sub-field), and none reads a bit the page says is not decoded (dtol, flags bit 3).
  5. Byte-order anchors in the RTL (header shift, store byte lanes, load-time opcode
     read); the built / reserved / unassigned opcode sentence == pe_isa.BUILT_OPS ==
     project.v BUILT_OPS; the W range == BR_W_MIN / BR_W_MAX; the filler == STORE_FILLER.
  6. The worked example: each block's bytes, binary, and per-field bits / binary /
     value == test/uart_tx_image.hex decoded with the page's own ranges.
  7. docs/ISA.md's header and action tables == this page's (bits, field, width).
  8. Every `src/<file>:<line>` citation on the page names an existing line of the
     shipped design (not a mutant arm). The prose of sections 5-6 is not otherwise checked.

MUST-FIRES: a wrong `base` range in a temp copy of the page; a wrong `count` range; a
cited line moved; a worked-example value changed; the RTL `count` slice moved; pe_isa's
header field order swapped; an RTL read of the undecoded dtol bits; HALF_HIGH typed at
header bit 0 (the old prose error).
                                              token: GATE encoding-doc: PASSED
"""
import os
import re
import sys
import tempfile

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "test"))
import pe_isa                                           # noqa: E402

DOC = os.path.join(ROOT, "docs", "ENCODING.md")
ISA_MD = os.path.join(ROOT, "docs", "ISA.md")
ENGINE = os.path.join(ROOT, "src", "pe_engine.v")
PROJECT = os.path.join(ROOT, "src", "project.v")
STORE = os.path.join(ROOT, "src", "pe_store.v")
IMAGE = os.path.join(ROOT, "test", "uart_tx_image.hex")
SRC_KEYS = {"src/pe_engine.v": "engine", "src/project.v": "project", "src/pe_store.v": "store"}
TOP_PARAMS = ("N_LANES", "AW", "N_PINS", "DLY_W", "D_W")


# ---------------------------------------------------------------------------------------
# a small Verilog constant-expression evaluator (integers, + - * / % << >>, compares,
# ?:, parentheses, $clog2) -- enough for the localparams and slice bounds the layout uses
# ---------------------------------------------------------------------------------------
_TOK = re.compile(r"\s*(\$clog2|\d+|[A-Za-z_]\w*|<<|>>|<=|>=|==|!=|[-+*/%()<>?:])")


def _tokens(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = _TOK.match(s, i)
        if not m:
            raise ValueError("cannot read %r at %r" % (s, s[i:]))
        out.append(m.group(1))
        i = m.end()
    return out


def evaluate(expr, env):
    toks = _tokens(expr)
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def take(t=None):
        tok = peek()
        if t is not None and tok != t:
            raise ValueError("expected %r in %r" % (t, expr))
        pos[0] += 1
        return tok

    def atom():
        t = take()
        if t == "(":
            v = ternary()
            take(")")
            return v
        if t == "-":
            return -atom()
        if t == "$clog2":
            take("(")
            v = ternary()
            take(")")
            return max(0, (int(v) - 1).bit_length())
        if t is not None and t.isdigit():
            return int(t)
        if t is not None and re.match(r"[A-Za-z_]\w*$", t):
            if t not in env:
                raise KeyError(t)
            return env[t]
        raise ValueError("unexpected %r in %r" % (t, expr))

    def binary(level):
        ops = (("<", ">", "<=", ">=", "==", "!="), ("<<", ">>"), ("+", "-"), ("*", "/", "%"))
        if level == len(ops):
            return atom()
        v = binary(level + 1)
        while peek() in ops[level]:
            op = take()
            r = binary(level + 1)
            v = {"<": lambda a, b: int(a < b), ">": lambda a, b: int(a > b),
                 "<=": lambda a, b: int(a <= b), ">=": lambda a, b: int(a >= b),
                 "==": lambda a, b: int(a == b), "!=": lambda a, b: int(a != b),
                 "<<": lambda a, b: a << b, ">>": lambda a, b: a >> b,
                 "+": lambda a, b: a + b, "-": lambda a, b: a - b,
                 "*": lambda a, b: a * b, "/": lambda a, b: a // b,
                 "%": lambda a, b: a % b}[op](v, r)
        return v

    def ternary():
        c = binary(0)
        if peek() == "?":
            take("?")
            a = ternary()
            take(":")
            b = ternary()
            return a if c else b
        return c

    v = ternary()
    if pos[0] != len(toks):
        raise ValueError("trailing tokens in %r" % expr)
    return v


def _strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), text, flags=re.S)
    return "\n".join(line.split("//", 1)[0] for line in text.split("\n"))


def _split_top(s, sep=","):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]


def rtl_env(engine, project):
    """The RTL's integer parameters: project.v's top-level values, then pe_engine's own
    localparams (first definition inside `module pe_engine`), evaluated on demand."""
    env = {}
    proj = _strip_comments(project)
    for n in TOP_PARAMS:
        m = re.search(r"parameter\s+integer\s+%s\s*=\s*(\d+)" % n, proj)
        if not m:
            raise ValueError("src/project.v: no top-level parameter %s" % n)
        env[n] = int(m.group(1))
    eng = _strip_comments(engine)
    m = re.search(r"\bmodule\s+pe_engine\b(.*?)\bendmodule\b", eng, re.S)
    body = m.group(1) if m else eng
    defs = {}
    for lm in re.finditer(r"\blocalparam\s+integer\s+(.*?);", body, re.S):
        for item in _split_top(lm.group(1)):
            if "=" not in item:
                continue
            name, expr = item.split("=", 1)
            name = name.strip()
            if re.match(r"[A-Za-z_]\w*$", name) and name not in defs:
                defs[name] = " ".join(expr.split())

    class Lazy(dict):
        def __missing__(self, k):
            if k not in defs:
                raise KeyError(k)
            v = evaluate(defs[k], self)
            self[k] = v
            return v

        def __contains__(self, k):
            return dict.__contains__(self, k) or k in defs

    lazy = Lazy(env)
    return lazy


# ---------------------------------------------------------------------------------------
# slices
# ---------------------------------------------------------------------------------------
def slice_range(inner, env):
    """`A -: W`, `A +: W`, `A:B` or `A` -> (hi, lo)."""
    m = re.match(r"^(.*?)\s*([+-]):\s*(.*)$", inner)
    if m:
        a, w = evaluate(m.group(1), env), evaluate(m.group(3), env)
        return (a, a - w + 1) if m.group(2) == "-" else (a + w - 1, a)
    parts = _split_top(inner, ":")
    if len(parts) == 2:
        return evaluate(parts[0], env), evaluate(parts[1], env)
    v = evaluate(inner, env)
    return v, v


def expr_ranges(expr, env, fields):
    """A decode expression -> its word-bit ranges, MSB first. `expr` is one slice of
    `hsh_n` / `cur_act`, a named field signal (`a_pin`), a slice of one (`a_dly[6:0]`),
    or a `{...}` concatenation of those. `fields` maps a signal name to its (hi, lo)."""
    e = expr.strip()
    if e.startswith("{") and e.endswith("}"):
        out = []
        for item in _split_top(e[1:-1]):
            out.extend(expr_ranges(item, env, fields))
        return out
    m = re.match(r"^([A-Za-z_]\w*)\s*(?:\[(.*)\])?$", e)
    if not m:
        raise ValueError("cannot read the decode %r" % expr)
    name, inner = m.group(1), m.group(2)
    if name in ("hsh_n", "cur_act"):
        if inner is None:
            raise ValueError("%r: a whole vector is not a field" % expr)
        return [slice_range(inner, env)]
    if name not in fields:
        raise ValueError("%r names %s, which no table row decodes" % (expr, name))
    hi, lo = fields[name]
    if inner is None:
        return [(hi, lo)]
    shi, slo = slice_range(inner, env)
    if not 0 <= slo <= shi <= hi - lo:
        raise ValueError("%r: [%d:%d] is outside %s's %d bits" % (expr, shi, slo, name, hi - lo + 1))
    return [(lo + shi, lo + slo)]


def active_lines(text):
    """1-based line -> True when the line is in the design as shipped: not inside an
    `ifdef M_*` mutant arm (nor the `else` of an `ifndef M_*`). Other macros count as on."""
    act, stack = {}, []
    for n, line in enumerate(text.split("\n"), 1):
        s = line.strip()
        m = re.match(r"`(ifdef|ifndef|elsif|else|endif)\b\s*(\w*)", s)
        if m:
            kw, mac = m.group(1), m.group(2)
            if kw in ("ifdef", "ifndef"):
                mut = mac.startswith("M_")
                on = (not mut) or kw == "ifndef"
                stack.append([mut, on])
            elif kw == "else" and stack:
                if stack[-1][0]:
                    stack[-1][1] = not stack[-1][1]
            elif kw == "elsif" and stack:
                stack[-1][1] = not stack[-1][0] if not mac.startswith("M_") else False
            elif kw == "endif" and stack:
                stack.pop()
            act[n] = False
            continue
        act[n] = all(on for _mut, on in stack)
    return act


def norm(s):
    return re.sub(r"\s+", "", s)


# ---------------------------------------------------------------------------------------
# reading the page
# ---------------------------------------------------------------------------------------
def block(doc, name):
    m = re.search(r"<!-- encoding:%s\b[^>]*-->(.*?)<!-- /encoding:%s -->" % (name, name), doc, re.S)
    return m.group(1) if m else None


def table_rows(text):
    rows = []
    for line in text.splitlines():
        s = line.strip()
        if not s.startswith("|"):
            continue
        c = [x.strip() for x in s.strip("|").split("|")]
        if all(set(x) <= set("-: ") for x in c):
            continue
        rows.append(c)
    return rows[1:] if rows else rows          # drop the heading row


def code(cell):
    m = re.fullmatch(r"`([^`]*)`", cell.strip())
    return m.group(1) if m else None


def bits(cell):
    m = re.fullmatch(r"\s*(\d+)(?::(\d+))?\s*", cell)
    if not m:
        return None
    hi = int(m.group(1))
    return hi, int(m.group(2)) if m.group(2) else hi


def bit_list(cell):
    out = []
    for part in cell.split(","):
        b = bits(part)
        if b is None:
            return None
        out.append(b)
    return out


def cite(cell):
    m = re.fullmatch(r"`(src/[\w.]+):(\d+)(?:-(\d+))?`", cell.strip())
    if not m:
        return None
    a = int(m.group(2))
    return m.group(1), a, int(m.group(3)) if m.group(3) else a


def check_cite(where, texts, acts, expr, signal, probs, tag):
    c = cite(where)
    if c is None:
        probs.append("%s: the citation %r is not `src/<file>:<line>`" % (tag, where))
        return
    f, a, b = c
    key = SRC_KEYS.get(f)
    if key is None:
        probs.append("%s: cites %s, which this gate does not read" % (tag, f))
        return
    lines = texts[key].split("\n")
    if not 1 <= a <= b <= len(lines):
        probs.append("%s: %s:%d-%d is past the file's end" % (tag, f, a, b))
        return
    if not all(acts[key].get(n, False) for n in range(a, b + 1)):
        probs.append("%s: %s:%d is inside a mutant arm, not the shipped design" % (tag, f, a))
    got = norm(" ".join(lines[a - 1:b]))
    if norm(expr) not in got:
        probs.append("%s: %s:%s does not hold `%s` (it reads %r)"
                     % (tag, f, a if a == b else "%d-%d" % (a, b), expr,
                        " ".join(lines[a - 1].split())[:100]))
    if signal:
        near = " ".join(lines[max(0, a - 5):min(len(lines), b + 4)])
        if not re.search(r"\b%s\b" % re.escape(signal), near):
            probs.append("%s: the signal %s is not within 4 lines of %s:%d" % (tag, signal, f, a))


def field_table(doc, name, fields_def, nbytes, vec, texts, acts, env, probs):
    """One field table (header or action). Returns {field: (hi, lo)}, {signal: (hi, lo)},
    and the set of bits the page says are not decoded."""
    blk = block(doc, name)
    if blk is None:
        probs.append("docs/ENCODING.md has no `encoding:%s` table" % name)
        return {}, {}, set()
    rows = table_rows(blk)
    got, sigs, undec = {}, {}, set()
    want_names = [n for n, _w in fields_def]
    names = []
    top = nbytes * 8
    for c in rows:
        if len(c) != 7:
            probs.append("%s table: a row of %d cells (7 wanted): %r" % (name, len(c), c[:2]))
            continue
        b, fname, width = bits(c[0]), code(c[1]), c[2]
        if b is None or fname is None or not width.isdigit():
            probs.append("%s table: unreadable row %r" % (name, c[:3]))
            continue
        names.append(fname)
        if b[0] - b[1] + 1 != int(width):
            probs.append("%s `%s`: bits %d:%d are %d wide, the row says %s"
                         % (name, fname, b[0], b[1], b[0] - b[1] + 1, width))
        got[fname] = b
        sig, dec, at = c[4].strip("` "), code(c[5]), c[6]
        if dec is None:
            if "not decoded" in c[5]:
                undec.update(range(b[1], b[0] + 1))
            elif not (name == "header" and fname == "flags"):
                probs.append("%s `%s`: the decode cell is neither code nor `not decoded`" % (name, fname))
            continue
        tag = "%s `%s`" % (name, fname)
        check_cite(at, texts, acts, dec, sig if sig not in ("—", "-", "") else None, probs, tag)
        try:
            r = expr_ranges(dec, env, {})
        except (ValueError, KeyError) as e:
            probs.append("%s: cannot evaluate `%s`: %s" % (tag, dec, e))
            continue
        if not dec.startswith(vec + "["):
            probs.append("%s: the decode is not a slice of %s" % (tag, vec))
        if r != [b]:
            probs.append("%s: the RTL slice `%s` selects %s, the page says %d:%d"
                         % (tag, dec, ", ".join("%d:%d" % x for x in r), b[0], b[1]))
        if sig not in ("—", "-", ""):
            sigs[sig] = b
    if names != want_names:
        probs.append("%s table: fields %s, pe_isa says %s" % (name, names, want_names))
    # the packing pe_isa does: MSB-first, MSB-aligned in nbytes*8
    pos = top
    for fname, w in fields_def:
        want = (pos - 1, pos - w)
        pos -= w
        if fname in got and got[fname] != want:
            probs.append("%s `%s`: the page says %d:%d, pe_isa's MSB-first packing puts it at %d:%d"
                         % (name, fname, got[fname][0], got[fname][1], want[0], want[1]))
    # pe_isa's own encoder, one field at a time (all ones in that field, zero elsewhere)
    for i, (fname, w) in enumerate(fields_def):
        vals = [0] * len(fields_def)
        vals[i] = (1 << w) - 1
        try:
            word = int.from_bytes(pe_isa._pack(fields_def, vals, nbytes), "big")
        except ValueError as e:                     # pe_isa refuses with ValueError only
            probs.append("%s: pe_isa._pack refused field %s: %s" % (name, fname, e))
            continue
        if fname in got:
            hi, lo = got[fname]
            if word != ((1 << (hi - lo + 1)) - 1) << lo:
                probs.append("%s `%s`: pe_isa's encoder sets bits 0x%X, the page's %d:%d is 0x%X"
                             % (name, fname, word, hi, lo, ((1 << (hi - lo + 1)) - 1) << lo))
    return got, sigs, undec


def judge(texts, hdr_fields=None, act_fields=None):
    """Problems in docs/ENCODING.md against pe_isa and the RTL. Pure over `texts`:
    doc, isa_md, engine, project, store (str) and image (bytes)."""
    probs = []
    hdr_fields = hdr_fields or pe_isa.HDR_FIELDS
    act_fields = act_fields or pe_isa.ACT_FIELDS
    doc = texts["doc"]
    acts = {k: active_lines(texts[k]) for k in ("engine", "project", "store")}
    try:
        env = rtl_env(texts["engine"], texts["project"])
        rtl = {k: env[k] for k in ("HDR_BYTES", "ACT_BYTES", "ACT_BASE", "BR_NWORDS", "ACT_W",
                                   "HDR_BITS", "BR_W_MIN", "AW")}
    except (ValueError, KeyError) as e:
        return ["cannot evaluate the RTL's parameters: %s" % e]

    # ---- 1. the image -------------------------------------------------------------
    I = pe_isa
    nwords = (I.STORE_BYTES - I.ACT_BASE) // I.ACT_BYTES
    for k, v in (("HDR_BYTES", I.HDR_BYTES), ("ACT_BYTES", I.ACT_BYTES), ("ACT_BASE", I.ACT_BASE),
                 ("BR_NWORDS", nwords), ("ACT_W", I.ACT_W), ("HDR_BITS", I.HDR_BITS),
                 ("BR_W_MIN", I.BR_W_MIN)):
        if rtl[k] != v:
            probs.append("the RTL's %s is %d, pe_isa's is %d" % (k, rtl[k], v))
    if 1 << rtl["AW"] != I.STORE_BYTES:
        probs.append("the RTL's store is %d bytes, pe_isa's %d" % (1 << rtl["AW"], I.STORE_BYTES))
    blk = block(doc, "image")
    if blk is None:
        probs.append("docs/ENCODING.md has no `encoding:image` table")
    else:
        rows = table_rows(blk)
        want = [(0, I.HDR_REGION - 1), (I.HDR_REGION, I.ACT_BASE - 1), (I.ACT_BASE, I.STORE_BYTES - 1)]
        got = []
        for c in rows:
            m = re.fullmatch(r"(\d+)\s*[–-]\s*(\d+)", c[0]) if c else None
            got.append((int(m.group(1)), int(m.group(2))) if m else None)
        if got != want:
            probs.append("image table: byte ranges %s, pe_isa says %s" % (got, want))
        if len(rows) == 3:
            r0, r1, r2 = (" ".join(c[1:]) for c in rows)
            if not re.search(r"`%dn` to `%dn \+ %d`" % (I.HDR_BYTES, I.HDR_BYTES, I.HDR_BYTES - 1), r0) \
                    or not re.search(r"\b%d bytes each\b" % I.HDR_BYTES, r0):
                probs.append("image table: the header row does not say %d bytes at `%dn`"
                             % (I.HDR_BYTES, I.HDR_BYTES))
            if " ".join("0x%02X" % b for b in I.MAGIC) not in r1:
                probs.append("image table: the MAGIC row does not say %s"
                             % " ".join("0x%02X" % b for b in I.MAGIC))
            w = "`%d + %dw` to `%d + %dw`, `w` = 0 to %d" % (I.ACT_BASE, I.ACT_BYTES, I.ACT_BASE + I.ACT_BYTES - 1,
                                                             I.ACT_BYTES, nwords - 1)
            if w not in r2 or not re.search(r"\b%d bytes each\b" % I.ACT_BYTES, r2):
                probs.append("image table: the action row does not say %r" % w)
    filler = " ".join("%02X" % b for b in I.STORE_FILLER)
    if "filler word `%s`" % filler not in doc:
        probs.append("the page does not give the filler word `%s`" % filler)

    # ---- 2/3. the field tables ----------------------------------------------------
    hdr, hsig, hundec = field_table(doc, "header", hdr_fields, I.HDR_BYTES, "hsh_n",
                                    texts, acts, env, probs)
    act, asig, aundec = field_table(doc, "action", act_fields, I.ACT_BYTES, "cur_act",
                                    texts, acts, env, probs)
    # base is a WORD index: hdr() is given the byte address and writes the word
    if "base" in hdr:
        hi, lo = hdr["base"]
        k = 11
        try:
            h = int.from_bytes(I.hdr(1, 1, 0, 500, 0, 200, 240, I.ACT_BASE + I.ACT_BYTES * k), "big")
            if (h >> lo) & ((1 << (hi - lo + 1)) - 1) != k:
                probs.append("header `base`: hdr(base = byte %d) does not write word index %d at %d:%d"
                             % (I.ACT_BASE + I.ACT_BYTES * k, k, hi, lo))
        except ValueError as e:                     # pe_isa refuses with ValueError only
            probs.append("header `base`: pe_isa.hdr refused the probe: %s" % e)

    # flags, bit by bit
    blk = block(doc, "flags")
    if blk is None:
        probs.append("docs/ENCODING.md has no `encoding:flags` table")
    elif "flags" in hdr:
        fhi, flo = hdr["flags"]
        seen = []
        for c in table_rows(blk):
            if len(c) != 7 or not c[0].isdigit() or not c[1].isdigit():
                probs.append("flags table: unreadable row %r" % c[:3])
                continue
            hb, fb = int(c[0]), int(c[1])
            seen.append(fb)
            tag = "flags bit %d" % fb
            if hb != flo + fb:
                probs.append("%s: the page puts it at header bit %d, the flags field %d:%d puts it at %d"
                             % (tag, hb, fhi, flo, flo + fb))
            nm = code(c[2])
            if nm is not None:
                v = getattr(I, "FLAG_" + nm, None)
                if v != 1 << fb:
                    probs.append("%s: pe_isa.FLAG_%s is %r, not 0x%X" % (tag, nm, v, 1 << fb))
            elif "reserved" in c[2]:
                if I.FLAG_RESERVED != 1 << fb:
                    probs.append("%s: pe_isa.FLAG_RESERVED is 0x%X" % (tag, I.FLAG_RESERVED))
            else:
                probs.append("%s: unreadable name %r" % (tag, c[2]))
            dec = code(c[5])
            if dec is None:
                if "not decoded" in c[5]:
                    hundec.add(hb)
                else:
                    probs.append("%s: the decode cell is neither code nor `not decoded`" % tag)
                continue
            check_cite(c[6], texts, acts, dec, c[4].strip("` ") or None, probs, tag)
            try:
                r = expr_ranges(dec, env, {})
            except (ValueError, KeyError) as e:
                probs.append("%s: cannot evaluate `%s`: %s" % (tag, dec, e))
                continue
            if r != [(hb, hb)]:
                probs.append("%s: the RTL slice `%s` reads header bit %s, the page says %d"
                             % (tag, dec, r, hb))
        if sorted(seen) != list(range(fhi - flo + 1)):
            probs.append("flags table: bits %s, the field has %d" % (sorted(seen), fhi - flo + 1))

    # reused sub-fields
    blk = block(doc, "overlay")
    overlays = []
    if blk is None:
        probs.append("docs/ENCODING.md has no `encoding:overlay` table")
    else:
        for c in table_rows(blk):
            if len(c) != 5:
                probs.append("overlay table: a row of %d cells (5 wanted)" % len(c))
                continue
            tag = "overlay %s %s" % (c[0], c[1][:30])
            want, dec = bit_list(c[2]), code(c[3])
            if want is None or dec is None:
                probs.append("%s: unreadable word bits or decode" % tag)
                continue
            check_cite(c[4], texts, acts, dec, None, probs, tag)
            try:
                r = expr_ranges(dec, env, asig)
            except (ValueError, KeyError) as e:
                probs.append("%s: cannot evaluate `%s`: %s" % (tag, dec, e))
                continue
            if r != want:
                probs.append("%s: `%s` selects %s, the page says %s"
                             % (tag, dec, ", ".join("%d:%d" % x for x in r), c[2]))
            overlays.extend(r)

    # ---- 4. every decode slice in the engine is accounted for -------------------------
    eng_lines = texts["engine"].split("\n")
    for vec, fields, undec, extra in (("hsh_n", hdr, hundec, []), ("cur_act", act, aundec, overlays)):
        for n, line in enumerate(eng_lines, 1):
            if not acts["engine"].get(n, False):
                continue
            body = line.split("//", 1)[0]
            for m in re.finditer(r"\b%s\[([^\[\]]+)\]" % vec, body):
                try:
                    hi, lo = slice_range(m.group(1), env)
                except (ValueError, KeyError) as e:
                    probs.append("src/pe_engine.v:%d: cannot evaluate %s[%s]: %s" % (n, vec, m.group(1), e))
                    continue
                if set(range(lo, hi + 1)) & undec:
                    probs.append("src/pe_engine.v:%d: %s[%s] reads bits %d:%d, which the page says "
                                 "are not decoded" % (n, vec, m.group(1), hi, lo))
                inside = any(f[1] <= lo and hi <= f[0] for f in fields.values())
                if not inside and (hi, lo) not in extra:
                    probs.append("src/pe_engine.v:%d: %s[%s] = bits %d:%d is inside no documented "
                                 "field and is no documented reused sub-field" % (n, vec, m.group(1), hi, lo))

    # ---- 5. byte order, opcodes, W -------------------------------------------------
    for key, anchor, what in (
            ("engine", "hsh_n = {hsh[HDR_BYTES*8-9:0], s_rdata}", "the header byte shift (first byte at the top)"),
            ("store", "wrdata[(WIDE_B-1-gb)*8 +: 8]", "the store's lowest-address byte at the top of a word"),
            ("store", "8'hFF} << {~wlane_e, 3'b000}", "the SRAM store's byte lane ~k"),
            ("project", "BUILT_OPS[uio_q1[7 -: OP_W_T]]", "the load-time opcode read from a word's first byte"),
            ("project", ".N_LANES(N_LANES), .AW(AW), .N_PINS(N_PINS)", "the engine instantiated with the top's parameters"),
            ("project", ".DLY_W(DLY_W), .D_W(D_W)", "the engine instantiated with the top's widths")):
        if norm(anchor) not in norm(texts[key]):
            probs.append("byte-order / parameter anchor gone from src (%s): `%s`" % (what, anchor))
    m = re.search(r"BUILT_OPS\s*=\s*32'h([0-9a-fA-F_]+)", texts["project"])
    rtl_built = None
    if not m:
        probs.append("src/project.v: no `BUILT_OPS = 32'h...`")
    else:
        mask = int(m.group(1).replace("_", ""), 16)
        rtl_built = {k for k in range(32) if mask >> k & 1}
        if rtl_built != set(I.BUILT_OPS):
            probs.append("project.v BUILT_OPS %s != pe_isa.BUILT_OPS %s" % (sorted(rtl_built), sorted(I.BUILT_OPS)))
    m = re.search(r"The built opcodes are ([^.]*)\. Reserved \(refused\): ([^.]*)\.\s*"
                  r"Unassigned \(also refused\): ([^.]*)\.", doc)

    def nums(s):
        out = set()
        for part in re.split(r",|\band\b", s):
            p = part.strip()
            if not p:
                continue
            r = re.fullmatch(r"(\d+)\s*[–-]\s*(\d+)", p)
            if r:
                out.update(range(int(r.group(1)), int(r.group(2)) + 1))
            elif p.isdigit():
                out.add(int(p))
            else:
                raise ValueError(p)
        return out
    if not m:
        probs.append("the page has no 'The built opcodes are ... Reserved (refused): ... "
                     "Unassigned (also refused): ...' sentence")
    else:
        try:
            b, r, u = nums(m.group(1)), nums(m.group(2)), nums(m.group(3))
            n_ops = 1 << I.OP_W
            if b != set(I.BUILT_OPS):
                probs.append("the page's built opcodes %s != pe_isa %s" % (sorted(b), sorted(I.BUILT_OPS)))
            if r != set(I.RESERVED_OPCODES):
                probs.append("the page's reserved opcodes %s != pe_isa %s" % (sorted(r), sorted(I.RESERVED_OPCODES)))
            if u != set(range(n_ops)) - set(I.BUILT_OPS) - set(I.RESERVED_OPCODES):
                probs.append("the page's unassigned opcodes %s are not the rest of 0..%d" % (sorted(u), n_ops - 1))
        except ValueError as e:
            probs.append("the opcode sentence has an unreadable item %r" % str(e))
    m = re.search(r"its legal range is (\d+)–(\d+)", doc)
    if not m or (int(m.group(1)), int(m.group(2))) != (I.BR_W_MIN, I.BR_W_MAX):
        probs.append("the page's W range %s != pe_isa BR_W_MIN..BR_W_MAX %d..%d"
                     % (m.group(0) if m else None, I.BR_W_MIN, I.BR_W_MAX))
    if "below %d (`BR_W_MIN`" % rtl["BR_W_MIN"] not in doc:
        probs.append("the page does not state W below %d (BR_W_MIN) as refused" % rtl["BR_W_MIN"])
    if "target of %d or more" % rtl["BR_NWORDS"] not in doc:
        probs.append("the page does not state a target of %d or more as refused" % rtl["BR_NWORDS"])

    # ---- 6. the worked example ---------------------------------------------------
    img = texts["image"]
    n_ex = 0
    for em in re.finditer(r"<!-- encoding:example (header lane|word)=(\d+) -->(.*?)<!-- /encoding:example -->",
                          doc, re.S):
        n_ex += 1
        kind, idx, body = em.group(1), int(em.group(2)), em.group(3)
        if kind == "header lane":
            at, nb, fields, tab = I.HDR_BYTES * idx, I.HDR_BYTES, hdr_fields, hdr
        else:
            at, nb, fields, tab = I.ACT_BASE + I.ACT_BYTES * idx, I.ACT_BYTES, act_fields, act
        raw = img[at:at + nb]
        tag = "example %s=%d" % (kind, idx)
        if len(raw) != nb:
            probs.append("%s: the image has no bytes %d..%d" % (tag, at, at + nb - 1))
            continue
        word = int.from_bytes(raw, "big")
        hx = " ".join("%02X" % x for x in raw)
        bn = " ".join(format(x, "08b") for x in raw)
        if "Bytes `%s`" % hx not in body:
            probs.append("%s: the image's bytes are `%s`" % (tag, hx))
        if "binary `%s`" % bn not in body:
            probs.append("%s: the image's binary is `%s`" % (tag, bn))
        listed = []
        for c in table_rows(body):
            if len(c) < 4:
                probs.append("%s: a short row" % tag)
                continue
            fname, b, bv, val = code(c[0]), bits(c[1]), code(c[2]), c[3]
            if fname is None or b is None or bv is None or not val.isdigit():
                probs.append("%s: unreadable row %r" % (tag, c[:4]))
                continue
            listed.append(fname)
            if tab.get(fname) != b:
                probs.append("%s `%s`: bits %d:%d, the field table says %s" % (tag, fname, b[0], b[1], tab.get(fname)))
            w = b[0] - b[1] + 1
            v = (word >> b[1]) & ((1 << w) - 1)
            if bv != format(v, "0%db" % w):
                probs.append("%s `%s`: binary `%s`, the image holds `%s`" % (tag, fname, bv, format(v, "0%db" % w)))
            if int(val) != v:
                probs.append("%s `%s`: value %s, the image holds %d" % (tag, fname, val, v))
        if listed != [n for n, _w in fields]:
            probs.append("%s: fields %s, not every field in order" % (tag, listed))
    if n_ex == 0:
        probs.append("the page has no worked example")

    # ---- 7. docs/ISA.md's summary tables ---------------------------------------------
    isa = texts["isa_md"]
    for sec, tab in (("## Lane header", hdr), ("## Action word", act)):
        i = isa.find(sec)
        if i < 0:
            probs.append("docs/ISA.md has no %r section" % sec)
            continue
        seg = isa[i:].split("\n## ", 2)
        seg = seg[0] + ("\n" + seg[1].split("\n", 1)[0] if len(seg) > 1 else "")
        rows = {}
        for c in table_rows(seg):
            if len(c) >= 3 and bits(c[0]) and code(c[1]) and c[2].isdigit():
                rows[code(c[1])] = bits(c[0])
        if rows != tab:
            probs.append("docs/ISA.md %s: %s, docs/ENCODING.md says %s"
                         % (sec, sorted(rows.items()), sorted(tab.items())))

    # ---- 8. every src citation names a line ------------------------------------------
    last = None
    for cm in re.finditer(r"`(src/[\w.]+):(\d+)(?:-(\d+))?`|`:(\d+)(?:-(\d+))?`", doc):
        if cm.group(1):
            last = cm.group(1)
            a = int(cm.group(2))
        elif last:
            a = int(cm.group(4))
        else:
            continue
        key = SRC_KEYS.get(last)
        if key is None:
            probs.append("the page cites %s, which this gate does not read" % last)
            continue
        if not 1 <= a <= len(texts[key].split("\n")):
            probs.append("the page cites %s:%d, past the file's end" % (last, a))
        elif not acts[key].get(a, False):
            probs.append("the page cites %s:%d, which is inside a mutant arm or is a "
                         "preprocessor line, not the shipped design" % (last, a))
    return probs


def load():
    def rd(p):
        with open(p, encoding="utf-8") as fh:
            return fh.read()
    with open(IMAGE, encoding="utf-8") as fh:
        img = bytes(int(x, 16) for x in fh.read().split())
    return {"doc": rd(DOC), "isa_md": rd(ISA_MD), "engine": rd(ENGINE), "project": rd(PROJECT),
            "store": rd(STORE), "image": img}


def main():
    print("GATE encoding-doc: docs/ENCODING.md's bit layout == test/pe_isa.py == the RTL decode")
    texts = load()
    print("    header %d bits in %d bytes, action %d bits in %d bytes, image %d bytes, %d words"
          % (pe_isa.HDR_BITS, pe_isa.HDR_BYTES, pe_isa.ACT_W, pe_isa.ACT_BYTES, pe_isa.STORE_BYTES,
             (pe_isa.STORE_BYTES - pe_isa.ACT_BASE) // pe_isa.ACT_BYTES))
    probs = judge(texts)
    for p in probs:
        print("  *** " + p)
    rc = 1 if probs else 0
    print("  clean: %s" % ("%d problem(s)" % len(probs) if probs else "every table, slice and example agrees"))

    # ---- must-fires ------------------------------------------------------------------
    doc = texts["doc"]

    def planted_doc(a, b):
        if a not in doc:
            return None
        t = dict(texts)
        t["doc"] = doc.replace(a, b, 1)
        return t

    def mf_tempcopy():
        a = "| 8:1 | `base` |"
        if a not in doc:
            return None
        fd, path = tempfile.mkstemp(suffix="_ENCODING.md")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(doc.replace(a, "| 9:2 | `base` |", 1))
            with open(path, encoding="utf-8") as fh:
                t = dict(texts)
                t["doc"] = fh.read()
            return t
        finally:
            os.remove(path)

    def planted_src(key, a, b):
        if a not in texts[key]:
            return None
        t = dict(texts)
        t[key] = texts[key].replace(a, b, 1)
        return t

    swapped = list(pe_isa.HDR_FIELDS)
    i, j = [n for n, _w in swapped].index("dsched"), [n for n, _w in swapped].index("dtol")
    swapped[i], swapped[j] = swapped[j], swapped[i]
    eng_lines = texts["engine"].split("\n")
    eng_plus = "\n".join(eng_lines[:-1] + ["  wire [7:0] mf_dtol = hsh_n[16:9];", eng_lines[-1]])
    t_dtol = dict(texts)
    t_dtol["engine"] = eng_plus
    plants = (
        ("a wrong `base` range (temp copy)", mf_tempcopy(), None),
        ("a wrong `count` range", planted_doc("| 11:8 | `count` | 4 |", "| 12:9 | `count` | 4 |"), None),
        ("a cited line moved", planted_doc("`src/pe_engine.v:2362`", "`src/pe_engine.v:2361`"), None),
        ("a worked-example value changed",
         planted_doc("| `count` | 11:8 | `0111` | 7 |", "| `count` | 11:8 | `0111` | 6 |"), None),
        ("the RTL count slice moved",
         planted_src("engine", ": cur_act[LOWX+BQW +: BPW];", ": cur_act[LOWX+BQW+1 +: BPW];"), None),
        ("pe_isa's dsched / dtol swapped", texts, tuple(swapped)),
        ("an RTL read of the undecoded dtol", t_dtol, None),
        ("HALF_HIGH typed at header bit 0", planted_doc("| 25 | 0 | `HALF_HIGH` |", "| 0 | 0 | `HALF_HIGH` |"), None),
    )
    for tag, t, hf in plants:
        if t is None:
            print("  *** must-fire %s: its landmark is gone from the tree" % tag)
            rc = 1
            continue
        got = judge(t, hdr_fields=hf)
        hit = bool(got)
        print("  must-fire: %-40s %s" % (tag, "red  ok" if hit else "*** STAYED GREEN"))
        if got:
            print("      first: %s" % got[0][:150])
        rc |= 0 if hit else 1
    print()
    print("  GATE encoding-doc: %s" % ("PASSED" if rc == 0 else "FAILED"))
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
