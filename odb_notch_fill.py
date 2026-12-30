# Fill the one Metal2 notch the detailed router leaves in this chip (rule M2.b, Metal2 space / notch >= 0.21 um).
#
# WHAT THE FLAW IS. A wire end and a via pad of the SAME net overlap with a few nm of offset, so one solid
# piece of metal has a small step in each of two opposite sides. The two inner corners sit 0.2099 um apart
# and KLayout's rule check, which Tiny Tapeout's precheck runs, reports them as a notch. OpenROAD's router
# does not count this case (its own violation count is 0). It is not a short and not a gap between wires.
#
# WHAT THIS DOES. It runs the same measurement as the rule (KLayout's space check, Euclidean, the layer's
# minimum spacing from the technology file) on all the routed metal of the layer. It never looks for a
# coordinate. It fills the two steps with the rectangle spanning the shapes that make them, added to the
# net's own routed wire as a RECT patch, the way the router stores its own patch metal, so DEF, extraction,
# LVS and GDS all carry it.
#
# WHAT IT REFUSES. The step stops the build, with the reason, unless there is exactly ONE such flaw, it is
# two small steps in one solid piece of one signal net, the added metal is small and on the manufacturing
# grid, and it keeps the full spacing to every other net, pin and obstruction. After writing the patch it
# reads the database back and measures again. A layout with no flaw is refused too: this fix belongs to one
# known layout, and a different layout has to be looked at, not passed through.
import sys

import click
import odb
from reader import click_odb

WOP_MASK, WOP_RECT, WOP_OPERAND = 0x1F, 14, 11      # OpenDB's wire records (dbWireOpcode.h); checked against the decoder below


def refuse(code, msg):
    """LibreLane shows a line of this form as the step's error (steps/openroad_alerts.py)."""
    print(f"[ERROR NFL-{code:04d}] Notch fill refused: {msg}", flush=True)
    sys.exit(1)


# ---- metal on one layer, as (x0, y0, x1, y1) in database units ----
def via_rects(via, x, y, layer):
    """a via's metal on `layer`, the via's bounding box having its lower left corner at (x, y)"""
    bb = via.getBBox()
    dx, dy = x - bb.xMin(), y - bb.yMin()
    return [(b.xMin() + dx, b.yMin() + dy, b.xMax() + dx, b.yMax() + dy)
            for b in via.getBoxes() if b.getTechLayer() is not None and b.getTechLayer().getName() == layer]


def patch_rects(wire, layer):
    """the router's patch metal: OpenDB's shape iterator leaves RECT patches out, so they are read from the wire's
    own records. Returns [(rectangle, anchor point)]"""
    dec, at, on, cur = odb.dbWireDecoder(), [], None, None
    dec.begin(wire)
    op = dec.next()
    while op != dec.END_DECODE:
        if op == dec.RECT:
            at.append((on, cur))
        elif op in (dec.PATH, dec.SHORT, dec.VWIRE, dec.JUNCTION):
            on = dec.getLayer().getName()
        elif op == dec.POINT:
            cur = tuple(dec.getPoint())
        elif op == dec.POINT_EXT:
            cur = tuple(dec.getPoint_ext()[:2])
        elif op in (dec.VIA, dec.TECH_VIA):
            on = dec.getLayer().getName()
        op = dec.next()
    if not at:
        return []
    raw = [i for i in range(wire.length()) if wire.getOpcode(i) & WOP_MASK == WOP_RECT]
    if len(raw) != len(at) or any(wire.getOpcode(i + k) & WOP_MASK != WOP_OPERAND for i in raw for k in (1, 2, 3)):
        refuse(1, f"net {wire.getNet().getName()}: its patch metal could not be read from the database")
    out = []
    for i, (lay, p) in zip(raw, at):
        if lay == layer:
            x0, y0, x1, y1 = (wire.getData(i + k) for k in range(4))
            out.append(((p[0] + x0, p[1] + y0, p[0] + x1, p[1] + y1), p))
    return out


def box_rects(boxes, layer):
    """power-wiring, pin and obstruction boxes on `layer` (vias opened into their metal)"""
    out = []
    for b in boxes:
        if b.isVia():
            v = b.getTechVia() or b.getBlockVia()
            if v is not None:
                out += via_rects(v, b.xMin(), b.yMin(), layer)
        elif b.getTechLayer() is not None and b.getTechLayer().getName() == layer:
            out.append((b.xMin(), b.yMin(), b.xMax(), b.yMax()))
    return out


def net_rects(net, layer):
    """(all of a net's metal on `layer`: wire, via pads, patches, power wiring, tile pins, cell pins; the wire's points there)"""
    out, pts = [], []
    wire = net.getWire()
    if wire is not None:
        itr, path, ps = odb.dbWirePathItr(), odb.dbWirePath(), odb.dbWirePathShape()
        itr.begin(wire)
        while itr.getNextPath(path):
            while itr.getNextShape(ps):
                s = ps.shape
                if s.isVia():
                    rr = via_rects(s.getTechVia() or s.getVia(), s.xMin(), s.yMin(), layer)
                elif s.getTechLayer().getName() == layer:
                    rr = [(s.xMin(), s.yMin(), s.xMax(), s.yMax())]
                else:
                    rr = []
                if rr:
                    out += rr
                    pts.append((ps.point.getX(), ps.point.getY()))
        for r, p in patch_rects(wire, layer):
            out.append(r)
            pts.append(p)
    for sw in net.getSWires():
        out += box_rects(sw.getWires(), layer)
    for bt in net.getBTerms():
        for bp in bt.getBPins():
            out += box_rects(bp.getBoxes(), layer)
    for it in net.getITerms():
        out += [(r.xMin(), r.yMin(), r.xMax(), r.yMax()) for l, r in it.getGeometries() if l.getName() == layer]
    return out, pts


def other_metal(block, layer, window):
    """[(what, rectangle)] on `layer` touching `window` that belongs to no net: cell and macro obstructions,
    unconnected cell pins, block obstructions"""
    def hits(r):
        return r[0] <= window[2] and window[0] <= r[2] and r[1] <= window[3] and window[1] <= r[3]
    out = []
    for inst in block.getInsts():
        bb = inst.getBBox()
        if not hits((bb.xMin(), bb.yMin(), bb.xMax(), bb.yMax())):
            continue
        t = inst.getTransform()
        for o in inst.getMaster().getObstructions():
            if o.getTechLayer() is not None and o.getTechLayer().getName() == layer:
                r = odb.Rect(o.xMin(), o.yMin(), o.xMax(), o.yMax())
                t.apply(r)
                out.append((f"an obstruction of cell {inst.getName()}", (r.xMin(), r.yMin(), r.xMax(), r.yMax())))
        for it in inst.getITerms():
            if it.getNet() is None:
                out += [(f"unconnected pin {inst.getName()}/{it.getMTerm().getName()}", (r.xMin(), r.yMin(), r.xMax(), r.yMax()))
                        for l, r in it.getGeometries() if l.getName() == layer]
    for ob in block.getObstructions():
        out += [("a block obstruction", r) for r in box_rects([ob.getBBox()], layer)]
    return [(w, r) for w, r in out if hits(r)]


@click.command()
@click.option("--klayout-path", required=True, help="Directory that holds LibreLane's klayout Python package")
@click.option("--layer", default="Metal2", help="Routing layer to look at")
@click.option("--max-area", "max_area_um2", default=0.02, type=float, help="Largest area (um2) of metal the step may add")
@click.option("--max-step", "max_step_um", default=0.05, type=float, help="Largest step (um) in a wire's side that counts as this flaw")
@click_odb
def fill(reader, klayout_path, layer, max_area_um2, max_step_um):
    sys.path.append(klayout_path)                        # appended: OpenROAD's own packages stay first
    import klayout.db as kdb

    block, tech = reader.block, reader.tech
    dbu = block.getDefUnits()
    tl = tech.findLayer(layer)
    if tl is None:
        refuse(1, f"the technology has no layer {layer}")
    space, grid = tl.getSpacing(), tech.getManufacturingGrid()
    if space <= 0 or grid <= 0:
        refuse(1, f"no minimum spacing ({space}) or manufacturing grid ({grid}) for {layer} in the technology file")

    def um(r):
        return "(%.3f, %.3f)-(%.3f, %.3f)" % tuple(v / dbu for v in r)

    def region(rects):
        r = kdb.Region()
        for b in rects:
            r.insert(kdb.Box(*b))
        return r.merged()

    def notches(metal):
        """the rule's own measurement: KLayout space(minimum, euclidian), notches included"""
        return list(metal.space_check(space, False, kdb.Region.Euclidian).each())

    def edge_box(e):
        b = e.bbox()
        return (b.left, b.bottom, b.right, b.top)

    def touches(r, q):
        return r[0] <= q[2] and q[0] <= r[2] and r[1] <= q[3] and q[1] <= r[3]

    # 1. every net's metal on the layer, measured as the rule measures it
    nets = {}
    for net in block.getNets():
        rects, pts = net_rects(net, layer)
        if rects:
            nets[net.getName()] = (net, rects, pts)
    if not nets:
        refuse(1, f"no metal found on {layer}: this is not a routed layout")
    metal = region(r for _, rects, _ in nets.values() for r in rects)
    found = notches(metal)
    print(f"[INFO] {layer}: {sum(len(n[1]) for n in nets.values())} shapes of {len(nets)} nets, {metal.area() / dbu ** 2:.1f} um2, "
          f"measured against the {space / dbu:.3f} um space / notch rule: {len(found)} found")
    owners = []
    for ep in found:
        own = sorted(n for n, (_, rects, _) in nets.items() if any(touches(r, edge_box(e)) for r in rects for e in (ep.first, ep.second)))
        owners.append(own)
        gap = min(p.distance(q) for p in (ep.first.p1, ep.first.p2) for q in (ep.second.p1, ep.second.p2))
        print(f"[INFO] {gap / dbu:.4f} um between {um(edge_box(ep.first))} and {um(edge_box(ep.second))}, net {', '.join(own)}")
    if not found:
        refuse(2, f"no notch flaw on {layer}. The layout is not the one this fix was made for, or it already carries the fix")
    if len(found) > 1:
        refuse(3, f"{len(found)} flaws on {layer} (nets {', '.join(sorted({n for o in owners for n in o}))}); this fix is for exactly one")

    # 2. it must be the known kind: two small steps in the sides of one solid piece of one routed signal net
    if len(owners[0]) != 1:
        refuse(4, f"the flaw lies between different nets ({', '.join(owners[0])}): that is a spacing error, not a notch in one wire")
    name = owners[0][0]
    net, rects, pts = nets[name]
    if net.getSigType() in ("POWER", "GROUND") or net.isSpecial() or net.getWire() is None:
        refuse(4, f"the flaw is in {name}, which is not a routed signal net")
    mine = region(rects)
    ep = found[0]
    if not (ep.first.is_degenerate() and ep.second.is_degenerate()):
        refuse(4, f"the flaw in {name} is an open gap between two sides of the wire, not two inner corners of one solid wire")
    c1, c2 = ep.first.p1, ep.second.p1                    # the two inner corners
    between = kdb.Box(min(c1.x, c2.x), min(c1.y, c2.y), max(c1.x, c2.x), max(c1.y, c2.y))
    if between.width() == 0 or between.height() == 0 or not (kdb.Region(between) - mine).is_empty():
        refuse(4, f"the metal between the two corners in {name} is not solid")
    outline = [e for poly in mine.each() for e in poly.each_edge()]
    steps = []
    for flat in (True, False):                            # the steps: the short sides at the two corners, both level or both upright
        at = [[e for e in outline if (e.dy() == 0) == flat and c in (e.p1, e.p2)] for c in (c1, c2)]
        if len(at[0]) == len(at[1]) == 1 and max(at[0][0].length(), at[1][0].length()) <= max_step_um * dbu:
            steps.append((at[0][0], at[1][0]))
    if len(steps) != 1:
        refuse(4, f"the flaw in {name} is not two small steps (at most {max_step_um} um each) in opposite sides of the wire")
    e1, e2 = steps[0]
    print(f"[INFO] two steps of {e1.length() / dbu:.3f} and {e2.length() / dbu:.3f} um in the sides of one solid piece of {name}")

    # 3. the metal: the rectangle spanning the shapes whose own sides make the two steps
    def carries(r, e):
        if e.dy() == 0:
            return e.p1.y in (r[1], r[3]) and r[0] < max(e.p1.x, e.p2.x) and min(e.p1.x, e.p2.x) < r[2]
        return e.p1.x in (r[0], r[2]) and r[1] < max(e.p1.y, e.p2.y) and min(e.p1.y, e.p2.y) < r[3]

    parts = [r for r in rects if carries(r, e1) or carries(r, e2)]
    box = (min(r[0] for r in parts), min(r[1] for r in parts), max(r[2] for r in parts), max(r[3] for r in parts))
    new = kdb.Region(kdb.Box(*box)) - mine
    print(f"[INFO] fill {um(box)} on net {name}: adds {new.area() / dbu ** 2:.6f} um2 in {new.count()} piece(s)")
    if not 0 < new.area() <= max_area_um2 * dbu ** 2:
        refuse(5, f"the fill would add {new.area() / dbu ** 2:.6f} um2 of metal; allowed is more than 0 and at most {max_area_um2} um2")
    if any(v % grid for v in box):
        refuse(6, f"the fill {um(box)} is off the {grid / dbu:.3f} um manufacturing grid")

    # 4. the full spacing to everything that is not this net
    zone = (box[0] - space, box[1] - space, box[2] + space, box[3] + space)

    def inside(r):
        return r[0] < zone[2] and zone[0] < r[2] and r[1] < zone[3] and zone[1] < r[3]

    close = [(f"net {n}", r) for n, (_, rr, _) in nets.items() if n != name for r in rr if inside(r)]
    close += [(w, r) for w, r in other_metal(block, layer, zone) if inside(r)]
    if close:
        refuse(7, f"the fill {um(box)} on {name} would be closer than {space / dbu:.3f} um to " +
                  "; ".join(f"{w} at {um(r)}" for w, r in close[:5]))
    print(f"[INFO] nothing else on {layer} within {space / dbu:.3f} um of the fill (other nets, pins, obstructions)")

    # 5. add it to the net's own routed wire, as a RECT patch at one of the wire's own points
    at = [p for p in pts if box[0] <= p[0] <= box[2] and box[1] <= p[1] <= box[3]]
    if not at:
        refuse(8, f"net {name} has no wire point inside the fill to attach it to")
    px, py = min(at, key=lambda p: (abs(2 * p[0] - box[0] - box[2]) + abs(2 * p[1] - box[1] - box[3]), p))
    enc = odb.dbWireEncoder()
    enc.append(net.getWire())
    enc.newPath(tl, "ROUTED")
    enc.addPoint(px, py)
    enc.addRect(box[0] - px, box[1] - py, box[2] - px, box[3] - py)
    enc.end()

    # 6. read it back: this net gained exactly the fill, no other net changed, and the rule finds nothing
    now = {}
    for n in block.getNets():
        rr, _ = net_rects(n, layer)
        if rr:
            now[n.getName()] = rr
    if sorted(now) != sorted(nets) or any(sorted(now[n]) != sorted(nets[n][1] + ([box] if n == name else [])) for n in now):
        refuse(9, f"after the patch, the metal on {layer} is not the old metal plus the fill")
    left = notches(region(r for rr in now.values() for r in rr))
    if left:
        refuse(9, f"after the patch, {len(left)} flaw(s) remain on {layer}")
    print(f"[INFO] read back: net {name} gained only the fill, every other net is unchanged, and the rule now finds 0 on {layer}")
    print(f"[INFO] NOTCH FILL DONE: 1 flaw found, 1 filled, on net {name}")


if __name__ == "__main__":
    fill()
