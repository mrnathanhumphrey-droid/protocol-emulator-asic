import chip, pe_isa as I

def progA(pin=3, clk=3, d=267, W=33, nbytes=170, order=0, count=8):
    # OD lane, one-bit SHIFTIN per action
    def words(first):
        w = []
        w.append(I.act(I.OP_LEVEL, pin, 0, 1000))
        w.append(I.act_loop(120, first + 0, 200))
        w.append(I.act(I.OP_LEVEL, pin, 1, d))
        head = first + len(w)
        w.append(I.act(I.OP_SHIFTIN, pin, 0, d, count=count))
        w.append(I.act_loop(255, head, W))
        w.append(I.act(I.OP_REARM, 0, 0, 500))
        return w
    return chip.build({0: (dict(pin=pin, clkpin=clk, mode=0, t=300, dsched=40, dtol=60, order=order), words)})

def progB(pin=3, d=300, W=33, nbytes=170, order=0, mode=1):
    def words(first):
        w = []
        w.append(I.act(I.OP_LEVEL, pin, 0, 1000))
        w.append(I.act_loop(120, first + 0, 200))
        w.append(I.act(I.OP_LEVEL, pin, 1, d))
        head = first + len(w)
        w.append(I.act_shiftin_timed(pin, d, 8))
        w.append(I.act_loop(nbytes, head, W))
        w.append(I.act(I.OP_REARM, 0, 0, 500))
        return w
    return chip.build({0: (dict(pin=pin, clkpin=15 if mode else pin, mode=mode, t=300, dsched=40, dtol=60, order=order), words)})

for name, img in [("A clk=pin", progA()), ("A clk=2", progA(clk=2)), ("A clk=15", progA(clk=15)),("B pp", progB()), ("B od clk=pin", progB(mode=0))]:
    print(name, chip.check(img))
    print(img[:64].hex())
