import sys
def load(fn):
    ev=[]
    for l in open(fn):
        p=l.split()
        if len(p)<4: continue
        try: ev.append((int(p[0]),int(p[1],16),int(p[2],16),int(p[3],16)))
        except ValueError: pass
    return ev
def analyse(fn, verbose=True):
    ev=load(fn)
    CLK,DAT,RST=2,3,4
    prev=None; rises=[]; falls=[]; dchg=[]; rst=[]
    for c,lv,cd,pd in ev:
        if prev is not None:
            ch=lv^prev[1]
            if ch>>CLK&1: (rises if lv>>CLK&1 else falls).append(c)
            if ch>>DAT&1: dchg.append((c,lv>>DAT&1,cd>>DAT&1,pd>>DAT&1))
            if ch>>RST&1: rst.append((c,lv>>RST&1))
        prev=(c,lv,cd,pd)
    print("reset changes:",rst)
    print("clock: %d rises, first fall %d, last rise %d"%(len(rises),falls[0],rises[-1]))
    per=sorted(set(b-a for a,b in zip(falls,falls[1:]))); print("fall-to-fall periods:",per[:10])
    lows=sorted(set(r-f for f,r in zip(falls,rises[1:] if rises[0]<falls[0] else rises))); print("low widths:",lows[:10])
    # data change offsets relative to preceding clock fall
    import bisect
    offs={}
    for c,l,cd,pd in dchg:
        i=bisect.bisect_right(falls,c)-1
        if i<0: continue
        o=c-falls[i]
        k=("part" if pd or (not l and False) else "chip")
        offs.setdefault(o,0); offs[o]+=1
    print("data-change offsets after clock fall:",sorted(offs.items()))
    # sample at rises: level just before the rise
    def level_at(t):
        # last event with cycle<=t
        lo,hi=0,len(ev)-1
        while lo<hi:
            m=(lo+hi+1)//2
            if ev[m][0]<=t: lo=m
            else: hi=m-1
        return ev[lo]
    bits=[]
    for r in rises:
        e=level_at(r)
        bits.append((e[1]>>DAT&1, e[2]>>DAT&1, e[3]>>DAT&1, r))
    i=0; fr=[]
    while i<len(bits):
        if bits[i][0]: i+=1; continue
        f=bits[i:i+12]
        if len(f)<12: break
        b=sum(x[0]<<k for k,x in enumerate(f[1:9]))
        ok=(sum(x[0] for x in f[1:10])&1)==0 and f[10][0] and f[11][0]
        who="part" if any(x[2] for x in f) else "chip"
        fr.append((i,who,b,ok)); i+=12
    last=None
    for i,who,b,ok in fr:
        print("%s bit %4d (+%s) %s %02X %s"%(who, i, "" if last is None else i-last-12, "", b, "" if ok else "BAD"))
        last=i
    return ev
if __name__=="__main__": analyse(sys.argv[1])
