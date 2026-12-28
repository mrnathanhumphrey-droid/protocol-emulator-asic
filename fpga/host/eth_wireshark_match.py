"""eth_wireshark_match -- match a Wireshark capture (classic pcap) against eth_ping records, by the 16 random bytes.

  python fpga/host/eth_wireshark_match.py <capture.pcap> <eth_ping record.json> [more records]

Each answered ping must be in the capture as one request and one reply, the reply's IP packet byte for byte the one in
the record, both checksums right. Each control must be there as a request with no reply. No reply may be left over.
"""
import sys,json,struct
b=open(sys.argv[1],'rb').read(); m=struct.unpack('<I',b[:4])[0]; div=1e9 if m==0xa1b23c4d else 1e6; assert m in(0xa1b23c4d,0xa1b2c3d4)
def ck(x):
    s=sum(struct.unpack('>%dH'%(len(x)//2),x))
    while s>>16: s=(s&65535)+(s>>16)
    return s==65535
i=24;P=[]
while i<len(b):
    s,u,n,_=struct.unpack('<IIII',b[i:i+16]); P.append((s+u/div,b[i+16:i+16+n])); i+=16+n
req,rep=[],[]
for t,f in P:
    if f[12:14]==b'\x08\x00' and f[23]==1: (req if f[34]==8 else rep if f[34]==0 else []).append((t,f))
print('packets',len(P),'requests',len(req),'replies',len(rep))
used=0
for p in sys.argv[2:]:
    d=json.load(open(p)); ok=n=0; ms=[]
    for k,s in enumerate(d['steps'],1):
        if s['heard']!='ping': continue
        n+=1; fr=bytes.fromhex(s['frame']); pl=fr[42:58]
        a=[x for x in req if x[1][42:58]==pl]; c=[x for x in rep if x[1][42:58]==pl]; used+=len(c)
        g=len(a)==1 and len(c)==(0 if s['control'] else 1)
        if g and c:
            f=c[0][1]; g=f[14:46+12]==bytes.fromhex(s['reply'])[14:58] and ck(f[14:34]) and ck(f[34:58]) and f[38:42]==a[0][1][38:42]
            ms.append((c[0][0]-a[0][0])*1e3)
        ok+=g
        if not g: print('  bad',k,len(a),len(c))
    print(p[-22:],'matched',ok,'of',n,'(controls included); reply after %.1f-%.1f ms'%(min(ms),max(ms)))
print('replies not in either record:',len(rep)-used)
