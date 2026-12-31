from main import *
for p in [reset(),power_up(),command(2),command(3),command(7,1<<16),command(24,BLOCK,PAYLOAD),busy_clocks(),command(17,BLOCK)]:
    print('length',p.pc,'pushes',len(p.pushes),'checks:',chip.check(p.image()))
for idx,arg in [(0,0),(8,0x1aa),(55,0),(41,0x40ff8000),(2,0),(3,0),(7,0x12340000),(24,BLOCK),(17,BLOCK)]:
    print(idx,packet(idx,arg).hex())
print(crc16(PAYLOAD).hex(),crc16(bytes([255])*512).hex())
