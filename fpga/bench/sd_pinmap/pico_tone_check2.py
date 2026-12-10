from machine import Pin, PWM, mem32
import time
pwm = PWM(Pin(15)); pwm.freq(1000); pwm.duty_u16(32768)
SIO_IN = 0xd0000004
t0=time.ticks_us(); last=(mem32[SIO_IN]>>15)&1; edges=0; highs=0; n=0
while time.ticks_diff(time.ticks_us(), t0) < 100000:
    v=(mem32[SIO_IN]>>15)&1; n+=1; highs+=v
    if v and not last: edges+=1
    last=v
print('GP15 pad: rising edges in 100 ms =', edges, ' high fraction =', highs/n)
print('GPIO15 CTRL funcsel =', mem32[0x40028000 + 8*15 + 4] & 0x1f)
