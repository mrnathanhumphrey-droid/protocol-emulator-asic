# Pico 2 test tone for the SD pin probe: 1 kHz square wave on GP15 (physical pin 20).
# Wire: GP15 -> 1 kOhm resistor -> one sniffer pin at a time; Pico GND -> board GND.
from machine import Pin, PWM
pwm = PWM(Pin(15))
pwm.freq(1000)
pwm.duty_u16(32768)
print("GP15: 1 kHz square wave on")
