"""can_dongle.py -- the bench's USB-CAN adapter (CANable 2.0, slcan firmware normaldotcom/canable2) for B10.

    python fpga/host/can_dongle.py info  [--port COM7]
    python fpga/host/can_dongle.py send  [--port COM7] [--seconds 20] [--period-ms 10]
    python fpga/host/can_dongle.py listen [--port COM7] [--seconds 20]

send:   500 kbit/s, NORMAL mode: ID 123h, DLC 2, data A5 5A every --period-ms (the can_ack sheet's
        frame). Without an ACK on the bus the adapter's controller retries the same frame (CAN
        rule), so outside the chip's run the wire shows back-to-back retries; inside the run the
        chip ACKs and one frame goes out per period. Prints what it sent and anything it heard.
listen: 500 kbit/s, LISTEN-ONLY (it never ACKs and never drives the bus): the can_frames Pico runs;
        prints every frame heard with its time.

slcan commands used (canable2 firmware): C close, S6 = 500 kbit/s, O open normal, L open
listen-only, tIIILDD.. a standard frame, V version. Every reply is read back and printed.
Plain text over the adapter's USB serial port; nothing else on the PC is touched.
"""
import argparse
import sys
import time

import serial

ID, DATA = 0x123, bytes([0xA5, 0x5A])
READ_CHUNK = 1024                      # serial read size (bytes): the adapter's text replies


def _open(port):
    s = serial.Serial(port, 115200, timeout=0.05)
    s.reset_input_buffer()
    return s


def _cmd(s, c):
    s.write(c + b"\r")
    time.sleep(0.05)
    return s.read(READ_CHUNK)


def _frames(buf):
    """slcan text -> [(id, data)] for the 't' (standard) frames in it; the rest is returned raw"""
    out, rest = [], []
    for line in buf.split(b"\r"):
        if line[:1] == b"t" and len(line) >= 5:
            try:
                fid, n = int(line[1:4], 16), int(line[4:5], 16)
                out.append((fid, bytes.fromhex(line[5:5 + 2 * n].decode())))
            except ValueError:
                rest.append(line)
        elif line:
            rest.append(line)
    return out, rest


def cmd_info(a):
    s = _open(a.port)
    print("close:", _cmd(s, b"C"), "version:", _cmd(s, b"V"))
    s.close()
    return 0


def _run(a, mode):
    s = _open(a.port)
    print("close %r, 500 kbit/s %r, open %s %r" % (_cmd(s, b"C"), _cmd(s, b"S6"),
                                                  "NORMAL" if mode == b"O" else "LISTEN-ONLY", _cmd(s, mode)))
    frame = b"t%03X%d%s" % (ID, len(DATA), DATA.hex().upper().encode())
    t0, sent, heard, other, nxt = time.time(), 0, [], [], time.time()
    buf = b""
    try:
        while time.time() - t0 < a.seconds:
            if mode == b"O" and time.time() >= nxt:
                s.write(frame + b"\r")
                sent += 1
                nxt += a.period_ms / 1000.0
            buf += s.read(READ_CHUNK)
            if b"\r" in buf:
                done, buf = buf.rsplit(b"\r", 1)
                fr, rest = _frames(done + b"\r")
                heard += [(round(time.time() - t0, 3), f) for f in fr]
                other += [x for x in rest if x not in (b"z", b"Z")]
            time.sleep(0.001)
    finally:
        print("close %r" % _cmd(s, b"C"))
        s.close()
    if mode == b"O":
        print("SENT %d x %s (ID %03Xh, data %s) over %.1f s" % (sent, frame.decode(), ID, DATA.hex(" ").upper(),
                                                                 a.seconds))
    print("HEARD %d frame(s)%s" % (len(heard), "" if not heard else ": first %s" % heard[:5]))
    for t, (fid, d) in heard[:40]:
        print("  %7.3f s  ID %03Xh  %s" % (t, fid, d.hex(" ").upper()))
    if other:
        print("other replies (first 10): %s" % other[:10])
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("info", "send", "listen"):
        p = sub.add_parser(name)
        p.add_argument("--port", default="COM7")
        if name != "info":
            p.add_argument("--seconds", type=float, default=20.0)
        if name == "send":
            p.add_argument("--period-ms", type=float, default=10.0)
    a = ap.parse_args()
    if a.cmd == "info":
        return cmd_info(a)
    return _run(a, b"O" if a.cmd == "send" else b"L")


if __name__ == "__main__":
    sys.exit(main())
