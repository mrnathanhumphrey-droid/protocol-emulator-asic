# Two-way Ethernet ping on the bench, 2026-12-27: PASS

PC - unmanaged gigabit switch - LAN8720 module - two wires - the chip (FPGA build HW-SB6, 60 MHz) - four 220 ohm
resistors - MagJack - the same switch - PC. The PC's port ran at 1 Gb/s; the switch does the change to 10 Mb/s.

| Run | Record | Requests answered | Accepted by Windows, same 16 bytes | Controls silent |
|---|---|---|---|---|
| LAN8720 set-up | eth_phy_..._151836 | - | ID 0007 C0F1, 10 Mb/s read back | - |
| 1 | eth_ping_..._152327 | 5 of 6 (1 ARP, 4 pings) | 4 | 2 of 2 |
| 2 | eth_ping_..._152455 | 21 of 21 (1 ARP, 20 pings) | 20 | 2 of 2 |
| 3 | eth_ping_..._152640 | 21 of 21 (1 ARP, 20 pings) | 20 | 2 of 2 |

The script prints "20 of 21 requests answered" for runs 2 and 3: it counts pings accepted by Windows. The other request
was an ARP, which the chip also answered.

**The miss:** in run 1, request 4 failed its frame check in the capture (240 edges recorded; a good ping has about 155 to
160) and was not answered. Cause not known. It is 1 of the 54 windows in the three runs, controls included.

**Wireshark**, on the PC's port during runs 2 and 3: `eth_ping_2026-12-27_wireshark.pcap`. `fpga/host/eth_wireshark_match.py`
finds all 40 answered pings as one request and one reply each, the reply's IP packet byte for byte the one in the record
with both checksums right, all 4 controls as requests with no reply, and no reply left over. Replies come 316 to 319 ms
after the request; that time is mostly this script and its serial link, not the chip.
Two more requests in the capture have no reply: Windows held each back until the chip had answered its ARP, and the chip
was not listening by then. The committed capture holds only the ARP and ping packets, with 0A0000000001 in place of the
PC's own MAC address.

**Who does what:** the LAN8720 turns the cable's signal into logic levels. The chip captures those and builds and sends
every frame. The script on the PC decodes the capture and works out the answer's bytes. The Pico sends link pulses only.
