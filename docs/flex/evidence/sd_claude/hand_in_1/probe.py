import chip, pe_isa as I
import sdlib as S

for name, lanes in (("init", S.init_image()), ("cmd", S.cmd_image([(7, 0x12340000, 6), (13, 0x12340000, 6)])),
                    ("write", S.write_image(1000000)), ("read", S.read_image(1000000))):
    img = chip.build(lanes)
    n = sum(1 for w in range(120) if img[32 + 4 * w:36 + 4 * w] != I.STORE_FILLER)
    print(name, "words", n, "check:", chip.check(img))
img = chip.build(S.write_image(1000000, b"\x12\x34\x56\x78"))
print("pattern write check:", chip.check(img))
