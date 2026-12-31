import main, chip
b,w=main.transaction()
print(len(b),len(b)//8,w)
for p in (720,960):
    img=main.program(len(b)//8,p)
    print(chip.check(img))
