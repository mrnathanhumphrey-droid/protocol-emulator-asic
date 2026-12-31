# Flexibility trial: the judges and the task sheets, sealed

Written 2026-12-28, after the draw and before any author started. The judges were written by a separate session from the public specs,
the locked rules and the task sheets. That session was told not to read our protocol programs or planning notes. HD44780 has a judge because it runs
beside the drawn five; Oregon Scientific is NO PART and has none (`DRAW_RECORD.md`).

`python fpga/flex/judges/test_judges.py`: 20 of 20 good captures accepted, 78 of 78 planted bad captures refused. All of them are
synthetic: no judge had seen a capture of its real part when it was sealed.

Sealed twice on the same day, both times before any author started: the first version (commit `396b2af9`) said in the STM8 task sheet that
the part holds no program; its datasheet says it is delivered with a short loop. No judge changed.

After this, a judge changes only under the rule in `FLEX_ADDENDUM_2.md`, "If a judge is wrong". The values below are the sha256 of each file with
LF line ends, as git stores it.

| File | sha256 |
|---|---|
| `fpga/flex/judges/README.md` | `b5a93d354893bf058506e997f1091dae433015206ecf33c59ecda517068f423f` |
| `fpga/flex/judges/am2302.py` | `07492898ac3c870d0d2aff0d1ffc6182fe0842fe185bcc1955e292cc764eac68` |
| `fpga/flex/judges/avr_tpi.py` | `068ad3cdb2f0e581b8525910f80832b7d31d2f1a6e8fd6c7c9b8a604532c0381` |
| `fpga/flex/judges/common.py` | `0f4b705b50164af51d01c509b72747f5b9d03b1a1d2f35572b0ece12a5acfb95` |
| `fpga/flex/judges/hd44780.py` | `df75d6b9b0b596171a5718ab1a96ae6ce69f8c893af7280e1b26dcdc0e956a00` |
| `fpga/flex/judges/sd.py` | `4ab1cd87f6a5ab594172763d0a9aeed264b53c7146b2529ade0e01f87ddd719a` |
| `fpga/flex/judges/stm8_swim.py` | `4ed654abc6775dd180583f6014a71ace9de7972887c7167fd626489a9a535b19` |
| `fpga/flex/judges/test_judges.py` | `cea041d3ee0a1a564b1a486c6c920682b1a9491ff86b04c3fde3981d4cc3c538` |
| `fpga/flex/tasks/am2302/TASK.md` | `7ab76749461c37d25b0e3ecee435a28252996d60b2bbc488d6b4d987e6782b5c` |
| `fpga/flex/tasks/am2302/task.json` | `2fe476e33db973631fff25ede9a4cbb7b781cd5cf93455485c33afb18ce0f2c6` |
| `fpga/flex/tasks/avr_tpi/TASK.md` | `27e1da60ecc9021f0655f2c1d96302838e1c8b40fde51898fbd7705e800a6887` |
| `fpga/flex/tasks/avr_tpi/task.json` | `6594b4329b94b8c8c6eef8f30e59b6cca3e33180ecf7855fbd805814365457f0` |
| `fpga/flex/tasks/hd44780/TASK.md` | `ca4e4d654333cc8649b5778d2e0c6f34a1b0ade43e0b104ac48580b98d805452` |
| `fpga/flex/tasks/hd44780/task.json` | `7b56a5b7fd96f2c18675b2781ca944eabd8bdd9fbde8f19fc693aa9b651854d2` |
| `fpga/flex/tasks/sd/TASK.md` | `ed5dbde3ec270277bb9e034533b005d22cd4041b5a5a117599a320a39da44e18` |
| `fpga/flex/tasks/sd/task.json` | `efb745cfda02f65441b654ebb678a6805249a3257562834a2b3a798d5d79785a` |
| `fpga/flex/tasks/stm8_swim/TASK.md` | `c0d1bfb1aa1788faf301c4249b1ff8ea7580564daa20b1725221908c685db6f1` |
| `fpga/flex/tasks/stm8_swim/task.json` | `664ee581bcff9c944df5ca69d8bb95260506a19413c4d8a32341cb5efacf733d` |
