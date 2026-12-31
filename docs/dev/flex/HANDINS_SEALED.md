# Flexibility trial: the ten hand-ins and first drafts, sealed

Written 2026-12-28, after the last author handed in and before any of these programs ran on the bench. The rule is in
`FLEX_ADDENDUM_2.md`: the files run on the bench have these sha256 values, and nobody changes them.

`main.py` is the program. The other files are the author's own checks and models. Each value below was computed from the saved file and
matches the value the session recorded when the file was saved.

| Task | Author | First draft saved | Simulator runs | Output tokens | `main.py` same in both |
|---|---|---|---|---|---|
| sd | claude-fable-5-2 | 2026-12-28 12:29 | 14 | 124937 | no |
| sd | gpt-6.3-astra | 2026-12-28 12:54 | 6 | 18952 | no |
| am2302 | claude-fable-5-2 | 2026-12-28 13:07 | 6 | 42112 | no |
| am2302 | gpt-6.3-astra | 2026-12-28 13:26 | 2 | 5909 | yes |
| avr_tpi | claude-fable-5-2 | 2026-12-28 13:40 | 7 | 83500 | no |
| avr_tpi | gpt-6.3-astra | 2026-12-28 13:57 | 6 | 10710 | no |
| stm8_swim | claude-fable-5-2 | 2026-12-28 14:14 | 17 | 166983 | no |
| stm8_swim | gpt-6.3-astra | 2026-12-28 14:45 | 17 | 19964 | no |
| hd44780 | claude-fable-5-2 | 2026-12-28 15:19 | 3 | 62065 | no |
| hd44780 | gpt-6.3-astra | 2026-12-28 15:23 | 3 | 4210 | no |

Two sessions broke and were started again from the beginning, as the rules say. Neither had run the simulator or saved a draft. Both records are kept
and will be published:

- `sd_claude_1228_121333`: our own log writer failed on a character it could not print.
- `hd44780_claude_1228_145503`: the account that pays for the author ran out of credit.

| File | sha256 |
|---|---|
| `sd_claude_1228_121501/first_draft/main.py` | `a755980d9023dce389e37ba63d8dcc518ce408ec4126d0e59ba6b71054bdb6bf` |
| `sd_claude_1228_121501/first_draft/part.v` | `a42c8ff9fbb37e9a8cbdcbc8929aa70759ef93e54f131e6a07ccd936cdd78ebb` |
| `sd_claude_1228_121501/first_draft/probe.py` | `2a23ea4800597b79de0e6c6781ada05d461cc9869ba678dd737de1f34326c299` |
| `sd_claude_1228_121501/first_draft/sdlib.py` | `73aedcd6b2e217a53cc94693738b75ea13a35bd0546672a2dce31b3484343f3d` |
| `sd_claude_1228_121501/hand_in_1/dbg.py` | `b90e86776394df91ffe3aaeb174837ccb0fe737320d6549776bba9f7484c5b4d` |
| `sd_claude_1228_121501/hand_in_1/decode.py` | `409cd92f2372863c146a1d73b424564fca3f6df820785dcfc18a1c30a3bbeddf` |
| `sd_claude_1228_121501/hand_in_1/main.py` | `8ea7855a0e06d64340859144ef4049067a848b9553593e65f98e00be859a177f` |
| `sd_claude_1228_121501/hand_in_1/part.v` | `86257463beb0713a8055a67a9fa1c7d1e3b402703ce9d0d8cdee5b99ab5585eb` |
| `sd_claude_1228_121501/hand_in_1/probe.py` | `d1a15c0e8572577c75186d543c3d6369acb803d20acf4f08b5de842041eb3fff` |
| `sd_claude_1228_121501/hand_in_1/sdlib.py` | `6aca934057dcea1d76c4f54f5918bdb1153a3f42becf0f848764b162df812bd3` |
| `sd_gpt_1228_124938/first_draft/check.py` | `8c05d6722c2ff4e8a993f3590ce5563e83142663c0b2ee6541435f297ce6d6c9` |
| `sd_gpt_1228_124938/first_draft/main.py` | `f5f984a6eed784a08be4f98120f4cab35aae527af70c98b2bba43c694d8548cb` |
| `sd_gpt_1228_124938/first_draft/part.v` | `5ecf70d9942ef6982cf94bd0a844591e02691d98cc63b6eae796bb151479bc0e` |
| `sd_gpt_1228_124938/hand_in_1/main.py` | `4b8947466b776189613aa777d13b4770b0fe38a5fedd789d2b7cbea0e42b7cba` |
| `am2302_claude_1228_130140/first_draft/main.py` | `e3085f6551d21cdc0f2ce68bb8fa43fb704590b5a2ad40acc25c2af61a8e6bc9` |
| `am2302_claude_1228_130140/first_draft/part.v` | `ab1261cf9e7ee55c996caaad5224a19f2729549e024918bb545985edbe542571` |
| `am2302_claude_1228_130140/first_draft/t1.py` | `54cd99b9efd819432e16b90a7b883faea7a5502a4c9b4e8c7ef6f22b8b3171c3` |
| `am2302_claude_1228_130140/first_draft/t2.py` | `dd1acc90c7554be6ce2a625309b85f5dd293651bf89af883965358acc59a1b99` |
| `am2302_claude_1228_130140/first_draft/tb.v` | `d6d8731787ec920df7d4b9b87fc79c2a6dcc8aa751edc41c748878fa5f79f1bb` |
| `am2302_claude_1228_130140/hand_in_1/main.py` | `bbbe380e6d5f743f79d2c68953b8acc53b5142cb4ee9602fccf71a414707b0b1` |
| `am2302_claude_1228_130140/hand_in_1/part.v` | `ab1261cf9e7ee55c996caaad5224a19f2729549e024918bb545985edbe542571` |
| `am2302_gpt_1228_132410/first_draft/check.py` | `10d82f54ed94c5ad01a009448e30e4ae99b824675e9161473df394859eb6899d` |
| `am2302_gpt_1228_132410/first_draft/main.py` | `cafaf4bfc2920a2d26c6a3539da98cf76b3d0ad84a030da461851cd5fcc09f30` |
| `am2302_gpt_1228_132410/first_draft/part.v` | `a54ae6847181ff7ed00addf21094c8724b85ed043b4ce0dea510cff4c6dd4bed` |
| `am2302_gpt_1228_132410/hand_in_1/main.py` | `cafaf4bfc2920a2d26c6a3539da98cf76b3d0ad84a030da461851cd5fcc09f30` |
| `avr_tpi_claude_1228_133205/first_draft/build_only.py` | `ee2f54b78f3fe194adbdd472ce516e91aeceecc41c353898cbecb336066af5fa` |
| `avr_tpi_claude_1228_133205/first_draft/main.py` | `66e27db056d67d175bf13d2f25a580fa7e771e6af831f123a40ea89a7c5f174b` |
| `avr_tpi_claude_1228_133205/first_draft/part.v` | `540ce0554f74b66c69cbe44f92368ea2e3db8e91ad62787c31e038437bea13f0` |
| `avr_tpi_claude_1228_133205/first_draft/tb.v` | `b0e124aedf6918a719509c8bf96c008dc6f94e0c538e7f0c3d9637bf038cf487` |
| `avr_tpi_claude_1228_133205/hand_in_1/build_only.py` | `ee2f54b78f3fe194adbdd472ce516e91aeceecc41c353898cbecb336066af5fa` |
| `avr_tpi_claude_1228_133205/hand_in_1/main.py` | `54104ca3b9a661d1864dc1cc91d79c59ba6230e95e4c710c6649c9786e6be8be` |
| `avr_tpi_claude_1228_133205/hand_in_1/part.v` | `dc6c983294a1ca7f01007362265d8ad0b43f470cfcb300626bc6398aa995c976` |
| `avr_tpi_claude_1228_133205/hand_in_1/wav.py` | `58f43df0fa302fbb3e7a75c224e27ee1f23ddaf68c60966d34bb73673b482e52` |
| `avr_tpi_gpt_1228_135459/first_draft/check.py` | `d50b5d63831d240bb6e4c9dd0fc56082d187bead90ce7dbf187db80647a0c05b` |
| `avr_tpi_gpt_1228_135459/first_draft/main.py` | `cf48928050f77f100e7a35d2e4764818ed7426bd5f2831ad99cc095fae6f8a7d` |
| `avr_tpi_gpt_1228_135459/first_draft/part.v` | `514019f7386ce4c7122fd5a1e4abd4fa332ec2c91a6b2298e59bb46fd316e02d` |
| `avr_tpi_gpt_1228_135459/hand_in_1/main.py` | `3844646ab1de75668fc31156fe2e55e238c8df310d98a3a0e58b0cb914070536` |
| `stm8_swim_claude_1228_140036/first_draft/check.py` | `61ec5eda75f4219d5c1201bc5c7e8f3769494d5ff5707137b1773192968cc6c3` |
| `stm8_swim_claude_1228_140036/first_draft/main.py` | `824976dc89694e47ce2aa78274392234bcdd01f48fe6e3bf1250bfa8d7ee587c` |
| `stm8_swim_claude_1228_140036/first_draft/part.v` | `00920428a9b14888346bcc48de86df99f2eeca0946278d2599ef2f7387afdfbf` |
| `stm8_swim_claude_1228_140036/first_draft/tb/tb.v` | `5ebdf3e930a3c50631d1c2378e72f256071e92fc0ce426a3f30ee08e4c4d6c93` |
| `stm8_swim_claude_1228_140036/first_draft/tb/tb.vvp` | `7d16116d39053129eab281be075b04d6cbb5217182f8b258c368efcd5ecf56d1` |
| `stm8_swim_claude_1228_140036/hand_in_1/check.py` | `59d807e0b634e9ae9f28517f9cf12081ccb93d269bf56ba28fcc5f8cf9310ef8` |
| `stm8_swim_claude_1228_140036/hand_in_1/main.py` | `0a00aa197d0259c5bfd5393e8821b5adb89b9e1983aed2f3e8d5b04dd593b88d` |
| `stm8_swim_claude_1228_140036/hand_in_1/part.v` | `00920428a9b14888346bcc48de86df99f2eeca0946278d2599ef2f7387afdfbf` |
| `stm8_swim_gpt_1228_144109/first_draft/check.py` | `7ddcba1f1e1a14e95a46c31f242895d7fd16aa33b662a6354d444f97c2dd6c7f` |
| `stm8_swim_gpt_1228_144109/first_draft/main.py` | `21f2628dbaa9762b47cd2bf88f266441448899afb533c2aead75f64a0c20fce6` |
| `stm8_swim_gpt_1228_144109/first_draft/part.v` | `eca9a5c3109793206dae585e9d2ae2109b6d6cecd087e2e6a656e1f8e2d5299f` |
| `stm8_swim_gpt_1228_144109/hand_in_1/main.py` | `f2cb499205889c54b164b37b9af7d38423586a774db378570b90a4cc941a40c7` |
| `hd44780_claude_1228_150957/first_draft/check.py` | `445ef86bb72d99140df7252453220b58963fae65923d94405c05f0808a127d0d` |
| `hd44780_claude_1228_150957/first_draft/emu.py` | `7c77943d288c0a2f3a425613e1b85bfa0031af3d432c4da813ae9d6369d0750f` |
| `hd44780_claude_1228_150957/first_draft/lcdmodel.py` | `86de6f4a875d99d788e68e524397ea88477216d01d913f181f9de2b373c4e410` |
| `hd44780_claude_1228_150957/first_draft/lcdprog.py` | `7b4b361c7561c2a815ba1ff13e536fca074656949932bc4aedc954aa2c472154` |
| `hd44780_claude_1228_150957/first_draft/main.py` | `a9a1b3fc6c43137761b26dbde0adc846fd668f155be6b61101a801040def2e45` |
| `hd44780_claude_1228_150957/hand_in_1/check.py` | `445ef86bb72d99140df7252453220b58963fae65923d94405c05f0808a127d0d` |
| `hd44780_claude_1228_150957/hand_in_1/emu.py` | `7c77943d288c0a2f3a425613e1b85bfa0031af3d432c4da813ae9d6369d0750f` |
| `hd44780_claude_1228_150957/hand_in_1/lcdmodel.py` | `86de6f4a875d99d788e68e524397ea88477216d01d913f181f9de2b373c4e410` |
| `hd44780_claude_1228_150957/hand_in_1/lcdprog.py` | `fd782be00fa44c256f9fc79c030f15650e2d1596a404a231780b91a9f74140c5` |
| `hd44780_claude_1228_150957/hand_in_1/main.py` | `7aec296e2080bde634f30395cc735b044edd5113a5486a64cd94a9a224f6d409` |
| `hd44780_gpt_1228_152208/first_draft/main.py` | `acd4c854d66fd4116642cfd9507a10d665c26040c733acd01ac78eb986e72648` |
| `hd44780_gpt_1228_152208/hand_in_1/main.py` | `ce124ec8b240b02afbb7ab56ac1aae85a36cb4c16770f19ca7c7855d803779fc` |
