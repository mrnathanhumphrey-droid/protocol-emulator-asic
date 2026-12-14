"""Live DS18B20 palm / gradient series on the bench switchboard -- a filmable console.
Usage (repo root): python fpga/host/ds18b20_series.py <label: hold|release> <runs> <prog log> <build log>
(the logs as bench.py run's --prog-log / --build-log; NO_PAUSE=1 skips the closing Enter prompt)
Each run is a full bench.py run (its own record); the console prints time, temperature and a bar."""
import subprocess, sys, os, re, time, json

label, runs = sys.argv[1], int(sys.argv[2])
P, B = os.path.abspath(sys.argv[3]), os.path.abspath(sys.argv[4])
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
outdir = os.path.join('fpga', 'bench', 'switchboard', 'records', 'ds18b20_palm_' + time.strftime('%Y-%m-%d'))
os.makedirs(outdir, exist_ok=True)
sha = subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True).stdout.strip()

os.system('cls')
print('=' * 64)
print('  ProtocolEmulator bench -- 1-Wire DS18B20 through the switchboard')
print('  series: %s   runs: %d   commit: %s' % (label.upper(), runs, sha))
print('  every line = one full chip run: reset, ROM read, Convert T, scratchpad + CRC')
print('=' * 64)
print('   run    time     temp      ')
rows, t0 = [], time.time()
for i in range(1, runs + 1):
    rec = os.path.join(outdir, '%s_r%02d.json' % (label, i))
    o = subprocess.run([sys.executable, r'fpga\host\bench.py', 'run', 'COM6', r'fpga\bench\switchboard\progs\ds18b20\config.json',
                        '--record', rec, '--prog-log', P, '--build-log', B],
                       stdin=subprocess.DEVNULL, capture_output=True, text=True)
    t = time.time() - t0
    ok = 'BENCH-RUN: PASS' in o.stdout
    m = re.search(r"'temperature_c': ([-0-9.]+)", o.stdout)
    temp = float(m.group(1)) if m else None
    rows.append(dict(run=i, t_s=round(t, 2), temp_c=temp, verdict='PASS' if ok else 'FAIL', record=rec))
    if temp is None:
        print('   %3d  %6.1f s   (no reading)  %s' % (i, t, 'PASS' if ok else 'FAIL'), flush=True)
    else:
        bar = '#' * max(0, int(round((temp - 20.0) * 3)))
        print('   %3d  %6.1f s   %6.2f C  %s%s' % (i, t, temp, bar, '' if ok else '   FAIL'), flush=True)
json.dump(dict(label=label, commit=sha, rows=rows), open(os.path.join(outdir, '%s_series.json' % label), 'w'), indent=1)
good = [r for r in rows if r['verdict'] == 'PASS']
temps = [r['temp_c'] for r in good if r['temp_c'] is not None]
print('-' * 64)
if temps:
    print('  %d/%d PASS   start %.2f C   end %.2f C   change %+.2f C' % (len(good), len(rows), temps[0], temps[-1], temps[-1] - temps[0]))
print('  saved: %s' % outdir)
if not os.environ.get('NO_PAUSE'):
    input('\n  press Enter to close this window ')
