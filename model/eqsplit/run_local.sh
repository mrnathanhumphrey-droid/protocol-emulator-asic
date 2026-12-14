#!/usr/bin/env bash
# SPLIT EQUIVALENCE, LOCAL (WSL): run a folder staged by prep_jobs.py through runbox_eq.py, with a cap
# that can be CHANGED WHILE THE RUN IS GOING (12-07).
#   usage:  bash model/eqsplit/run_local.sh <staged folder (prep_jobs --work)> [work dir, default $HOME/eqrun_<name>]
#   env:    NPAR (8)  K_SLICES (120)  RESERVE_GB (12)  GUARD_GB (5) -- passed to runbox_eq.py
#   CAP:    <staged folder>/CAP_H holds the cap in hours ("8", "12.5") or "none". Written as 8 if absent;
#           reread every 60 s, so editing it extends, shortens or lifts the cap mid-run. A value that is
#           not a number or "none" is ignored (the last good cap stays, and run.log says so).
# The run starts in ITS OWN SESSION (setsid): only this watchdog stops it, by signalling its process
# group when the cap is reached. A wrapper or terminal ending does not take it down (12-07: killing a
# `timeout` wrapper took runbox with it). Keep this script's WSL session open for the whole run --
# WSL can shut an idle VM down, and that would end the run.
# On exit: run.rc, status.json, result.json, run.log copied back to the staged folder.
set -uo pipefail
S="$(cd "$1" && pwd)"; B="$(basename "$S")"; D="${2:-$HOME/eqrun_${B#eqrun_}}"
HERE="$(cd "$(dirname "$0")" && pwd)"
[ -f "$S/CAP_H" ] || echo 8 > "$S/CAP_H"
rm -rf "$D"; mkdir -p "$D"
cp -r "$S/jobs" "$S"/*.py "$S/manifest.json" "$S/toy.tgz" "$D/" || { echo STAGE_FAIL; exit 2; }
cd "$D" && tar xzf toy.tgz && bash "$HERE/make_bundle.sh" "$D/ybin.tgz" > bundle.log 2>&1 && tar xzf ybin.tgz \
  || { echo BUNDLE_FAIL; exit 2; }

cap_secs() {   # CAP_H -> seconds, "none" -> -1, anything else -> "" (ignored)
  local v; v="$(tr -d ' \r\n' < "$S/CAP_H" 2>/dev/null)"
  if [ "$v" = "none" ]; then echo -1
  elif [[ "$v" =~ ^[0-9]+(\.[0-9]+)?$ ]]; then awk -v h="$v" 'BEGIN{printf "%d", h * 3600}'
  fi
}

NPAR="${NPAR:-8}" K_SLICES="${K_SLICES:-120}" RESERVE_GB="${RESERVE_GB:-12}" GUARD_GB="${GUARD_GB:-5}" \
  setsid python3 runbox_eq.py > run.log 2>&1 < /dev/null &
PID=$!                        # setsid execs in place (a background child is no group leader): PID = runbox = its pgid
t0=$(date +%s); lim=$(cap_secs); [ -n "$lim" ] || lim=$((8 * 3600)); last=""
while kill -0 "$PID" 2>/dev/null; do
  new=$(cap_secs)
  if [ -z "$new" ]; then
    [ "$last" = "bad" ] || echo "CAP_H unreadable ($(head -c 40 "$S/CAP_H")): keeping $lim s" >> run.log; last=bad
  else
    [ "$new" != "$lim" ] && echo "CAP changed: $lim -> $new s at $(( $(date +%s) - t0 )) s" >> run.log
    lim=$new; last=ok
  fi
  if [ "$lim" -ge 0 ] && [ $(( $(date +%s) - t0 )) -ge "$lim" ]; then
    echo "CAP reached ($lim s): stopping the run's process group" >> run.log
    kill -TERM -- "-$PID" 2>/dev/null; sleep 30; kill -KILL -- "-$PID" 2>/dev/null
    break
  fi
  sleep 60
done
wait "$PID"; rc=$?
echo "rc=$rc" > run.rc
cp -f status.json result.json run.log run.rc "$S/" 2>/dev/null
echo "runbox rc=$rc"
