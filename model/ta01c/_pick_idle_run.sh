#!/usr/bin/env bash
# recert-60 helper: pick the idlest core now (two /proc/stat samples), run one
# command pinned to it under a timeout and a 1 GB address-space cap.
set -uo pipefail
s1=$(grep '^cpu[0-9]' /proc/stat); sleep 1; s2=$(grep '^cpu[0-9]' /proc/stat)
core=$(paste <(echo "$s1") <(echo "$s2") | awk '{n=NF/2; t1=0;t2=0; for(i=2;i<=n;i++){t1+=$i; t2+=$(i+n)}; idle=($(n+5)-$5)+($(n+6)-$6); busy=(t2-t1)-idle; print busy, substr($1,4)}' | sort -n | head -1 | awk '{print $2}')
echo "idle core: $core"
ulimit -v 1048576
exec taskset -c "$core" timeout 600 "$@"
