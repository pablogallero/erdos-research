#!/bin/sh
# Session 199: resumable per-root runner for enum_root.py. Appends one summary line per finished root to the ledger
# notes/data/root-indep/K<K>-roots.txt (count, weird, unknown, sha256 of the sorted --list output); roots already in the
# ledger are skipped. The full lists stay in /tmp (too big for the repo). Usage: run_roots.sh K E_FROM E_TO [TIMEOUT_PER_ROOT]
K=$1; A=$2; B=$3; T=${4:-1200}
D=$(dirname "$0"); L="$D/../../notes/data/root-indep/K$K-roots.txt"; mkdir -p /tmp/ri
touch "$L"
E=$A
while [ "$E" -le "$B" ]; do
  if grep -q "^E=$E " "$L"; then E=$((E + 1)); continue; fi
  S=$(date +%s)
  timeout "$T" nice -n 10 python3 -I "$D/enum_root.py" "$K" "$E" --list > "/tmp/ri/k$K-E$E.txt" 2> "/tmp/ri/k$K-E$E.err"
  RC=$?
  if [ $RC -eq 124 ]; then echo "E=$E timeout after ${T}s (not recorded)"; exit 3; fi
  H=$(grep '^[0-9]' "/tmp/ri/k$K-E$E.txt" | sort -n | sha256sum | cut -c1-16)
  echo "E=$E exit=$RC secs=$(( $(date +%s) - S )) sha=$H $(grep '^K=' "/tmp/ri/k$K-E$E.txt" | cut -d: -f2 | sed 's/, stats.*//')" >> "$L"
  tail -1 "$L"
  E=$((E + 1))
done
