#!/bin/sh
# Independent check of "odd weird, 3 ∤ n ⇒ ω ≥ 8" (session 176). About 10 s. Usage: sh run.sh WORKDIR
set -e
D=$(cd "$(dirname "$0")" && pwd); W=${1:-/tmp/coprime3-omega7}; mkdir -p "$W"
python3 -I "$D/tuples.py"
gcc -O2 -o "$W/enum" "$D/enum.c" -lm; gcc -O2 -o "$W/region" "$D/region.c" -lm
for t in 23 29 31 37; do
  "$W/enum" 12 5 7 11 13 17 19 $t > "$W/cand_$t.txt" 2>/dev/null
  "$W/region" 12 5 7 11 13 17 19 $t > "$W/region_$t.txt"
  test ! -s "$W/region_$t.txt" || { echo "region flags for $t"; exit 1; }
done
python3 -I "$D/check_pp.py" "$W/witnesses.txt" "$W/cand_23.txt" "$W/cand_29.txt" "$W/cand_31.txt" "$W/cand_37.txt"
