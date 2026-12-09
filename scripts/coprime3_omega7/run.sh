#!/bin/sh
# Independent check of "odd weird, 3 ∤ n ⇒ ω ≥ 8" (session 176; exact since session 179). About 30 s. Usage: sh run.sh WORKDIR
# Primary stage: exact.c (GMP integers, no floating point): enumeration + region test. Cross-check: the float programs
# enum.c/region.c of session 176 must give the same vectors. Control: brute_small.py against exact.c with tiny caps.
set -e
D=$(cd "$(dirname "$0")" && pwd); W=${1:-/tmp/coprime3-omega7}; mkdir -p "$W"
python3 -I "$D/tuples.py"
gcc -O2 -o "$W/exact" "$D/exact.c" -lgmp
gcc -O2 -o "$W/enum" "$D/enum.c" -lm; gcc -O2 -o "$W/region" "$D/region.c" -lm
for d in 3 4; do for t in 23 37; do   # control: exact.c = brute force (Fractions) when the caps are tiny
  "$W/exact" $d 5 7 11 13 17 19 $t 2>/dev/null | sed -n 's/^V //p' | sort > "$W/ctl_a.txt"
  python3 -I "$D/brute_small.py" $d 5 7 11 13 17 19 $t | sort > "$W/ctl_b.txt"
  cmp -s "$W/ctl_a.txt" "$W/ctl_b.txt" || { echo "control mismatch d=$d t=$t"; exit 1; }
done; done
for c in "3 23" "3 37" "4 29"; do   # control: every primitive vector above tiny caps is flagged by the exact region test
  set -- $c; "$W/exact" $1 5 7 11 13 17 19 $2 > "$W/ctl_r.txt" 2>/dev/null
  python3 -I "$D/region_control.py" "$W/ctl_r.txt" $1 2 5 7 11 13 17 19 $2
done
for t in 23 29 31 37; do
  "$W/exact" 12 5 7 11 13 17 19 $t > "$W/exact_$t.txt"
  ! grep -q '^FLAG' "$W/exact_$t.txt" || { echo "exact region flags for $t"; exit 1; }
  sed -n 's/^V //p' "$W/exact_$t.txt" | sort > "$W/cand_$t.txt"
  "$W/enum" 12 5 7 11 13 17 19 $t 2>/dev/null | sed 's/ *$//' | sort > "$W/float_$t.txt"
  "$W/region" 12 5 7 11 13 17 19 $t > "$W/region_$t.txt"
  test ! -s "$W/region_$t.txt" || { echo "float region flags for $t"; exit 1; }
done
# float candidates are a superset; after the exact filter of check_pp.py both must give the same 229 numbers
python3 -I "$D/check_pp.py" "$W/witnesses.txt" "$W/cand_23.txt" "$W/cand_29.txt" "$W/cand_31.txt" "$W/cand_37.txt"
for t in 23 29 31 37; do cp "$W/float_$t.txt" "$W/fl_cand_$t.txt"; done
python3 -I "$D/check_pp.py" "$W/witnesses_float.txt" "$W/fl_cand_23.txt" "$W/fl_cand_29.txt" "$W/fl_cand_31.txt" "$W/fl_cand_37.txt" > /dev/null
cmp -s "$W/witnesses.txt" "$W/witnesses_float.txt" || { echo "exact and float stages disagree"; exit 1; }
echo "OK: exact and float stages agree"
