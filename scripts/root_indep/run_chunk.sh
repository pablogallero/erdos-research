#!/bin/sh
# Session 200: run one chunk of enum_root.py and print one ledger line (same format as notes/data/root-indep/K6-E1-chunks.txt).
# Usage: run_chunk.sh K E CHUNK TIMEOUT [LO,HI]   (optional 5th arg = --last-range, session 201)
#      e.g.  run_chunk.sh 6 1 5,7,47,293 1500 >> notes/data/root-indep/K6-E1-chunks.txt
# The full --list output stays in /tmp/ri (too big for the repo); exit 3 = timeout (prints a TIMEOUT line, do not append it as done).
K=$1; E=$2; C=$3; T=$4; LR=$5
D=$(dirname "$0"); mkdir -p /tmp/ri
O=/tmp/ri/k$K-E$E-$C${LR:+-r$LR}.txt
S=$(date +%s)
timeout "$T" nice -n 10 python3 -I "$D/enum_root.py" "$K" "$E" --chunk="$C" ${LR:+--last-range=$LR} --list > "$O" 2> "$O.err"
RC=$?
if [ $RC -eq 124 ]; then echo "chunk=$C${LR:+ range=$LR} TIMEOUT at ${T} s"; exit 3; fi
H=$(grep '^[0-9]' "$O" | sort -n | sha256sum | cut -c1-16)
echo "chunk=$C${LR:+ range=$LR} exit=$RC secs=$(( $(date +%s) - S )) sha=$H $(grep '^K=' "$O" | cut -d: -f2 | sed 's/, stats.*//; s/ \[\]//g')"
