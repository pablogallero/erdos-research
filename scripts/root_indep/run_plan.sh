#!/bin/sh
# Session 204: run the items of a plan file (plan_splits.py output, one "CHUNK RANGE EST" per line, RANGE '-' = whole chunk)
# that are not in the ledger yet, one at a time, largest-risk-free order = file order. No item starts after STOP (UTC epoch).
# A finished item (exit=0) is appended to the ledger at once; every result line (TIMEOUT, exit 1/2 too) also goes to
# /tmp/ri/plan-log.txt. exit=1 (weird) or exit=2 (unknown/edge) stops the loop: look at it before anything else.
# Usage: run_plan.sh PLAN LEDGER STOP_EPOCH [TIMEOUT=900]
#   e.g. timeout 5400 sh scripts/root_indep/run_plan.sh notes/data/root-indep/K6-E1-plan-s204.txt \
#          notes/data/root-indep/K6-E1-chunks.txt $(date -d '2026-12-14 13:50 UTC' +%s)
# Then: python3 -I scripts/root_indep/check_cover.py LEDGER --list-gaps (exit 0 = root complete, no overlap).
PLAN=$1; LEDGER=$2; STOP=$3; T=${4:-900}
D=$(dirname "$0"); mkdir -p /tmp/ri
grep -v '^#' "$PLAN" | while read -r C R EST; do
  [ -z "$C" ] && continue
  [ "$R" = "-" ] && R=""
  if grep -q "^chunk=$C${R:+ range=$R} exit=0 " "$LEDGER"; then continue; fi
  if [ "$(date +%s)" -ge "$STOP" ]; then echo "STOP before $C $R" >> /tmp/ri/plan-log.txt; break; fi
  L=$(sh "$D/run_chunk.sh" 6 1 "$C" "$T" $R)
  echo "$L est=$EST" >> /tmp/ri/plan-log.txt
  case "$L" in
    *" exit=0 "*) echo "$L" >> "$LEDGER" ;;
    *" exit=1 "*|*" exit=2 "*) echo "STOPPED: $L" >> /tmp/ri/plan-log.txt; break ;;
  esac
done
echo "PLAN LOOP END $(date -u)" >> /tmp/ri/plan-log.txt
