#!/bin/sh
# Replay the third-party Lean proof of "odd weird ⇒ ω ≥ 6" (the ω = 5 case of Erdős #470)
# from AndrewRegnier/erdos-470-six-primes against THIS repo's toolchain (Lean/Mathlib v4.35.0),
# outside the repo and outside lake. See notes/erdos-470.md (session 166) and
# notes/data/regnier-omega5/ledger.txt (which parts are already checked).
#
# The third-party repo has no licence, so its sources are NOT copied into this repo: they are
# downloaded at the pinned commit, checked against notes/data/regnier-omega5/manifest.sha256, and
# patched with our port diff (notes/data/regnier-omega5/port.patch: two Mathlib renames, plus the
# Formal Conjectures statement inlined verbatim in ExactNineFive.lean). Then scripts/regnier_split.py
# makes every certificate part LiteralPart<k> independent of the earlier parts (verbatim interface
# with `sorry`; the interface statements are proved for real in their own parts), so the ≈ 4 CPU-h
# of certificates can be checked a few parts per session.
#
# usage: sh scripts/regnier-omega5-replay.sh WORKDIR support      # the 22 support modules (≈ 10 min)
#        sh scripts/regnier-omega5-replay.sh WORKDIR parts A B    # split parts A..B (numbers 0..56)
#        sh scripts/regnier-omega5-replay.sh WORKDIR final        # support + split ExactNineFive (+ axioms)
# Oleans go to WORKDIR/out (support) and WORKDIR/splitout (split files); logs to WORKDIR/log.
# Existing oleans are skipped. Wrap it in `timeout`: the node is shared with the owf workers.
set -eu
REPO=$(cd "$(dirname "$0")/.." && pwd)
D=$REPO/notes/data/regnier-omega5
SHA=9a6cdbf9dc99a08f0e8a1eafecde7a8d3cf5904e
W=$1; MODE=$2
mkdir -p "$W/src" "$W/out" "$W/splitout" "$W/log"
if [ ! -f "$W/src/.ok" ]; then
  for m in $(cat "$D/order"); do
    curl -sf -o "$W/src/$m.lean" \
      "https://raw.githubusercontent.com/AndrewRegnier/erdos-470-six-primes/$SHA/proof/$m.lean"
  done
  (cd "$W/src" && sha256sum -c --quiet "$D/manifest.sha256")
  rm -rf "$W/port" "$W/split"; cp -r "$W/src" "$W/port"
  (cd "$W/port" && git apply -p1 "$D/port.patch")
  python3 -I "$REPO/scripts/regnier_split.py" "$W/port" "$W/split" > "$W/log/split.txt"
  touch "$W/src/.ok"
fi
LP="$(cd "$REPO" && /opt/lean-locked/bin/lake env printenv LEAN_PATH):$W/out"

# build ROOT OUTDIR MODULE: compile ROOT/MODULE.lean unless OUTDIR/MODULE.olean exists
build() {
  [ -f "$2/$3.olean" ] && return 0
  s=$(date +%s)
  if (cd "$REPO" && LEAN_PATH="$LP" /opt/lean-locked/bin/lean -j1 --root="$1" \
        -o "$2/$3.olean" "$1/$3.lean" > "$W/log/$3.log" 2>&1); then
    n=$(grep -c "declaration uses .sorry." "$W/log/$3.log" || true)
    echo "$3 ok $(( $(date +%s) - s ))s sorry-warnings=$n (interface only: see $W/log/split.txt)"
  else
    rm -f "$2/$3.olean"; echo "$3 FAILED (see $W/log/$3.log)"; exit 1
  fi
}
REPLAY_DEPS="SearchBounds SearchRules SearchReplay SquarefreeRange IntervalReplay WitnessSearch
  RangeSearch IntervalSearch SweepReplay WideReplay ReplayArithmetic LiteralReplay"
case "$MODE" in
  support) for m in $(sed -n 1,22p "$D/order"); do build "$W/port" "$W/out" "$m"; done ;;
  parts)
    for m in $REPLAY_DEPS; do build "$W/port" "$W/out" "$m"; done
    for k in $(seq "$3" "$4"); do build "$W/split" "$W/splitout" "$(printf 'LiteralPart%03d' "$k")"; done ;;
  final)
    for m in $(sed -n 1,22p "$D/order"); do build "$W/port" "$W/out" "$m"; done
    build "$W/split" "$W/splitout" ExactNineFive; grep -A4 "axioms" "$W/log/ExactNineFive.log" ;;
  *) echo "unknown mode $MODE"; exit 2 ;;
esac
