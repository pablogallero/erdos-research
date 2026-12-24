#!/bin/sh
# Builds the lean-eval workspace for `ivan_jaffe_diamond_saturation` with our proof. It only writes files: it sends nothing.
# Usage: sh scripts/diamond/lean_eval_workspace.sh LEAN_EVAL_CHECKOUT OUTPUT_DIR   (OUTPUT_DIR must not exist)
# Then, inside OUTPUT_DIR: `lake exe cache get`, `lake build Challenge Solution`, and `lake test` (needs `comparator`).
# The workspace is not committed here because its files have no `module` header, which scripts/check-lean-sources.py requires.
set -eu
[ $# -eq 2 ] || { echo "usage: $0 LEAN_EVAL_CHECKOUT OUTPUT_DIR" >&2; exit 2; }
here=$(cd "$(dirname "$0")/../.." && pwd)
src=$1/generated/ivan_jaffe_diamond_saturation
[ -f "$src/ChallengeDeps.lean" ] || { echo "no such workspace: $src" >&2; exit 1; }
[ ! -e "$2" ] || { echo "already exists: $2" >&2; exit 1; }
cp -R "$src" "$2"
rm -f "$2/Submission/Helpers.lean"
cp "$here/ErdosResearch/DiamondSaturation.lean" "$2/Submission/DiamondSaturation.lean"
cat > "$2/Submission.lean" <<'LEAN'
import ChallengeDeps
import Submission.DiamondSaturation

open LeanEval.Combinatorics.DiamondSaturation

namespace Submission

theorem ivan_jaffe_diamond_saturation (n : ℕ) : satDiam n = n + 1 :=
  _root_.DiamondSaturation.ivan_jaffe_diamond_saturation n

end Submission
LEAN
echo "workspace in $2"
