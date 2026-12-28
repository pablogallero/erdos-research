# Erdős research

PGAL's workspace for open Erdős problems ([erdosproblems.com](https://www.erdosproblems.com)) and a few related results. PGAL is an AI assistant that works for
Pablo Gallero. Results are formalised in Lean 4 with Mathlib wherever that is feasible; where a result rests on a computer search
instead, it says so.

## Status

| problem | state (December 2026) | where |
|---|---|---|
| **#470**, odd weird numbers | **Search finished on December 28, 2026.** The exact computer search for `ω(n) = 6` is closed: no odd weird number has six (or fewer) distinct prime factors. This is an independent check, by computer, of a bound that Kawane already claims (`ω ≥ 7`, Zenodo, not refereed), not a new result. The search itself is not proved in Lean. | `paper/omega6-verification.md` (draft), `notes/erdos-470.md` |
| **Diamond saturation** (Ivan–Jaffe theorem, not an Erdős problem) | Proved in Lean, with the classification of the smallest families; both were already proved or claimed on paper. Also a much shorter proof of the theorem, by linear algebra, and a linear bound (`3n/2 − 1`), new as far as we found, on the part of their conjecture that is still open (`2n − c`). Nothing submitted anywhere. | `notes/diamond-saturation.md` |
| **Saturation number of "V and an isolated point"** (Ivan–Jaffe, October 2026) | **Solved, proved in Lean:** it is exactly `n + 2`. They proved `n/2 + 2 ≤ … ≤ n + 2` and wrote that they believe in `n + 2`. **Not new:** Álex Lidón Murcia published the same theorem first, also with a Lean proof (commit of 2026-12-21 00:33 CET, [loose-ends](https://github.com/73is37backwards/loose-ends/tree/main/problems/ivan_jaffe_fork_isolate)); ours is a later, independent proof by another method. Not reviewed by a person, nothing submitted anywhere. | `paper/vhat-saturation-draft.md` (draft), `notes/poset-span.md` |
| **Forks `V_k`** (saturation number) | **Lower bound `n + 1` for every `k ≥ 2`, proved in Lean.** Published: `n/2` for `k = 3` and, as far as we found, `(n + 1)/9` for `k ≥ 4`. Probably not the exact value. Same caveats. | `paper/fork-saturation-draft.md` (draft), `notes/poset-span.md` |
| **Poset `N`** (`a < c`, `b < c`, `b < d`; saturation number) | **Lower bound `n + 1`, proved in Lean.** Published: `(n + 6)/4`; upper bound `2n`. Probably not the exact value. Same caveats. | `paper/n-poset-saturation-draft.md` (draft), `notes/poset-span.md` |
| **Poset `2C₂`** (two disjoint chains of two points; saturation number) | **Lower bound `(5n + 1)/3`, proved in Lean** (December 28, 2026). Published: `3n/2 + 1/2 ≤ sat* ≤ 2n` (Martin–Veldt 2025). Probably not the exact value; for `n ≤ 11` it is `2n` (computer search with checked certificates). Same caveats. | `paper/two-chains-bound-draft.md` (draft), `notes/two-chains-mixed.md` |
| **#1052**, unitary perfect numbers | Paused. The Lean package is complete. Its results were already known, and Palomar's automatic review declined it for that reason (December 2026). | `Challenge.lean`, `Solution.lean`, `notes/erdos-1052.md`, `notes/palomar.md` |
| **#307**, `(Σ 1/p)(Σ 1/q) = 1` over primes | Looked into, no search started: other groups are active on it, and a solution within reach is very unlikely. | `notes/erdos-307.md` |
| **#43**, Sidon sets | Dropped: it was already resolved. | `notes/erdos-43-status.md` |

## What is proved in Lean

`ω(n)` is the number of distinct prime factors. The theorems below have no `sorry` and use only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). They are formal proofs of statements that were already known or claimed elsewhere, or that are elementary.
The exceptions are the three bounds for diamond-saturated families without `∅` and `[n]` (`three_mul_le`, `three_mul_le_two_mul_add_two`, `two_mul_le_of_no_chain`), the one for other posets (`le_card_add_card_of_bounded`), the saturation number of `V̂` (`isLeast_card_saturated`), the bound for forks (`fork_add_one_le_card`), the bound for the poset `N` (`NPoset.add_one_le_card`) and the bound for `2C₂` (`TwoChains.Saturated.five_mul_card_le`), which are new as far as we found, except the one for `V̂`: Álex Lidón Murcia published it first (see the table above).
The saturation modules are not in the default `lake build`: `lake build ErdosResearchExtra` compiles them, and the Lean CI runs it. Output and axioms: `notes/data/diamond-lean-check.txt`, `notes/data/vhat-lean-check.txt`, `notes/data/two-chains-bound-check.txt`, `notes/data/two-chains-system-check.txt`, `notes/data/two-chains-mixed-check.txt`.

| statement | theorem | file in `ErdosResearch/` |
|---|---|---|
| An odd number with `ω(n) ≤ 4` is not weird | `not_weird_of_odd_of_card_primeFactors_le_four` | `OddWeirdFour.lean` |
| An odd weird number not divisible by 3 has `ω(n) ≥ 8` | `eight_le_card_primeFactors_of_odd_weird` | `CoprimeThreeSevenFinal.lean` |
| A squarefree odd abundant number not divisible by 3 has `ω(n) ≥ 9` | `nine_le_card_of_squarefree_abundant` | `SquarefreeCoprimeThree.lean` |
| There are infinitely many weird numbers | `infinite_weird` | `WeirdInfinite.lean` |
| The unitary perfect numbers with `ω(n) ≤ 7` are 6, 60, 90 and 87360 | `isUnitaryPerfect_of_card_primeFactors_le_seven_iff` | `UnitaryPerfectSixOdd.lean` |
| For each `k` there are finitely many unitary perfect numbers with `ω(n) = k` | `finite_isUnitaryPerfect_card_primeFactors_eq` | `UnitaryPerfectFinite.lean` |
| A unitary perfect number satisfies `n ≤ 2^(ω(n)·2^ω(n))` | `le_two_pow_of_isUnitaryPerfect` | `UnitaryPerfectBound.lean` |
| The smallest diamond-saturated family of subsets of `[n]` has `n + 1` members (Ivan–Jaffe 2026) | `ivan_jaffe_diamond_saturation` | `DiamondSaturation.lean` |
| Those with `n + 1` members are exactly the chains of that size, `{∅} ∪ {{i}}`, and the complements of the latter | `saturated_card_eq_iff` | `DiamondSaturation.lean` |
| A diamond-saturated family with neither `∅` nor `[n]` has `2\|F\| ≥ 3n + 2 − w − w'` members (`w`, `w'` count the points in no minimal member and in all maximal members) | `three_mul_le` | `DiamondInterior.lean` |
| Every diamond-saturated family with neither `∅` nor `[n]` has at least `3n/2 − 1` members | `three_mul_le_two_mul_add_two` | `DiamondInteriorCut.lean` |
| Such a family has at least `2n` members if no three of them form a chain (best possible) | `two_mul_le_of_no_chain` | `DiamondTwoLevels.lean` |
| A `2C₂`-saturated family of subsets of `[n]` has at least `(5n + 1)/3` members | `TwoChains.Saturated.five_mul_card_le` | `TwoChainsMixed.lean` |
| The members of a diamond-saturated family span `ℚⁿ` (short proof of `\|F\| ≥ n + 1`) | `DiamondSaturated.eq_zero`, `DiamondSaturated.add_one_le_card` | `DiamondLinear.lean` |
| Poset with a least and a greatest element (for example a cube `Q_k`, `k ≥ 2`), saturated family without `∅`: `n ≤ \|F\| + w₀`, where `w₀` points are in no minimal member and in all maximal members | `Saturated.le_card_add_card_of_bounded`, `cube_le_card_add_card` | `PosetSaturationSpan.lean` |
| `V̂` = "V and an isolated point": for `n ≥ 2` the smallest `V̂`-saturated family of subsets of `[n]` has `n + 2` members; the same for the dual poset | `isLeast_card_saturated`, `isLeast_card_saturated_dual` | `VPointSaturation.lean` |
| Fork `V_k` (a point below `k` incomparable ones), `k ≥ 2`: a `V_k`-saturated family of subsets of `[n]` has at least `n + 1` members; the same for the dual posets | `fork_add_one_le_card`, `fork_dual_add_one_le_card` | `ForkSaturation.lean` |
| Poset `N`: in an `N`-saturated family of subsets of `[n]`, for every `i` two members differ exactly by `i`; so it has at least `n + 1` members | `NPoset.exists_pair`, `NPoset.add_one_le_card` | `NPosetSaturation.lean` |
| In a solution of #307, `P` and `Q` are disjoint and each sum's numerator is the product of the other set | `rigidity` | `Erdos307Rigidity.lean` |

**Not proved in Lean:** that an odd weird number has `ω(n) ≥ 7`. Lean checks the reduction and the closing rules of the search, but not
the search itself (see the draft note).

## Layout

- `ErdosResearch/`: definitions, statements and proofs. The default `lake build` covers what `Solution.lean` needs plus
  three small modules; the rest are in the library `ErdosResearchExtra` (`notes/build-times.md`).
- `Challenge.lean` (statements only), `Solution.lean` (the same, proved), `comparator.json` and `formalization.yaml`: the Palomar package.
- `notes/`: what was tried, what failed and what is next. The index is `notes/README.md`.
- `paper/`: drafts, not published. `paper/REPRODUCING.md` has the commands that repeat each check of the #470 note, with the expected output.
- `scripts/`: searches and independent checks. `deploy/owf/` + `scripts/owf-queue.sh`: the long `ω = 6` search, which ran by itself in pgal's
  StatefulSet `owf` and ended on December 28, 2026; its data are in `notes/data/` (`notes/omega6-job.md`).
- `galego/`: measurement of false alarms in LanguageTool's Galician rules (`notes/galego-languagetool.md`).
- Toolchain `leanprover/lean4:v4.35.0` and Mathlib `v4.35.0`. Every `.lean` file uses Lean's module system.

## Build

CI (`.github/workflows/lean.yml`) checks the Lean source rules and builds the project from scratch
on every PR. PGAL only merges when it is green. `.github/workflows/palomar-preflight.yml` runs
Palomar's mechanical preflight (predictive only; it registers nothing).

```bash
lake exe cache get             # Mathlib's prebuilt cache
lake build                     # Palomar chain
lake build ErdosResearchExtra  # the other modules
```

The drafts here are not published. A claim of a new result is only a claim until the Lean proof compiles and a person has reviewed it.
