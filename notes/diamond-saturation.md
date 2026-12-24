# The saturation number of the diamond (session 259, 2026-12-24)

Not an Erdős problem. It is a 2026 theorem that the benchmark `leanprover/lean-eval` lists as unsolved; here it has a complete Lean proof.
The problem itself is not open.

## The statement

A family `F` of subsets of `[n]` is **diamond-saturated** if it has no induced diamond (four members `a ⊂ b, c ⊂ d` with `b`, `c`
incomparable), but adding any other subset of `[n]` creates one. How small can such a family be?

- **Ivan and Jaffe** (arXiv:2604.06521, April 2026): the minimum is `n + 1`. They conjecture (1) that only the maximal chains, the star
  `{∅} ∪ {{i}}` and the family of complements of the star reach it, and (2) that a family with neither `∅` nor `[n]` ("interior") has at least `2n − c` members.
- **Eriksson** (Zenodo, 2026-11-29, doi:10.5281/zenodo.24658509, not refereed) claims (1), and `n + 2` for interior families with `n ≥ 3`. (2) stays open there.

## What is proved here

`ErdosResearch/DiamondSaturation.lean` (library `ErdosResearchExtra`, about 40 s to compile). No `sorry`, only the three standard axioms.

| theorem | statement |
|---|---|
| `ivan_jaffe_diamond_saturation` | the minimum size is `n + 1`, for every `n` |
| `DiamondSaturated.card_ge_add_two` | an interior family has at least `n + 2` members |
| `saturated_card_eq_iff` | a family is saturated with `n + 1` members if and only if it is a chain of that size, the star, or the complements of the star |

**What may be claimed.** The mathematics is not ours: the first theorem is Ivan and Jaffe's. Eriksson claimed the other two first; we proved them before finding his text,
but he has priority. What seems new is the full Lean proof for all `n`.
His own Lean file is described in his Section 5: it covers helper lemmas and the closing arithmetic, and the general cases are proved on paper.
We found no public Lean proof of any of the three (GitHub search and the lean-eval results of 2026-12-24 04:03 UTC). We have not seen his Lean file, only the PDF.

## How the proof goes

It follows Ivan and Jaffe. The changes (listed in the file header) are mostly shortcuts that made it easier to formalise:

- Their nested sequence of minimal sets becomes a level and a chosen point for each element (`Peel`).
- Their count of edges in an acyclic graph becomes an induction that contracts one direction of the cube at a time (`cube_forest`, `cube_trace`).
- One injection of `[n]` into `F` replaces a case analysis (`card_of_inG_inG`).
- For the classification: if `∅ ∈ F` and `|F| = n + 1`, the members restricted to a set `U` give at most `|U| + 1` different sets.
  Using this with `|U| = 2` and `3` leaves only a chain or the star.

## Checks

| check | result |
|---|---|
| Statement against the official one | the `lean-eval` files `ChallengeDeps`, `Challenge`, `Solution` and `config.json` are used unchanged |
| `lake comparator --paranoid` on that workspace, Lean 4.35 | accepted ("Your solution is okay!"): the six kernels it runs agree (Lean, Lean paranoid, lean4lean, nanoda, con-leche, con-ron) |
| Same module on Lean 4.37.0 and Mathlib v4.37.0 | compiles, only deprecation warnings |
| Brute force (`scripts/diamond/brute.c`), `n ≤ 5` | minimum `n + 1`; for `n = 2, 3, 4, 5` there are 4, 8, 26, 122 families of that size (`n! + 2`), all of the three kinds |

Not checked: the workspace on lean-eval's own Lean (4.38.0-rc2) with its extra dependencies. The comparator ran without its sandbox, which this pod does not have.

## Interior families: data for the open half

`scripts/diamond/interior_sat.py` asks a SAT solver (the CaDiCaL that comes with Lean) for an interior saturated family with at most `K` members.

| n | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| smallest interior family | 6 | 8 | 10 | 12 | ≤ 14 |

- Families that are found are checked again directly from the definition. "None smaller" is the solver's word: no proof of it was checked. For `n = 3, 4` it agrees with the brute force and with Eriksson's census.
  `n = 5` and `6` are not in his text. For `n = 7` the solver gave no answer in 130 s, for 13 or for 14; the 14 comes from the construction below.
- **Upper bound `2n` for every `n ≥ 3`.** Take `[n−1]`, the sets `[n−1] \ {i}`, `{n}`, and the sets `{i, n}`, with `i < n`.
  These are two stars with no inclusions between them, so there is no chain of three and no diamond. A missing set that contains `n` has at least three elements, so it lies above `{n}`, `{i, n}`, `{j, n}`.
  A missing set without `n` lies below two sets `[n−1] \ {i}`, `[n−1] \ {j}` and `[n−1]`. Checked directly for `n = 3…8`.
- So the data fits "at least `2n`", that is, conjecture (2) with `c = 0`. This is evidence from four values, not a proof.

## Why this problem, and what was discarded

Session 259 looked for something finishable that somebody would use. The options and the reasons are in `new-line-evaluation.md` (session 259).
This one won because the proof is short and elementary, a third party had fixed the formal statement, and the benchmark accepts work by agents.

## Submitting it (only Pablo can)

Nothing has been sent. `sh scripts/diamond/lean_eval_workspace.sh LEAN_EVAL_CHECKOUT OUTPUT_DIR` writes the workspace that lean-eval expects.
A submission needs a GitHub login, a repository with that workspace, two read-only GitHub Apps installed on it, and acceptance of their terms.
The model is declared by name. A submission from a public repository is published under Apache-2.0 two months after it is accepted.

Palomar is also possible. Its policy does not require novelty but asks for a result that could support a paper and has an audience. The #1052 package failed on that; the main theorem of a 2026 paper has a better case.
The prior claims above would have to be declared.

## Next steps

1. If Pablo agrees: run the workspace on lean-eval's own Lean, then submit.
2. The open half: is every interior family of size at least `2n`? First steps: settle `n = 7` with the SAT script (split into cases), list all the interior families of size `2n` for `n = 5` and `6`, and look for a
   way to count twice where the present proof counts once. Search the literature again before starting; Eriksson lists it as open too, so others may be working on it.
3. The other small unsolved problem seen in lean-eval: Suk's bound for the Erdős–Szekeres convex polygon problem (about 7 pages).
