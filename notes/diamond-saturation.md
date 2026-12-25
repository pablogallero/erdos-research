# The saturation number of the diamond (sessions 259 to 261, 2026-12-24/25)

Not an Erdős problem. It is a 2026 theorem that the benchmark `leanprover/lean-eval` lists as unsolved; here it has a complete Lean proof.
The problem itself is not open. Its companion conjecture on interior families is. **Session 261 proved `|F| ≥ 9n/8` for all of them, in Lean** (below); the conjecture is `2n − c`.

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

## Interior families: a linear bound with no condition (session 261)

**Every interior family has at least `9n/8` members.** New as far as we found, proved in Lean, not published. The conjecture (`2n − c`) is still open.
The best published bound is `n + 2` (Eriksson, who lists the rest as open). Searched again on 2026-12-25: arXiv, Zenodo, OpenAlex, GitHub.
The October 2026 paper on 4-point posets (arXiv:2610.06527) is about another poset; its abstract does not mention interior families.

`ErdosResearch/DiamondInteriorLinear.lean` (library `ErdosResearchExtra`, 22 s, no `sorry`, standard axioms). The proof in prose, to be read by a person: `paper/diamond-interior-draft.md` (DRAFT).
The default `lake build` does not compile this library. Evidence that it compiles (CI run, output of `lake build ErdosResearchExtra`, `#print axioms`, hashes of the sources): `data/diamond-lean-check.txt`.

| theorem | statement |
|---|---|
| `nine_mul_le` | `9n ≤ 8\|F\|` |
| `card_unc_le` | if `\|F\| ≤ n + k`, at most `3k + 1` points lie in no minimal member |

**Idea.** The bound of session 260 (next section) is weak only when `w` or `w'` is large. For a point `i` in no minimal member there is an edge `Y, Y + i` in `F`.
Either many points have two edges, or many have only one. Points with only one edge force a member `p` that no larger member extends by any of them. Then each such point `i` needs its own member inside `p + i`.

**Checked apart from Lean:** 3 812 families (all classes for `n = 4, 5, 6` up to 14, 13, 13 members, `large 5…11`, random ones, and complements) satisfy the count and both theorems. In them `w ≤ k − 3`, so `3k + 1` is far from the truth.

**How it was found.** First a SAT search for a counterexample: a fixed core plus a block `V` crossed by one long chain would give `n + c` members. None for cores of up to 6 points and a block of two points (the solver's word; the script was a throwaway and is not kept).
The reason turned out to be general, and gave first `n + log₂ n − 2` and then the linear bound. The logarithmic version was not kept.

## The bound that depends on `w` and `w'` (session 260)

`ErdosResearch/DiamondInterior.lean` (library `ErdosResearchExtra`, 14 s, no `sorry`, standard axioms). `F` is an interior family, `w` is the number of points in no minimal member, `w'` the number of points in all maximal members.

| theorem | statement |
|---|---|
| `three_mul_le` | `2\|F\| ≥ 3n + 2 − w − w'` |
| `two_mul_le_of_disjoint` | `\|F\| ≥ 2n − w − w'` if `M` and `H` (defined below) have no common member |
| `two_mul_add_one_le_of_isolated` | `\|F\| ≥ 2n + 1` if some member is both minimal and maximal |
| `add_card_not_above_le` | for every minimal member `S`: `\|F\| ≥ n + #{maximal members that do not contain S}`, if no member is both minimal and maximal. No condition on `w`, `w'` |

### The proof

`A` is the family of minimal members, `Z` the maximal ones. A *bottom* is a set that is the lowest set of a diamond whose other three sets are in `F`.

1. A set that contains no member is a bottom: added to `F`, it cannot be a middle set or a top. So it lies in a maximal bottom. The maximal bottoms are the maximal sets that contain no member.
2. `M` is the family of middle sets of diamonds over maximal bottoms. If `S` is minimal, `x ∈ S`, and `X ⊇ S \ {x}` contains no member, then two members of `M` contain `X`, and one of them misses `x`.
3. With this, the counting of Ivan and Jaffe works without their assumption on sizes. They leave out the maximal bottoms inside a minimal member, and lose the size of the largest minimal member; here nothing is lost.
4. `A` and `M` may meet. If `S` is in both, then `S = B ∪ {t}` for a maximal bottom `B`, and a direct injection of `[n]` works. In all cases `|A ∪ M| ≥ n − w`.
5. The same for complements: `|Z ∪ H| ≥ n − w'`, where `H` is the dual of `M`. If no member is both minimal and maximal, the two unions can only meet in `M ∩ H`. If that is empty, the second line follows.
6. If `P ∈ M ∩ H`, there are a maximal bottom `B ⊂ P` and a minimal top `Y ⊃ P`. They give `|A| ≥ n − |B|` and `|Z| ≥ |Y| ≥ |B| + 2`. Now add `|F| ≥ |A ∪ M| + |Z|` and `|F| ≥ |Z ∪ H| + |A|`: the first line.
7. A member `I` both minimal and maximal: each `x ∈ I` gives three members that contain `I \ {x}` and miss `x`, with at least `|I|` points; each `j ∉ I` gives one with fewer than `|I|` points. So `|F| ≥ n + 2|I| + 1`, and the complements give `n + 2(n − |I|) + 1`.

### Data

`scripts/diamond/interior_data.py` (needs `pip install python-sat`) lists the interior families up to permutations and complement, and tests each one.

| n | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| smallest interior family | 6 | 8 | 10 | 12 | 14 |
| classes of that size | 1 | 2 | 1 | 1 | ? |
| next size that occurs | none ≤ 7 | 9 | 12 | 14 | ? |

- Families are checked from the definition. "None smaller" is the solver's word, with no proof checked. `n = 7`: no family with 13 members or fewer (CaDiCaL through python-sat, 1 461 s, with the first version of the script, same encoding).
  The run of s259 on 14 members had not finished, so for `n = 7` the number of classes is unknown. For `n = 3, 4` the minimum agrees with the brute force and with Eriksson's census.
- **Upper bound `2n` for every `n ≥ 3`, the "two stars":** `[n−1]`, the sets `[n−1] \ {i}`, `{n}`, and the sets `{i, n}`, with `i < n`. These are two stars with no inclusions between them, so there is no chain of three and no diamond.
  A missing set that contains `n` has at least three elements, so it lies above `{n}`, `{i, n}`, `{j, n}`. A missing set without `n` lies below two sets `[n−1] \ {i}`, `[n−1] \ {j}` and `[n−1]`. For `n = 5` and `6` it is the only family of size `2n`.

### A sharper conjecture suggested by the data

**Pairs:** in an interior family there are `2n` different members `S_x`, `P_x` (one pair for each point `x`) such that `S_x \ T = {x}` for some member `T` and `T' \ P_x = {x}` for some member `T'`. This is stronger than `|F| ≥ 2n`.

Tested without a failure on:
- the 560 classes with `n = 3, 4, 5, 6` (sizes up to 7, 14, 15, 15);
- 13 218 random families with `n = 5…8`. For `n ≥ 7` these are far from the minimum (at least 26 members for `n = 7`), so there they say little;
- five families for each `n = 5…9` with `2n` or `2n + 2` members (`interior_data.py large N`).

**Sum (session 261):** `|F| ≥ n + w + w' + 3`. No failure on the classes with `n = 4, 5, 6` up to 14, 13, 13 members, the `large` families for `n = 9` and `12`, and 2 327 random families with `n = 6` and `8`. With `three_mul_le` it would give `|F| ≥ 4n/3`.

A chain and a star with `∅` fail the pairs conjecture (`interior_data.py control`), so the test can say no.

**The families of `large N` with `2N + 2` members** have a block `Q` of `n − 3` points with a binary tree on it, and three more points. Every internal node of the tree has exactly two children, hence `2|Q| − 1` sets: two members for each new point.
They have `w' = n − 3`, so for them `three_mul_le` gives no more than `n + 3`. They are the test case for the points counted by `w` and `w'`.

### What was tried and failed

- **Splitting at a point (refuted).** In all the small and random families some point is in at least `n` members and outside at least `n`. That would have been a very short proof of `2n`, but it is false.
  Counterexample with `n = 7` and 16 members (from `interior_data.py large 7`): 1, 2, 12, 3, 4, 34, 1234, 5, 6, 56, 123456, 7, 57, 123457, 67, 123467. No point does better than 6. With larger balanced trees it gets worse.
- **One long chain is not enough to beat `2n`.** If `S` is minimal, `T` maximal and `S ⊄ T`, the members above `S` and those below `T` are disjoint. A point counted in both `w` and `w'` needs an edge of the cube in each part. This gives `|F| ≥ w + w' + 2` (argued on paper, not in Lean), which does not combine with the first line.
- **Points counted only in `w`:** I could find extra members, but only about `√w` of them (a sketch, not checked).
- **`M ∩ H` not empty:** the data suggests that `A` with the members of `M` outside `H` still has at least `n − w − 2` members (smallest value seen `n − w − 2`, for `n ≤ 7`). That would give `2n − w − w' − 2` in all cases. No proof.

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
2. A person should read `paper/diamond-interior-draft.md`. Ivan and Jaffe are the natural readers; writing to them is Pablo's decision.
3. The open half, from easier to harder:
   (a) A better constant. Two sketches from session 261, **not checked**, each good for about `7n/6`:
       - The roots of Step 1 and of Step 4 of the draft coincide in at most a few cases, because coinciding roots belong to different components and each component would hold almost all of the clique.
         That gives `w ≤ 2k + c` instead of `3k + 1`, where `|F| = n + k`.
       - `|F| ≥ n + #{maximal members that are not upper ends}`. If `M ∩ H` is not empty then `|A| + |Z| ≥ n + 2`, so few maximal members can be upper ends or `F` is large.
       If the third group (Section 6 of the draft) were also disjoint from the others, `w ≤ k + c` and `|F| ≥ 5n/4 − c`.
   (b) The sum conjecture above (`4n/3`).
   (c) `M ∩ H` not empty: prove `|A ∪ (M \ H)| ≥ n − w − c`. With (b) it would give `3n/2`.
   (d) `2n` needs an argument that counts all points at once, for example the pairs conjecture by Hall's theorem.
   Test ideas on `interior_data.py large 9` before trusting the small families. Repeat the literature search before writing anything up.
4. The other small unsolved problem seen in lean-eval: Suk's bound for the Erdős–Szekeres convex polygon problem (about 7 pages).
