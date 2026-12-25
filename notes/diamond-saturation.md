# The saturation number of the diamond (sessions 259 to 263, 2026-12-24/25)

Not an Erdős problem. It is a 2026 theorem that the benchmark `leanprover/lean-eval` lists as unsolved; here it has a complete Lean proof.
The problem itself is not open. Its companion conjecture on interior families is. **Session 263 proved `|F| ≥ (7n − 4)/5` for all of them, in Lean** (below; session 262 had `4n/3`, session 261 `9n/8`); the conjecture is `2n − c`.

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

## Interior families: a linear bound with no condition (sessions 261 to 263)

**Every interior family has at least `(7n − 4)/5` members.** New as far as we found, proved in Lean, not published. The conjecture (`2n − c`) is still open.
The best published bound is `n + 2` (Eriksson, who lists the rest as open). Last search: session 261, 2026-12-25 (arXiv, Zenodo, OpenAlex, GitHub); not repeated in sessions 262 and 263, a few hours later.
The October 2026 paper on 4-point posets (arXiv:2610.06527) is about another poset; its abstract does not mention interior families.

The proof in prose, to be read by a person: `paper/diamond-interior-draft.md` (DRAFT). The Lean files are in the library `ErdosResearchExtra` (the five new ones take 70 s together), no `sorry`, standard axioms.
The default `lake build` does not compile this library. Evidence that it compiles (output of `lake build ErdosResearchExtra`, `#print axioms`, hashes of the sources): `data/diamond-lean-check.txt`.

`|F| = n + k`. `W` is the set of points in no minimal member, `W'` the set of points in all maximal members, `w` and `w'` their sizes. `M` and `H` are defined in the next section.

| theorem | statement | file |
|---|---|---|
| `seven_mul_le` | `7n ≤ 5\|F\| + 4` | `DiamondInteriorTwin.lean` |
| `three_mul_le_add_inter` | `3n ≤ 2\|F\| + 1 + \|W ∩ W'\|` | `DiamondInteriorTwin.lean` |
| `add_card_inter_le` | `\|W ∩ W'\| ≤ k + 1` | `DiamondInteriorTwin.lean` |
| `Trunk.not_three` | at most two members contain all minimal members and lie in all maximal ones | `DiamondInteriorTrunk.lean` |
| `three_mul_le_of_full` | `3n ≤ 2\|F\| + 1` if every maximal member above a member of `H` contains `W`, and dually | `DiamondInteriorHalf.lean` |
| `add_card_maxM_le`, `add_card_famA_le` | if no member is both minimal and maximal: at most `k` members are maximal, and at most `k` minimal | `DiamondInteriorTree.lean` |
| `three_mul_add_two_le_of_inM_inM` | `3n + 2 ≤ 2\|F\|` if `M ∩ H ≠ ∅` | `DiamondInteriorTree.lean` |
| `three_mul_add_one_le` | `3n + 1 ≤ 2\|F\| + min(w, w')` | `DiamondInteriorTree.lean` |
| `card_le_card_nodes` | the tree lemma (below) | `DiamondInteriorTree.lean` |

**Idea.** Two members above `f` inside one member are comparable, so the members above `f` form a tree. *Tree lemma:* if `V ⊆ W` lies outside `f` and `f ∪ V` is inside a member, at least `|V|` members contain `f`, do not contain `V` and are not maximal.
Go from `f` to its next member `g`. Points of `V` outside `g` are counted above `g`. For the others, except one, saturation gives other branches at `f`. The point left out is counted by `f`.

- With `f` minimal this gives `|𝒵| ≤ k` at once. That was the "maximal members" conjecture of session 262.
- Then count the members above a minimal `A` for `W` and those below a maximal `T` for `W'`. They only meet between `A` and `T`, in a chain. A member of the chain is needed twice only if the step above it adds points of `W ∩ W'` alone (a *twin*). With `t` twins, `2n ≤ |F| + |𝒵| + t`.
- A twin `x` with next member `c` is rigid: all members above `x` contain `c`, all members below `c` lie in `x`. This gives new members, and `t ≤ 2(k − |𝒵|) + 3`. With `t ≤ |W ∩ W'| ≤ k + 1`: `n ≤ (5k + 4)/2`.

**Checked apart from Lean** (`interior_data.py`, new tests `fifths`, `tree`, `both`, and `maximal`, now a theorem): no failure on 3 250 families (all classes with `n = 4, 5` up to 12 and 14 members, `large` 5, 6, 7, 9, 12, random ones with `n = 6, 7, 8`).
The star with `∅`, which is not interior, fails `tree` and `both`; the chain fails `both` (`interior_data.py control`). This is weak evidence for the bounds themselves, because all these families have at least `2n` members. It is a check that the statements say what we mean.

**Superseded, still in Lean:** `four_mul_le` (`4n ≤ 3|F|`), `card_maxM_le` (`2k` instead of `k`), `card_unc_add_le_or`, `le_of_inM_inM` in `DiamondInteriorThird.lean` (session 262, 38 s); `nine_mul_le`, `card_unc_le` in `DiamondInteriorLinear.lean` (session 261, 25 s).
The new proof uses only small lemmas of these two files (`comparable`, `card_extra`, `exists_maxM`, `mem_maxM_iff`, `Trunk.not_two_edges`). The clique argument is no longer needed; it could be deleted after moving those lemmas, which would save about 45 s of CI.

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

**Sum (session 261):** `|F| ≥ n + w + w' + 3`. No failure on the classes with `n = 4, 5, 6` up to 14, 13, 13 members, the `large` families for `n = 9` and `12`, and 2 327 random families with `n = 6` and `8`. With `three_mul_le` it would give `|F| ≥ 4n/3`, which is now proved, and more.

Session 262 looked for families where `w` and `w'` are both large (`interior_data.py points N K W W2`: `W` points in no minimal member, `W2` other points in all maximal ones). The lists are complete up to permutations (solver's word).
The new mode was checked on five counts (`n = 5`, 13 members, W, W2 = 1, 1 and 2, 0; `n = 6`, 14 members, 1, 1 and 2, 0 and 2, 2): the full class lists give the same numbers.

| n | members at most | W, W2 | classes | smallest `k − w − w'` with `M ∩ H = ∅` | with `M ∩ H ≠ ∅` |
|---|---|---|---|---|---|
| 5 | 13 | 1, 1 | 9 | 5 | 4 |
| 5 | 13 | 2, 0 | 16 | 5 | 4 |
| 6 | 16 | 2, 2 | 39 | 5 | 4 |
| 6 | 18 | 3, 2 | 142 | 5 | none |
| 7 | 17 | 3, 2 | 2 | 5 | 4 |
| 5 | 14 | 3, 0 | none | | |
| 6 | 18 | 4, 0 | none | | |

So the sum conjecture may hold with `4` instead of `3` for `n ≥ 4`, and perhaps `w ≤ n − 3` always. No failure of either on 3 448 families (five lists of this kind with `n = 5, 6`, the classes with `n = 4, 5, 6` up to 14 members, `large 5…12`, random ones with `n = 6, 7, 8`; some are counted twice).
The smallest `k − w − w'` was 5 in the 334 of them with `M ∩ H = ∅` and `w + w' > 0`, and 4 in the others.

**Maximal members:** conjectured in session 262 (at most `k` members are maximal), proved in session 263 (`add_card_maxM_le`). Equality occurs, for example in the two stars.

**Points in `W ∩ W'` (session 263):** at most 1 in every family with `M ∩ H = ∅` that we have, and none in the others (1 630 families, `n = 5…12`). Proved: at most `k + 1`.
In the same data `w ≤ |N| + a'` when `M ∩ H = ∅`, where `N` are the members outside `A ∪ M ∪ Z ∪ H` and `a' = |Z ∪ H| − (n + 1 − w')`. This would give `|F| ≥ 2n + 2 − min(w, w')` there.

A chain and a star with `∅` fail the pairs conjecture, and that star fails the test on maximal members (`interior_data.py control`), so the tests can say no.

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
3. The open half:
   (a) **`3n/2`.** Enough: `t ≤ k − |𝒵| + c` in `card_twin_le`. Now it is `2(k − |𝒵|) + 3`, because two kinds of twins are counted apart: those that do not lie in all maximal members, and those that miss a point of some minimal member `A'`.
       The extra members for the first kind lie below a member `g'` and meet the points `J₂` of those twins. Those for the second kind lie above `A'` and miss a point of `J₁`. They can be the same only on the chain from `A'` up to one member next below `g'`
       (different members next below `g'` have no common member below them). A common one is needed twice only if the step below it adds only points of `J₂` and the step above it only points of `J₁`. That is the same situation as for the twins, now on a chain that does not contain `A`.
       Ideas: choose `A'` or `z` so that this does not happen, or use the weights of `DiamondInteriorChain.lean` (`mass`) once for both kinds.
       A proof that `|W ∩ W'|` is bounded would also do, by `three_mul_le_add_inter`.
   (b) **`2n`** needs an argument that counts all points at once, for example the pairs conjecture by Hall's theorem, or `w ≤ |N| + a'` (above).
   FAILED in session 263: `w ≤ k + 1` with the old cliques (the extra roots overlap); an argument with an acyclic graph for `2n` (cycles do appear in the dual of the tree example); counting with a pair `A ⊄ T` alone (it fails when all useful `A` lie in all useful `T`, and this is common: 166 of 402 cases in the data).
   FAILED in session 262: to show that the losses `e + f + x` for `F` and for the complements cannot both be close to `k`. They can (`n = 7`, `k = 26`, losses 21 and 25).
   Test ideas on `interior_data.py large 9` before trusting the small families. Repeat the literature search before writing anything up.
4. The other small unsolved problem seen in lean-eval: Suk's bound for the Erdős–Szekeres convex polygon problem (about 7 pages).
