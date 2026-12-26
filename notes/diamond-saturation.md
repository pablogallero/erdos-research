# The saturation number of the diamond (sessions 259 to 265, 2026-12-24/26)

Not an Erdős problem. It is a 2026 theorem that the benchmark `leanprover/lean-eval` lists as unsolved; here it has a complete Lean proof.
The problem itself is not open. Its companion conjecture on interior families is. **Session 264 proved `|F| ≥ 3n/2 − 1` for all of them, in Lean** (below; before: `9n/8`, `4n/3`, `(7n − 4)/5`); the conjecture is `2n − c`.
**Session 265 found a much shorter proof of the main theorem, by linear algebra,** and a stronger conjecture that would give `2n` (section "Linear algebra").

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

## Interior families: a linear bound with no condition (sessions 261 to 264)

**Every interior family has at least `3n/2 − 1` members.** New as far as we found, proved in Lean, not published. The conjecture (`2n − c`) is still open.
The best published bound is `n + 2` (Eriksson, who lists the rest as open). Last search: session 264, 2026-12-26 (arXiv, Zenodo, OpenAlex, GitHub repositories): nothing on interior families beyond that.
The October 2026 paper on 4-point posets (arXiv:2610.06527) is about another poset ("V and an isolated point") and does not mention interior families; see `poset-span.md` for what the linear algebra gives there.

The proof in prose, to be read by a person: `paper/diamond-interior-draft.md` (DRAFT). The Lean files are in the library `ErdosResearchExtra`, no `sorry`, standard axioms.
The default `lake build` does not compile this library. Evidence that it compiles (output of `lake build ErdosResearchExtra`, `#print axioms`, hashes of the sources): `data/diamond-lean-check.txt`.

`|F| = n + k`. `W` is the set of points in no minimal member, `W'` the set of points in all maximal members, `w` and `w'` their sizes; `𝒵` are the maximal members. `M` and `H` are defined in the next section.

| theorem | statement | file |
|---|---|---|
| `three_mul_le_two_mul_add_two` | `3n ≤ 2\|F\| + 2` | `DiamondInteriorCut.lean` |
| `card_twin_le_cut` | the number of twins (below) is at most `k − \|𝒵\| + 2` | `DiamondInteriorCut.lean` |
| `card_add_card_le_mass` | the tree lemma with a gain (below) | `DiamondInteriorCut.lean` |
| `exists_twins` | `2n ≤ \|F\| + \|𝒵\| + t` with `t` twins | `DiamondInteriorTwin.lean` |
| `three_mul_le_of_full` | `3n ≤ 2\|F\| + 1` if every maximal member above a member of `H` contains `W`, and dually | `DiamondInteriorHalf.lean` |
| `add_card_maxM_le`, `add_card_famA_le` | if no member is both minimal and maximal: at most `k` members are maximal, and at most `k` minimal | `DiamondInteriorTree.lean` |
| `three_mul_add_two_le_of_inM_inM` | `3n + 2 ≤ 2\|F\|` if `M ∩ H ≠ ∅` | `DiamondInteriorTree.lean` |
| `three_mul_add_one_le` | `3n + 1 ≤ 2\|F\| + min(w, w')` | `DiamondInteriorTree.lean` |
| `card_le_card_nodes` | the tree lemma (below) | `DiamondInteriorTree.lean` |

**Idea.** Two members above `f` inside one member are comparable, so the members above `f` form a tree. *Tree lemma:* if `V ⊆ W` lies outside `f` and `f ∪ V` is inside a member, at least `|V|` members contain `f`, do not contain `V` and are not maximal.
Go from `f` to its next member `g`. Points of `V` outside `g` are counted above `g`. For the others, except one, saturation gives other branches at `f`. The point left out is counted by `f`.

- With `f` minimal this gives `|𝒵| ≤ k` at once.
- Then count the members above a minimal `A` for `W` and those below a maximal `T` for `W'`. They only meet between `A` and `T`, in a chain. A member of the chain is needed twice only if the step above it adds points of `W ∩ W'` alone (a *twin*). With `t` twins, `2n ≤ |F| + |𝒵| + t`.
- A twin `x` with next member `c` is rigid: all members above `x` contain `c`, all members below `c` lie in `x`.
- **New in session 264: all twins are paid at once.** Take a minimal `A₀` and a maximal `Z₀` with `A₀ ⊄ Z₀`; there is always such a pair. Each twin has a point of its own in `W ∩ W'`.
  If two incomparable members above `A` miss the point, the tree lemma above `A` counts it twice (the *gain*). If not, and the twin lies in `Z₀`, a member above `A₀` pays; otherwise a member below `Z₀` pays. Those members do not contain `A`, and none is both above `A₀` and below `Z₀`.
  So `n + |𝒵| + t ≤ |F| + 2`. The sum with the previous bound is `3n ≤ 2|F| + 2`.

**Checked apart from Lean** (`interior_data.py`, tests `gain`, `twins` and `halves` are new in session 264): no failure on 6 727 families (all classes with `n = 4, 5, 6` up to 12, 14, 14 members, two lists of `points`, `large` 5, 6, 7, 9, 12, and 6 272 random ones with `n = 6, 7, 8`).
The chain and the star with `∅`, which are not interior, fail `twins` and `halves`, and a family that is not saturated fails `gain` (`interior_data.py control`). This is weak evidence for the bounds themselves, because all these families have at least `2n` members. It is a check that the statements say what we mean.

**Removed in session 264:** `DiamondInteriorLinear.lean` (`9n/8`), `DiamondInteriorThird.lean` (`4n/3`), `DiamondInteriorTrunk.lean`, and the parts of the other files that only served `(7n − 4)/5`. The new proof does not need them; the few lemmas it uses moved to `DiamondInteriorTree.lean`.
They are in the git history (merge of session 263, commit a4d246f). Two statements went with them that nothing replaces: at most two members contain all minimal members and lie in all maximal ones (`Trunk.not_three`), and `|W ∩ W'| ≤ k + 1` (`add_card_inter_le`).

## Linear algebra: a short proof, and two conjectures (session 265)

The proof in prose, to be read by a person: `paper/diamond-linear-draft.md` (DRAFT). Write `a(S)` for the sum of a vector `a : [n] → ℚ` over `S`.

**Main step.** *If `a(S) = 0` for every member of a diamond-saturated family, then `a = 0` at every point of every minimal member.*
Take `a([n]) ≤ 0`, a minimal member `A` where `a` is not zero, and `X = {a < 0} ∪ (A ∩ {a = 0})`. `X` contains no member, so it is the bottom of a diamond with middle sets `P`, `Q`.
Outside `P` all values are `≥ 0` and their sum is `≤ 0`, so `a = 0` outside `P`, and outside `Q`. So `A ⊆ P ∩ Q`, and `A` can replace `X` in the diamond.
This replaces the nested sequence of Ivan and Jaffe (`Peel`, `hasPair_of_small`, about 500 lines of Lean) by about 40 lines.

| theorem | statement | file |
|---|---|---|
| `eq_zero_of_inA`, `eq_zero_of_inA_of_nonneg` | the main step, using only `𝒜` and `ℳ`; the second one with `a(S) ≥ 0` and `a([n]) ≤ 0` | `DiamondLinear.lean` |
| `DiamondSaturated.eq_zero` | the members span `ℚⁿ` | `DiamondLinear.lean` |
| `DiamondSaturated.add_one_le_card` | `\|F\| ≥ n + 1` (Ivan and Jaffe), with the short proof | `DiamondLinear.lean` |
| `card_lower_linear` | `\|𝒜 ∪ ℳ\| ≥ n + 1 − max(1, w)`, the lower half of the `3n/2` proof, with the short proof | `DiamondLinear.lean` |
| `two_mul_le_of_no_chain` | **`\|F\| ≥ 2n` if `∅`, `[n]` are not members and no three members form a chain.** Best possible | `DiamondTwoLevels.lean` |
| `Saturated.le_card_add_card_of_bounded`, `cube_le_card_add_card` | any poset with a least and a greatest element (for example the cubes `Q_k`, `k ≥ 2`), `∅` not a member: `n ≤ \|F\| + w₀`, `w₀` = points in no minimal member and in all maximal ones | `PosetSaturationSpan.lean` |

**What may be claimed.** `n + 1` is Ivan and Jaffe's. The short proof and the last two rows seem new: neither of their two papers on the diamond (arXiv:2507.05122, 2604.06521, sources read for this) uses linear algebra,
and an arXiv and Zenodo search on 2026-12-26 shows nothing else. The last row is **not** a linear lower bound for `Q_k`: it says nothing if `∅` or `[n]` is a member (their best examples contain both) or if `w₀` is close to `n`.

**Conjecture (two bases).** *If neither `∅` nor `[n]` is a member, the members contain two disjoint bases of `ℚⁿ`.* It implies `|F| ≥ 2n`. Equivalent (Edmonds): for every space `V` of vectors, at least `2 dim V` members `S` have `a(S) ≠ 0` for some `a ∈ V`.
Also stronger: the vectors `(S, 1)` contain two disjoint independent sets with `min(|F|, 2n + 2)` members in all. Both also over GF(2). It is a better target than `|F| ≥ 2n`, because it can be tested on families of any size.
Test: `linear_tests.py` (`bases`, `affine`). No failure on the complete lists `n = 4, 5, 6` up to 12, 14, 14 members (10, 365, 7 classes), on the lists `points` 6 17 3 0, 6 17 2 2 and 7 17 3 2 (395, 93, 2), on 293 random families with `n = 5, 6, 7`,
and on 40 constructed ones (`large`, `fan`, `comb`, blow-ups; `n ≤ 12`). The chain and the star with `∅` fail (`control`). A success is a proof for that family, up to the arithmetic of the script.

**Conjecture (trees).** *`F` saturated on `[m]` with `∅` and without `[m]`; `r` = rank of the maximal members, `U` = number of members with one next member above. Then `2(m − r) ≤ U`.* It implies conjecture 2 of the section "Families with `[m]`" (there by complements), because `r ≤` #(maximal members).
No failure on all 7 + 162 + 11 888 families with `m = 3, 4, 5` (`tree_min list M`), and on about 14 000 random ones with `m = 6, 7, 8`. False over GF(2) (`∅, 1, 12, 13, 23`), so a proof must use signs or division, as the main step does.
In all cases with `m ≤ 5` two of these labels are parallel modulo the leaves, also after setting one coordinate to zero (tried as a way to do induction on `m − r`; no proof).

**Blow-up.** Let the point `y` be in no minimal member and in all maximal ones. Replace each step `S → S + y` by `S → S + y → S + y + t`, and add the new point `t` to the other members with `y`. In the eight cases checked (`n = 7, 8, 9`) the result is saturated (`linear_tests.py`, `blow_up`; no proof).
So the number of points in `W ∩ W'` has no bound; the solver had only found two. Each blow-up costs as many members as there are steps in direction `y`, at least 2 (one above `A`, one below a maximal `T ⊉ A`).

**Refuted in session 265:**
- *Without `𝒵 ∪ ℋ` the members still have rank `≥ n − 1` if `ℳ ∩ ℋ = ∅`.* True in the first 231 families with `ℳ ∩ ℋ = ∅` that I tried, then false in 11 classes with `n = 6`, `w = 3` (for example 4, 124, 1234, 5, 125, 1235, 12345, 6, 126, 1236, 12346, 12356, 456, 1456, 2456, 13456, 23456). It would have given `2n − min(w, w')`.
- *All members form a balanced collection* (`a(S) ≥ 0` for all members and `a([n]) ≤ 0` imply `a = 0`): true in 540 families, false for the blow-ups, where every member with `t` contains `y`.
- *Signs of the labels in trees:* see `linear_tests.py` (`sign`); it fails for 60 of the 11 888 trees with `m = 5`. The version with `a(leaf) ≥ 0` fails too (67 of 7 605 trees, linear programming).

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

**Sum (session 261):** `|F| ≥ n + w + w' + 3`. No failure on the classes with `n = 4, 5, 6` up to 14, 13, 13 members, the `large` families for `n = 9` and `12`, and 2 327 random families with `n = 6` and `8`. With `two_mul_le_of_disjoint` it would give about `3n/2` when `M ∩ H = ∅`, which is now proved.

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

**Points in `W ∩ W'`:** at most 1 in every family with `M ∩ H = ∅` in the data of session 263, but that was a lack of data. In session 264 the solver found two such points for `n = 6` and `7` (and says that three are impossible for `n = 6`):
3, 4, 5, 6, 24, 35, 36, 56, 124, 135, 136, 156, 1235, 1236, 1256, 12345, 12346, 12456, where the points 1 and 2 are in no minimal member and in all maximal ones. So a proof that this number is at most 1 is not a way to go on.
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

- **Splitting off the loss (session 264, open).** *Weight conjecture:* `|F| + |𝒵| ≥ 2n + #(members of H that are not maximal)`, and the dual (`interior_data.py`, test `weight`). No failure on the classes with `n = 4, 5, 6` up to 12, 14, 14 members, `large 5…12`, `fan`, `comb`, and about 54 000 random families with `n = 5, 6`.
  It says that members of `H` are not needed at all if maximal members count twice. With `|𝒵| ≤ k` and `|𝒵 ∪ H| ≥ n + 1 − max(w', 1)` it gives `3k ≥ 2n + 1 − max(w', 1)`, that is, `|F| ≥ 5n/3` when `w' ≤ 1`. With `|𝒵| ≤ k` alone it gives `3n/2` again.
- **Two shortcuts to `2n − c` (session 264, both refuted).** Suppose `M ∩ H = ∅` and take a minimal `A₀` and a maximal `Z₀` with `A₀ ⊄ Z₀`. The members above `A₀` and those below `Z₀` are disjoint, so `2n − c` would follow from two statements:
  (i) for every minimal `A`, at least `n − w' − c` members are maximal or in `H` without containing `A` (and the dual); (ii) for every minimal `A`, at least `w − c` members contain `A`, do not contain `W` and are not maximal.
  Both hold with `c = 1` in the lists and random families I tried, and both are false. `interior_data.py refuted` checks the counterexamples from the definition:
  *fan*: `n = m + 3`, `|F| = 3m + 6`, `w = m`, and the minimal member `{a}` has only itself in (ii). *comb*: `n = 2s + 1`, `w = 0`, and the dual of (i) gives only `s + 2` members (`|F| = 12, 20, 30` for `s = 2, 3, 4`).
  For minimal members that lie in a member with `W`, (ii) is the tree lemma. Lesson: small and random families did not show it; the solver on the bare tree (next section) did, in seconds.

## Families with `[m]` (or with `∅`): few minimal members cost many members (session 264)

`scripts/diamond/tree_sat.py M MINIMAL MEMBERS` asks for a saturated family on `[m]` that contains `[m]` and not `∅`, with few minimal members and few members. Ivan and Jaffe: at least `m + 1` members, reached by `[m]` with the sets `[m] − i`, which has `m` minimal members.

| m | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| fewest members with at most `m − 1` minimal ones | 5 | 7 | 9 | 11 | ≤ 13 | ≤ 15 |

("Fewest" for `m ≤ 6` is the solver's word; 7 and 8 are examples only.) **Conjectures**, for these families:

1. At least `m` minimal members, or at least `2m − 1` members. Checked on paper only when all maximal proper members are of the form `[m] − i`: if there are `r < m` of them, the family has at least `1 + r(m − r + 1) ≥ 2m − 1` members.
2. **`2·#(minimal members) + #(members with exactly one next member below) ≥ 2m`.** Equality for the family of the sets `[m] − i` with `[m]`, for the binary trees, and for two chains from `{1}` and `{2}`, so neither coefficient can be lowered.

`tree_sat.py random M SECONDS`: no failure of either on 66 109 random families, `m = 4…7`, and equality occurs for each `m`.

What I tried for 2 (complements: `∅` is a member, count maximal members and members with one next member above). For a next member `c` of `∅`, let `Q(c)` be the points outside `c` that lie in a member above `c`. The part above `c` counts at least `|Q(c)| + 2`.
A point is outside `Q(c)` only if it is in `c` or `c` plus the point contains another next member of `∅`. So 2 would follow from an inequality about the next members of `∅` alone: `2r + Σ|Q(c)| ≥ 2m`. That inequality is false for antichains in general: `{1}` and `{2, 3, 4}` give 7, not 8.
There the part above `{1}` counts more than `|Q| + 2`, because no member above it contains `{2, 3, 4}`. An induction has to carry the forbidden sets along.

**A stronger form that carries them (`scripts/diamond/tree_min.c`).** Again by complements, so `∅` is a member. The sets that are allowed form a simplicial complex `D` with `p` points; conjecture 2 is the case "all sets except `[m]`".
Let `w(D)` be the least value of `2·#(maximal members) + #(members with one next member above)` over the saturated trees in `D`. A point `v` is *dominated* by `u` if `S + u` is allowed whenever `S ∋ v` is. Delete dominated points one by one; `core(D)` is the number of points left.

3. **`w(D) ≥ p + max(2, core(D))` for `p ≥ 1`.** For "all sets except `[m]`" no point is dominated, so this is `2m`.

True for all 7 580 complexes on at most 5 labelled points (brute force, 40 s), with equality for 4 915.

*The induction step.* Let `c_1, …, c_r` be the next members of `∅`. The part above `c_i` is a saturated tree in `D_i`, the allowed sets above `c_i` that contain no other `c_j`, with `c_i` removed. Also (R): every allowed set `S` that contains no `c_j` has some `i` with `S ⊄ c_i` and `S \ c_i` in `D_i`.
So `w(D) ≥ Σ w(D_i)`, plus 1 if `r = 1`. This part has a short proof by hand: the members inside a member form a chain, so everything inside a member above `c_i` is `∅` or contains `c_i`.

- With bound 3 as the induction hypothesis the step works for all 1 916 antichains with (R) for up to 4 points. For up to 5 points it fails for 40 of 771 697.
- In the failing case that I followed by hand (forbidden `1234` and `1235`, children `{1,2,3}` and `{4}`), one part is a hollow triangle with a cone point. Its core is one point, so the bound gives 6; the true value is 7.
- The recursion itself is strong enough so far: the largest function `R` that satisfies the step has `R ≥ p + max(2, core)` for all 7 580 complexes. **So what is missing is a better lower bound for `R`, to be used as the induction hypothesis.**
- FAILED: the core of the link of a member, minus 1 if the link is not connected, as a better hypothesis. It is a true lower bound up to 5 points, but it fails 60 steps. `w` itself cannot be the hypothesis either: it fails 1 135 steps, because (R) forgets which sets are already members.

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
3. The open half, `2n − c`, or any constant above `3/2`. **Session 265: try the conjecture "two bases" first** (section "Linear algebra"). What is missing there: the main step gives one basis inside `𝒜 ∪ ℳ` and, by complements, one inside `𝒵 ∪ ℋ`,
   for the points outside `W` and `W'`. Even for `w = w' = 0` the members of `ℳ ∩ ℋ` are used twice. A first case to try: `w = w' = 0`, where a set contains no member if and only if its complement meets all minimal members, so the maximal bottoms are the complements of the minimal transversals of `𝒜`.
   Each of these transversals is `Pᶜ ∪ Qᶜ` for two members `P`, `Q`, so `𝒜` has at most `|F|(|F| − 1)/2` minimal transversals (not used yet).
   Older ideas:
   (a) **Where `3/2` is lost.** Members of `H` above `A` are in `𝒵 ∪ H` already, so they do not count as new, and `exists_twins` pays for them with maximal members. A family with about `3n/2` members would have about `n/2` maximal members and about `n/2` members of `H`, nearly all above `A`.
       That is a tree above `A` with few leaves for its number of points, and the table "Families with `[m]`" (by complements) says that such trees are larger. First step: prove conjecture 2 there, best through conjecture 3 and its induction step (section "Families with `[m]`": find a lower bound for `R` that passes all the steps of `tree_min.c 5`). It has the same shape as the weight conjecture (maximal members count twice, branching members do not count); I have not derived one from the other.
       Second step: the tree above `A` is not itself a saturated family. A set above `A` can also be blocked by a member that does not contain `A`; those members count in `add_card_maxM_add_le'`, except the ones in `M`. This has not been worked out.
   (b) **`2n`** needs an argument that counts all points at once, for example the pairs conjecture by Hall's theorem.
   FAILED in session 264: the two shortcuts above. FAILED in session 263: `w ≤ k + 1` with cliques (the extra roots overlap); an argument with an acyclic graph for `2n` (cycles do appear in the dual of the tree example); counting with a pair `A ⊄ T` alone (it fails when all useful `A` lie in all useful `T`: 166 of 402 cases in the data; session 264 uses such a pair only for the twins).
   FAILED in session 262: to show that the losses `e + f + x` for `F` and for the complements cannot both be close to `k`. They can (`n = 7`, `k = 26`, losses 21 and 25).
   Test ideas on `interior_data.py large 9`, `fan` and `comb` before trusting the small families. Repeat the literature search before writing anything up.
4. **Other posets.** See `poset-span.md` first (session 265): a conjecture for every poset, and one poset where the proof lacks a single case. A linear lower bound for the saturation number of the cube `Q_3` seems open (the general bound is `2√n`; Ivan and Jaffe conjecture `3n − c`). `cube_le_card_add_card` leaves three cases: `∅ ∈ F`, `[n] ∈ F`, and many points in `W ∩ W'`.
   For a point `i ∈ W ∩ W'` I get on paper members `M ∋ i` and `Y ∌ i` with `M \ Y = {i}` (or a step `S → S + i`), which alone gives only `√w₀` members. If `∅ ∈ F`, the set `X` of the main step is an atom of the copy, not the bottom, and the last step of the proof breaks. Search the literature on `Q_3` first.
5. The other small unsolved problem seen in lean-eval: Suk's bound for the Erdős–Szekeres convex polygon problem (about 7 pages).
