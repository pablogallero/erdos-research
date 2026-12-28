# `sat*(n, 2C₂) ≥ (50n + 14)/33`: a better lower bound (session 271, 2026-12-28)

**Continue in `two-chains-system.md` (session 272)** for `2n`: a form of the conjecture that allows induction. Its bound `|𝒢| ≥ n − max(d, 1)` is one better than `n − 1 − d` below. **The bound of this file is no longer the best one: session 273 proved `(5n + 1)/3` with a shorter proof, `two-chains-mixed.md`.**

**Proved, and checked in Lean from the definition of a saturated family.** `sat*(n, 2C₂)` is the least size of a family of subsets of an `n`-element set that has no induced `2C₂` and gets one with every further set.

| | lower bound | |
|---|---|---|
| Keszegh, Lemons, Martin, Pálvölgyi, Patkós | `n + 2` (upper bound `2n`) | arXiv:2003.04282 |
| Martin, Veldt | `3n/2 + 1/2` | Ann. Comb. 2025, arXiv:2408.14648 |
| **here** | **`(50n + 14)/33 = 1.515… n + 0.42…`** | better for `n ≥ 6` |

The constant is not optimised (see "Better constants"). The conjecture is `2n`; it is known for `n ≤ 11` (here, by SAT solver with checked certificates, `two-chains-induction.md`).

- **Lean:** `ErdosResearch/TwoChainsBound.lean`, `TwoChains.Saturated.card_ge : Saturated F → 50 * Fintype.card α + 14 ≤ 33 * F.card`; the main part is `ErdosResearch/TwoChainsEnds.lean`. No `sorry`, standard axioms only. Output: `data/two-chains-bound-check.txt`.
- **Literature** (2026-12-28: arXiv, OpenAlex with the works that cite Martin–Veldt, Zenodo, GitHub): no better bound found. Ivan and Jaffe (arXiv:2610.06527, October 2026) still quote `n + 2 ≤ sat* ≤ 2n`. Not read: the book *Extremal Poset Theory* (Cambridge, June 2026), which cites Martin–Veldt.
- Nothing was sent to anybody.

## Words

As in `two-chains-cut.md`: `𝒢` is the set of members that are not initial segments, in a maximal family with (P) `T ⊊ W ⇒ max T < mex W` on `[n]`; `|F| = n + 1 + |𝒢|`. Two sets are *linked* if one is strictly inside the other and (P) fails for them, so every set with `mex X < max X` is a member or linked to one.
View `G ∈ 𝒢` as the **edge `{mex G, max G − 1}`** of a graph on the vertices `1, …, n − 1`. (The shift by one is the point. With the edges `{mex G, max G}` on `[n]` there can be isolated points, first for `n = 5`.)

A vertex `v` is *touched* by `G` if it is one of the two ends of `G`. A *single* is a component with two vertices and one edge. `K` is the number of singles, `g` the number of vertices outside them: `2K + g = n − 1`.

## Proof

**1. Every vertex is touched** by some `G` with (`max G = v + 1`, `v ∉ G`) or (`mex G = v`, `v + 1 ∈ G`). Look at `X = [v − 1] ∪ {v + 1}`: a member inside `X` that is linked to it has `max = v + 1`, one above it has `mex = v`. ∎
So `|𝒢| ≥ (n − 1)/2`. This is already the bound of Martin and Veldt.

**2. `3|𝒢| ≥ 2(n − 1) − K`.** Let `d` be the number of vertices touched by exactly one member. Then `2|𝒢| ≥ (n − 1) + (n − 1 − d)`, and `|𝒢| ≥ d − K`, because only a single is the only member at both of its ends. Add. ∎

**3. Exchange lemma.** Let `G` be a single, `a = mex G`, `u = max G`. By 1, `a + 1 ∈ G` and `u − 1 ∉ G`. Let `y ∈ G`, `y < u`, and `t = u − 1` or `t = u + 1 ≤ n`. Suppose that

- `a < y` and all points between `a` and `y` are in `G`; or `y < a` and no member has its `max` strictly between `y` and `a`;
- no member with `mex = y` has a larger `max` than `u`.

Then some member `J` has `max J = t` and `mex J < a`.
*Proof.* Let `X = (G ∖ y) ∪ {t}`. Only `G` has an end at `a` or at `u − 1`, and `X ≠ G`, so `X` is not a member (if `mex X = y` and `max X = u + 1`, by the second condition).
A member `H ⊋ X` that is linked to `X`: `H ≠ G` contains `u`, so `max H > u`. If `y ∈ H`, then `G ⊊ H`, so `mex H > u`; but `mex H < max X ≤ u + 1`. If `y ∉ H`, then `mex H` is `a` or `y`; the first gives `H = G`, the second is excluded.
So a member `J ⊊ X` is linked to `X`. If `t ∉ J`, then `J ⊊ G`, so `mex X < max J < a`, hence `mex X = y < a`, excluded by the first condition. So `t ∈ J`, and `max J = t`, because `max J = u` gives `J = G`. As `a ∉ J` and `J ≠ G`, `mex J < a`. ∎

**4. Alternative.** Call a single `G` *near* if both neighbours `u − 2` and `u` of its right end `u − 1` are `max − 1` of members with `mex < a` (the vertex `n` does not exist and counts as fulfilled).
Call it *far* if both neighbours `a − 1` and `a + 1` of its left end are `mex` of members with `max > u` (the vertex 0 does not exist and counts as fulfilled). **Every single is near or far.**
*Proof.* If `G` is not near, 3 with `y = a + 1` and with `y = a − 1` shows that it is far: both points are in `G`, and the first condition is empty. ∎

**5. Two of three.** Let `a, a + 1, a + 2` be the `mex` of three singles. Then the first or the third is near.
*Proof.* Let `G, G'` be the first and the third. If `max G > max G'`: `a + 2 ∈ G` (look at `[a + 2] ∖ a`; no member has `max` equal to `a + 1` or `a + 2`), and only `G'` has `mex = a + 2`, so 3 with `y = a + 2` shows that `G` is near. If `max G' > max G`, 3 with `y = a` for `G'`. ∎

**6. Count.** Let `q` be the number of singles that are not near, `p` the number of those that are not far.

- `K ≤ 2q + g`: for a near `G` take the vertex `u − 2`. If it is in a single, this single is a `J` with `max J = u − 1`, `mex J < a`. If `J` were near, a member with `max = u` and `mex < mex J` would exist, but only `G` has `max = u`. So `K − q ≤ g + q`.
- `2q ≤ p + 2g + 1`: for `G` not near take the vertices `a + 1` and `a − 1` (one is missing if `a = 1`). If such a vertex is in a single, it is the `mex` of that single `H`, and `max H > u`. `H` is not far, for otherwise there is a member with `mex = a` and `max > max H`. By 5 a vertex in a single is taken only once; a vertex outside at most twice.
- **Dual.** The complements in reversed order form a family of the same kind; a member with ends `v, w` gets the ends `n − w, n − v`, singles stay singles, near and far change places. So also `K ≤ 2p + g` and `2p ≤ q + 2g + 1`.

Hence `p + q ≤ 4g + 2` and `K ≤ p + q + g ≤ 5g + 2`. With `2K + g = n − 1` and 2: `33|𝒢| ≥ 17n − 19`, and `|F| = n + 1 + |𝒢| ≥ (50n + 14)/33`. ∎

## Tests (`scripts/diamond/two_chains_ends.py`; output in the same data file)

- Every step was checked from the definitions: all maximal families for `n ≤ 6`, 4500 random ones for `n = 7, 8`, 140 with `K = 1` or `2` for `n = 6, …, 10`, and seven with `K = 3` for `n = 13, 14` (scratch run). Random families almost never have a single, so the last two groups are the real test. Step 5 needs three neighbouring singles; that occurred only in three of the families with `n = 13, 14`.
- **How many singles are there really?** The largest `K` is 0 for `n = 5`, 1 for `n = 6, 7, 8`, 2 for `n = 9, 10, 11`, 3 for `n = 12` (SAT over all maximal families; `n = 11, 12` were scratch runs). So perhaps `K ≤ n/3 − 1`, which would give `|𝒢| ≥ (5n − 3)/9`, that is `sat* ≥ 14n/9`.

## Better constants

- **`55n/36`** (sketch, not checked in detail, not in Lean): a vertex outside the singles has only two neighbours, so the count for right ends and the one for left ends cannot both use it twice. This gives `2K ≤ 5g + 5`.
- With singles alone this method cannot give more than `5n/3`, and not more than `14n/9` if the values of `K` above go on.

## The whole graph: the way to `2n`?

A component with `k` vertices has at least `k − 1` edges, so **`|𝒢| ≥ n − 1 − T`, where `T` is the number of components that are trees.** Singles are the smallest trees, and trees are rare:

| families | no tree | one tree (vertices) | two trees |
|---|---|---|---|
| all, `n ≤ 5` | all | – | – |
| all, `n = 6` | 26 610 | 6 (2) | – |
| least size, `n = 7`, all | 3059 | 80 (2), 6 (3) | – |
| least size, `n = 8`, 6000 | 5761 | 214 (2), 23 (3), 2 (4) | – |
| least size, `n = 9`, 2000 | 1922 | 70 (2), 7 (3), 1 (4) | – |

(Scratch runs.) So for almost every family this graph alone proves the conjecture. `T` is not bounded: gluing two families at a point adds up their trees, except perhaps one or two (by hand), and `K = 3` occurs for `n = 12`.

## Linear algebra: a second way (new at the end of session 271, nothing in Lean)

Let `Λ` be the space of the functions `λ` on `[n]` with `λ([n]) = 0` and `λ(G) = 0` for all `G ∈ 𝒢`, and `d = dim Λ`. Then **`|𝒢| ≥ n − 1 − d`**, since `𝒢` and `[n]` span the orthogonal space. The simplest `λ` is `e_a − e_z` for *twins* `a, z`, two points that no member separates.

By hand:

1. **`2d ≤ n + 1`.** Let `R` be the set of the right ends and `L` the set of the left ends of the supports of all `λ ∈ Λ∖0`; `|R| = |L| = d`. No `z ∈ R` is a `mex G` (else `λ([n]∖G) = λ(z) ≠ 0`), no `a ∈ L` is a `max G`. If `z ∈ R`, `z < n`, then `z` is touched, so `z + 1` is a `max`, so `z + 1 ∉ L`. Hence `L` and `R + 1` are disjoint. (This gives the published bound again, up to a constant.)
2. Let `S` be the support of `λ`, `a = min S`, `z = max S`. **Some member `G₁ ⊇ S ∪ [a − 1]` has `a < mex G₁ < z`, and some member `G₀` disjoint from `S` has `a < max G₀ < z`.**
   *Proof.* Let `A = {λ > 0}`, `B = {λ < 0}`. A member that meets `S` but does not contain it has points of both signs inside and points of both signs outside. So it is not comparable with `A ∪ Y` or `B ∪ Y` (`Y` disjoint from `S`), and these sets are not members; if they are not initial segments, they are linked to a member that contains `S` or is disjoint from `S`. Let `a ∈ A`, `b = min B`. If `A` has a point above `b`, take `X = [b − 1] ∪ (A ∩ (b, n])`, otherwise `X = [a − 1] ∪ B`. A member inside `X` and disjoint from `S` lies in `[b − 1]` or `[a − 1]`, that is below `mex X`, and is not linked to `X`. So some `G₁ ⊋ X` contains `S` and has `mex G₁ < max X ≤ z`. The second statement is the dual. ∎

**But `d` alone will not do.** A bound `d ≤ c·n` with `c < 16/33` would improve the result above, but already one class of twins (every member contains it or is disjoint from it) gets large (`two_chains_ends.py twins`, SAT over all maximal families):

| `n` | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|
| largest class of twins | 3 | 3 | 3 | 4 | 5 | 5 | 6 |
| least `\|𝒢\|` with such a class | 7 | 8 | 8 | 10 | **14** | ? | ? |
| `n − 1` | 6 | 7 | 8 | 9 | 10 | 11 | 12 |

A class of `c` twins gives `d ≥ c − 1`, so `d ≥ 4` for `n = 11`, and the row looks like `(n − 1)/2`: then `d ≈ n/2`, and `|𝒢| ≥ n − 1 − d` is no better than the published bound. These families have more members than needed, not fewer (14 instead of 10 for `n = 11`).
**So the goal is a second inequality: many members if `d` is large**, for example `|𝒢| ≥ n − 1 + (something that grows with d)` for `d` above `n/3`; each of the two would then cover the other's bad case.

In samples of small families (scratch runs; least size and one or two more, `n = 6, …, 9`, about 30 000) `d` was 0 or 1 almost always and at most 2; 2 did not fail. `d` can be larger than twins explain: `13, 23, 4, 1235` for `n = 5` has `λ = (1, 1, −1, 0, −1)` and no twins.

**A start for the second inequality (not carried out).** For members `D ≠ W` the number `|D∖W|` is 0 only if `D ⊂ W`, and then `max D < mex W` by (P). So the matrix `|D∖W|` is positive wherever `max D > mex W`; the members at a class of twins (`D` disjoint from it, `W ⊇` it) must all meet in this sense, `D ⊄ W`, which costs members.
In the extreme case where every `mex` is `≤ n/2` and every `max` is above, write `[n]∖W_p = {p} ∪ A_p` and `D_q = {q} ∪ B_q`, one of each for every point (except one or two at the border); then `A + Bᵀ ≥ 1` in every entry, and `d = n/2` would need `AB = 1` for this choice, so `A, B` are permutation matrices, which cover all entries only if `n/2 ≤ 2` or so.

## Own members for the vertices (Hall)

Let an ascent of `G` be a `v ∉ G` with `v + 1 ∈ G`. The edges {first ascent, last ascent}, {`mex`, last ascent}, {first ascent, `max − 1`} leave no vertex isolated either, and have trees sometimes. More freedom:

- **Refuted:** "the vertices `1, …, n − 1` have different members `G_v` with `v ∈ [mex G_v, first ascent] ∪ [last ascent, max G_v − 1]`". True for all maximal families for `n ≤ 8`, and no failure in thousands of samples up to `n = 14`, but **false for `n = 9`**: in `{2,5}, 12346, 1247, {2,8}, 1234569, 123679, 234679, 13456789` only two members serve the vertices 2, 3, 6. A solver found it in 2 s (one run for each set of vertices, Hall's condition; `two_chains_ends.py hall`).
- **Open (conjecture):** the same with **`v ∈ [mex G_v, max G_v − 1]`**. It implies `sat*(n, 2C₂) = 2n`. True for all maximal families for `n ≤ 8`; for `n = 9`, 131 of the 135 sets of vertices are done, without a failure (scratch run; the four largest sets were not finished). Before any work on a proof, finish `n = 9` and try `n = 10`.

## Next steps

1. **An exchange lemma for a leaf** of any tree component, not only for singles: `G` with `a` touched only by `G`, or `u − 1` touched only by `G`. A version that uses only the uniqueness at that end had no failure (all families `n ≤ 6`, least size `n = 7, 8, 9`: 3145, 4000, 1200). A bound `T ≤ c·n` gives `sat* ≥ (2 − c)n`.
   Try this first.
2. Then compare trees with components that have more edges than vertices: the conjecture is `T ≤ 1 + Σ (edges − vertices)` over the other components.
3. `K ≤ n/3 − 1`: the families with the most singles for `n = 9, 12` have nested singles, `{2,7} ⊃ {3,5}` or `{4,6}` and `{2,10} ⊃ {4,9}` or `{3,8} ⊃ {5,7}`.
4. "Linear algebra": the second inequality, first for families with one class of twins (delete all but one of the twins and compare).
5. The open conjecture in "Own members for the vertices": first `n = 9, 10` by solver, then a proof by Hall's condition for intervals.

**Refuted on the way (do not test again):** "`𝒢` and `[n]` have rank `n`" (false for `n = 3`: `2, 13`); "`d` is the number of twin relations" (false for `n = 5`); "`d ≤ (n + 1)/4`" (false for `n = 10`) and "`d ≤ n/3`" (false for `n = 11`: a class of five twins); with the edges `{mex G, max G}` "at most one tree component" (false for `n = 7`: points 3 and 5 isolated); "no three neighbouring vertices in singles" (false for `n = 13`); "no two neighbouring left ends such that one of them has a right end next to another right end" (for the edges `{mex, max}`, false for `n = 12`);
a window of `m` neighbouring vertices that all belong to singles is not contradictory by itself, neither with left ends only nor with left and right ends in turn (`m ≤ 10`).
The linear programming bound (weights on test sets, each member linked to total weight ≤ 1) is 2.8, 3.375, 3.905, 4.431, 4.946, 5.460 for `n = 5, …, 10`, which looks like `n/2 + O(1)`, also with the inequalities of the chains added (`n ≤ 8`). So a proof must use that members are not linked to each other.
