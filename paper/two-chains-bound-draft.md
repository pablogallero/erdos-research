# Saturated families for two disjoint chains: `sat*(n, 2C₂) ≥ (50n + 14)/33`

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-28.
> Theorem 1 is checked by Lean in full (`ErdosResearch/TwoChainsReduction.lean`, `TwoChainsEnds.lean`, `TwoChainsBound.lean`; no `sorry`, standard axioms; output in `notes/data/two-chains-bound-check.txt`).
> The names in `code` are the Lean theorems. This text follows the Lean proof, but only the Lean files are machine-checked.

## 1. Result

`2C₂` is the poset of two disjoint chains `p < p'`, `q < q'` with no other relation. A family `F` of subsets of an `n`-element set is *saturated* if it has no induced copy of `2C₂`, but adding any other subset creates one. `sat*(n, 2C₂)` is the smallest size of such a family.
Keszegh, Lemons, Martin, Pálvölgyi and Patkós [1] proved `n + 2 ≤ sat*(n, 2C₂) ≤ 2n`. Martin and Veldt [2] improved the lower bound to `3n/2 + 1/2`.

**Theorem 1** (`Saturated.card_ge`). *`sat*(n, 2C₂) ≥ (50n + 14)/33` for every `n`.*

The factor is `50/33 = 1.515…`; the bound is better than the one of [2] for `n ≥ 6`. The truth is probably `2n`, and the proof is not optimised.

## 2. Reduction to one order (`Saturated.exists_maxChain`, `Saturated.exists_order`)

Let `F` be saturated. For a member `W` let `A(W)` be the union of the members strictly inside `W`. As there is no `2C₂`, the sets of members below two members are nested, so the `A(W)` form a chain, and `T ⊆ A(W) ⊆ W` whenever `T ⊊ W` in `F`.
Conversely, a family with a chain through all its inclusions, in this sense, has no `2C₂`. So a set that is comparable to all `A(W)` is a member. Take a maximal chain `M` that contains all `A(W)`: `M ⊆ F`, and `M` orders the points so that `M = {∅, [1], …, [n]}`. (That a saturated family contains a maximal chain is a theorem of [1].)

For a set `W` let `mex W` be the least positive integer not in `W`. In this order `F` is a **maximal** family with

> (P) if `T ⊊ W` are members, then `max T < mex W`.

Call two sets *linked* if one is strictly inside the other and they violate (P). So a set outside `F` is linked to a member, and members are not linked. Initial segments are linked to nothing. Let `𝒢` be the set of the other members; for these `mex G < max G`. Then `|F| = n + 1 + |𝒢|`, and Theorem 1 says `33|𝒢| ≥ 17n − 19`.

## 3. A graph

View `G ∈ 𝒢` as the **edge `{mex G, max G − 1}`** of a graph on the vertices `1, …, n − 1`.

A vertex `v` is *touched* by `G` if it is one of the two ends of `G`. A *single* is a component with two vertices and one edge. `K` is the number of singles, `g` the number of vertices outside them: `2K + g = n − 1`.

## 4. Proof

**1. Every vertex is touched** (`Fam.exists_touch`) by some `G` with (`max G = v + 1`, `v ∉ G`) or (`mex G = v`, `v + 1 ∈ G`). Look at `X = [v − 1] ∪ {v + 1}`: a member inside `X` that is linked to it has `max = v + 1`, one above it has `mex = v`. ∎
So `|𝒢| ≥ (n − 1)/2`. This is already the bound of Martin and Veldt.

**2. `3|𝒢| ≥ 2(n − 1) − K`** (`Fam.two_mul_le`). Let `d` be the number of vertices touched by exactly one member. Then `2|𝒢| ≥ (n − 1) + (n − 1 − d)`, and `|𝒢| ≥ d − K`, because only a single is the only member at both of its ends. Add. ∎

**3. Exchange lemma** (`Fam.exchange`). Let `G` be a single, `a = mex G`, `u = max G`. By 1, `a + 1 ∈ G` and `u − 1 ∉ G`. Let `y ∈ G`, `y < u`, and `t = u − 1` or `t = u + 1 ≤ n`. Suppose that

- `a < y` and all points between `a` and `y` are in `G`; or `y < a` and no member has its `max` strictly between `y` and `a`;
- no member with `mex = y` has a larger `max` than `u`.

Then some member `J` has `max J = t` and `mex J < a`.
*Proof.* Let `X = (G ∖ y) ∪ {t}`. Only `G` has an end at `a` or at `u − 1`, and `X ≠ G`, so `X` is not a member (if `mex X = y` and `max X = u + 1`, by the second condition).
A member `H ⊋ X` that is linked to `X`: `H ≠ G` contains `u`, so `max H > u`. If `y ∈ H`, then `G ⊊ H`, so `mex H > u`; but `mex H < max X ≤ u + 1`. If `y ∉ H`, then `mex H` is `a` or `y`; the first gives `H = G`, the second is excluded.
So a member `J ⊊ X` is linked to `X`. If `t ∉ J`, then `J ⊊ G`, so `mex X < max J < a`, hence `mex X = y < a`, excluded by the first condition. So `t ∈ J`, and `max J = t`, because `max J = u` gives `J = G`. As `a ∉ J` and `J ≠ G`, `mex J < a`. ∎

**4. Alternative** (`Fam.near_or`). Call a single `G` *near* if both neighbours `u − 2` and `u` of its right end `u − 1` are `max − 1` of members with `mex < a` (the vertex `n` does not exist and counts as fulfilled).
Call it *far* if both neighbours `a − 1` and `a + 1` of its left end are `mex` of members with `max > u` (the vertex 0 does not exist and counts as fulfilled). **Every single is near or far.**
*Proof.* If `G` is not near, 3 with `y = a + 1` and with `y = a − 1` shows that it is far: both points are in `G`, and the first condition is empty. ∎

**5. Two of three** (`Fam.near_of_two`). Let `a, a + 1, a + 2` be the `mex` of three singles. Then the first or the third is near.
*Proof.* Let `G, G'` be the first and the third. If `max G > max G'`: `a + 2 ∈ G` (look at `[a + 2] ∖ a`; no member has `max` equal to `a + 1` or `a + 2`), and only `G'` has `mex = a + 2`, so 3 with `y = a + 2` shows that `G` is near. If `max G' > max G`, 3 with `y = a` for `G'`. ∎

**6. Count** (`Fam.card_not_near`, `Fam.dual`, `Fam.card_single_le`). Let `q` be the number of singles that are not near, `p` the number of those that are not far.

- `K ≤ 2q + g`: for a near `G` take the vertex `u − 2`. If it is in a single, this single is a `J` with `max J = u − 1`, `mex J < a`. If `J` were near, a member with `max = u` and `mex < mex J` would exist, but only `G` has `max = u`. So `K − q ≤ g + q`.
- `2q ≤ p + 2g + 1`: for `G` not near take the vertices `a + 1` and `a − 1` (one is missing if `a = 1`). If such a vertex is in a single, it is the `mex` of that single `H`, and `max H > u`. `H` is not far, for otherwise there is a member with `mex = a` and `max > max H`. By 5 a vertex in a single is taken only once; a vertex outside at most twice.
- **Dual.** The complements in reversed order form a family of the same kind; a member with ends `v, w` gets the ends `n − w, n − v`, singles stay singles, near and far change places. So also `K ≤ 2p + g` and `2p ≤ q + 2g + 1`.

Hence `p + q ≤ 4g + 2` and `K ≤ p + q + g ≤ 5g + 2`. With `2K + g = n − 1` and 2: `33|𝒢| ≥ 17n − 19`, and `|F| = n + 1 + |𝒢| ≥ (50n + 14)/33`. ∎

## 5. Remarks

- Step 1 alone gives `|𝒢| ≥ (n − 1)/2`, that is, the bound of [2].
- The largest number `K` of singles is 0, 1, 1, 1, 2, 2, 2, 3 for `n = 5, …, 12` (computer search with a SAT solver over all maximal families; no certificates kept). If `K ≤ n/3 − 1` holds in general, step 2 gives `sat*(n, 2C₂) ≥ 14n/9`.
- A component with `k` vertices has at least `k − 1` edges, so `|𝒢| ≥ n − 1 − T`, with `T` the number of components that are trees. For `n ≤ 6` only 6 of the 26 900 maximal families have a component that is a tree. A better bound on `T` is the way to improve the factor.

## References

[1] B. Keszegh, N. Lemons, R. R. Martin, D. Pálvölgyi, B. Patkós, *Induced and non-induced poset saturation problems*, arXiv:2003.04282 (2020); J. Combin. Theory Ser. A (2021).
[2] R. R. Martin, N. Veldt, *Induced saturation of the poset 2C₂*, arXiv:2408.14648; Annals of Combinatorics (2025), doi:10.1007/s00026-025-00764-z.
