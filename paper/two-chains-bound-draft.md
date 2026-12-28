# Saturated families for two disjoint chains: `sat*(n, 2C₂) ≥ (5n + 1)/3`

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-28. It replaces the draft of the same day with the bound `(50n + 14)/33`; that proof is kept in `notes/two-chains-bound.md`.
> Theorem 1 is checked by Lean in full (`ErdosResearch/TwoChainsReduction.lean`, `TwoChainsEnds.lean`, `TwoChainsBound.lean`, `TwoChainsMixed.lean`; no `sorry`, standard axioms; output in `notes/data/two-chains-mixed-check.txt`).
> The names in `code` are the Lean theorems. This text follows the Lean proof, but only the Lean files are machine-checked.

## 1. Result

`2C₂` is the poset of two disjoint chains `p < p'`, `q < q'` with no other relation. A family `F` of subsets of an `n`-element set is *saturated* if it has no induced copy of `2C₂`, but adding any other subset creates one. `sat*(n, 2C₂)` is the smallest size of such a family.
Keszegh, Lemons, Martin, Pálvölgyi and Patkós [1] proved `n + 2 ≤ sat*(n, 2C₂) ≤ 2n`. Martin and Veldt [2] improved the lower bound to `3n/2 + 1/2`.

**Theorem 1** (`Saturated.five_mul_card_le`). *`sat*(n, 2C₂) ≥ (5n + 1)/3` for every `n`.*

The truth is probably `2n`; this is known for `n ≤ 11` (our computer search, with checked certificates).

## 2. Reduction to one order (`Saturated.exists_maxChain`, `Saturated.exists_isMaximal_Icc`)

Let `F` be saturated. For a member `W` let `A(W)` be the union of the members strictly inside `W`. As there is no `2C₂`, the sets of members below two members are nested, so the `A(W)` form a chain, and `T ⊆ A(W) ⊆ W` whenever `T ⊊ W` in `F`.
Conversely, a family with a chain through all its inclusions, in this sense, has no `2C₂`. So a set that is comparable to all `A(W)` is a member. Take a maximal chain `M` that contains all `A(W)`: `M ⊆ F`, and `M` orders the points so that `M = {∅, [1], …, [n]}`. (That a saturated family contains a maximal chain is a theorem of [1].)

For a set `W` let `mex W` be the least positive integer not in `W`. In this order `F` is a **maximal** family with

> (P) if `T ⊊ W` are members, then `max T < mex W`.

Initial segments `[k]` satisfy (P) with every set. Let `𝒢` be the set of the other members; for these `mex G < max G`. Then `|F| = n + 1 + |𝒢|`, and Theorem 1 says `3|𝒢| ≥ 2(n − 1)`.

By maximality, for every `X ∉ F` there is a `G ∈ 𝒢` that *blocks* it: `G ⊋ X` and `mex G < max X`, or `G ⊊ X` and `max G > mex X`.

## 3. Two sets of points

Let `A = {mex G : G ∈ 𝒢}` and `B = {max G − 1 : G ∈ 𝒢}`, both inside `{1, …, n − 1}`. **`A ∪ B = {1, …, n − 1}`** (`Fam.exists_touch`): take `X = [v − 1] ∪ {v + 1}`; a set that blocks it from above has `mex = v`, one that blocks it from below has `max = v + 1`, and `X` itself has both. A point of `A ∩ B` is *mixed*; `ρ` is the number of mixed points.

Call `G ∈ 𝒢` *lonely* if no other member of `𝒢` has the same `mex` or the same `max`. Write `G = (a, w)` for `a = mex G`, `w = max G − 1`; so `a ∈ A`, `w ∈ B`. Let `p` be the least point of `B` in `[a, w]` and `q` the greatest point of `A` in `[a, w]`.

**Lemma 2** (`Fam.mem_of_first`, `Fam.notMem_of_last`). *If `G` is lonely, then `(a, p] ⊆ G` and `G ∩ (q, n] = {w + 1}`.*
*Proof.* Let `p > a` and `X = [p] ∖ a`. If a member `D ⊆ X` has `max D > a`, then `max D − 1 ∈ B ∩ [a, p)`, which is empty. So `X ∈ 𝒢` or some `U ⊋ X` in `𝒢` has `mex U < p`; in both cases a member that contains `X` has `mex = a`, and it is `G`. The second statement is the dual, with `X = [q] ∪ {w + 1}`. ∎

**Lemma 3** (`Fam.owner`). *Every lonely `G` satisfies one of these:*
- (L) *`p` is mixed, and `G` has the least `w` among the lonely sets with the same `p`;*
- (R) *`q` is mixed, and `G` has the greatest `a` among the lonely sets with the same `q`.*

*Proof.* Suppose neither holds. We choose `y ∈ G` with `y ≤ p` and `t ∉ G` with `t > q`.
If `p` is not mixed, `y = p`; then `p ≠ a`, as `a ∈ A`. Otherwise there is a lonely `G₁ = (a₁, w₁)` with the same `p` and `w₁ < w`; then `y = a₁`. If `q` is not mixed, `t = q + 1`; then `q ≠ w`. Otherwise there is a lonely `G₂ = (a₂, w₂)` with the same `q` and `a₂ > a`; then `t = w₂ + 1`. By Lemma 2 `y ∈ G` and `t ∉ G`.

Let `X = (G ∖ y) ∪ {t}`. Then `mex X = min(a, y)` and `w + 1 ∈ X`. We show that nothing blocks `X` and that `X ∉ 𝒢`.

*From above (or `U = X`).* Let `U ⊇ X`, `mex U < max X`. If `y ∉ U`, then `U` contains all points below `y` except perhaps `a`. If `mex U = a`, then `U = G`, but `t ∉ G`. So `mex U = y`. If `y = p`, then `p ∈ A` is mixed, a contradiction. If `y = a₁`, then `U = G₁`, but `w + 1 ∈ U` and `max G₁ < w + 1`.
If `y ∈ U`, then `U ⊋ G`, so `mex U > w + 1` by (P). Hence `t > w + 1`, so `t = w₂ + 1` and `mex U ∈ A ∩ (w + 1, w₂]`; but `q ≤ w` is the greatest point of `A` in `[a₂, w₂]`.

*From below.* Let `D ⊆ X`, `max D > mex X`. If `t ∉ D`, then `D ⊊ G`, so `max D < a` by (P). So `y < a`, `y = a₁` and `max D − 1 ∈ B ∩ [a₁, a)`; but `p ≥ a` is the least point of `B` in `[a₁, w₁]`.
If `t ∈ D`: by Lemma 2 the only points of `X` above `q` are `t` and `w + 1`. If `max D = w + 1`, then `D = G`, but `y ∉ X`. So `max D = t`. If `t = q + 1`, then `q ∈ B` is mixed, a contradiction. If `t = w₂ + 1`, then `D = G₂`; but `a < a₂` gives `a ∈ G₂`, and `a ∉ X`. ∎

## 4. Count (`Fam.two_mul_le_three_mul`)

Different lonely sets have different `mex` and different `max`. So for each mixed point there is at most one lonely set as in (L) and at most one as in (R): **the number `K` of lonely sets is at most `2ρ`**.

Take the points of `A` and of `B` apart; together they are `|A| + |B| ≥ n − 1 + ρ`. Each `G ∈ 𝒢` serves its `mex` in `A` and its `max − 1` in `B`. Let `d` be the number of points that are served only once. Then `2|𝒢| ≥ 2(|A| + |B|) − d`. A member that is the only one at both of its points is lonely, so `d ≤ |𝒢| + K`. Together

`3|𝒢| ≥ 2(n − 1 + ρ) − K ≥ 2(n − 1)`,

and `|F| = n + 1 + |𝒢| ≥ (5n + 1)/3`. ∎

## 5. Remark

Take the points of `A` and `B` as the vertices of a graph and the members of `𝒢` as edges. If at most `ρ` components are trees, then `|𝒢| ≥ |A| + |B| − ρ ≥ n − 1` and `sat*(n, 2C₂) = 2n`. Lemma 3 is a weak form of this for trees with one edge. A local statement that would give it for all trees is in `notes/two-chains-mixed.md`; it is tested, not proved.

## References

[1] B. Keszegh, N. Lemons, R. R. Martin, D. Pálvölgyi, B. Patkós, *Induced and non-induced poset saturation problems*, arXiv:2003.04282 (2020); J. Combin. Theory Ser. A (2021).
[2] R. R. Martin, N. Veldt, *Induced saturation of the poset 2C₂*, arXiv:2408.14648; Annals of Combinatorics (2025), doi:10.1007/s00026-025-00764-z.
