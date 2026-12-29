# `sat*(n, 2C₂) ≥ (5n + 1)/3` (session 273, 2026-12-28)

Before: `(50n + 14)/33 = 1.515… n` (`two-chains-bound.md`), published `3n/2 + 1/2` (Martin, Veldt). The conjecture is `2n`.

Words as in `two-chains-system.md`: a system `(𝒰, 𝒟)` on `[N]`; a maximal family with (P) gives the system `(𝒢, 𝒢)`. `mex X` is the least missing point. **Theorem.** `3 |𝒰 ∪ 𝒟| ≥ 2(N − 1)` for every system. So `|𝒢| ≥ 2(n − 1)/3` and `sat*(n, 2C₂) ≥ n + 1 + 2(n − 1)/3 = (5n + 1)/3`.

- **Lean:** `ErdosResearch/TwoChainsMixed.lean`, `TwoChains.Saturated.five_mul_card_le : Saturated F → 5 * Fintype.card α + 1 ≤ 3 * F.card`. No `sorry`, standard axioms only. Output: `data/two-chains-mixed-check.txt`. Lean proves it for families (`𝒰 = 𝒟 = 𝒢`); for systems in general the proof below is by hand.
- No conjecture and no computer search is used. Not reviewed by a person; nothing sent to anybody.
- **Literature, 2026-12-28** (arXiv, OpenAlex, Zenodo): no better bound than the one of Martin and Veldt found.
- It replaces the proof of session 271, which needed an exchange lemma, two kinds of singles and a count with five inequalities. Here one exchange is enough, because it changes two points at the same time.

## Words for the proof

- `A` = the set of all `mex U`, `U ∈ 𝒰`; `B` = the set of all `max D − 1`, `D ∈ 𝒟`. Both are subsets of `{1, …, N − 1}`, and **`A ∪ B = {1, …, N − 1}`** (look at `[v − 1] ∪ {v + 1}`). A point of `A ∩ B` is *mixed*; `ρ` is the number of mixed points.
- A *lonely* set is a `G ∈ 𝒰 ∩ 𝒟` that is the only member of `𝒰` with its `mex` and the only member of `𝒟` with its `max`. Write `G = (a, w)`, `a = mex G`, `w = max G − 1`. Then `a ∈ A`, `w ∈ B`. `K` is the number of lonely sets.
- For `G = (a, w)` let `p` be the least point of `B` in `[a, w]`, and `q` the greatest point of `A` in `[a, w]`.

## Proof

**1. `(a, p] ⊆ G`, and `G ∩ (q, N] = {w + 1}`.** For `p > a` look at `X = [p] ∖ a`. A `D ⊆ X` with `max D > a` has `max D − 1 ∈ B ∩ [a, p)`, which is empty. So some `U ⊇ X` has `mex U < p`, hence `mex U = a`, `U = G`. The second statement is the dual (`X = [q] ∪ {w + 1}`). ∎

**2. Owners.** *Every lonely `G` satisfies one of these:*
- (L) *`p` is mixed, and `G` has the least `w` among the lonely sets with the same `p`;*
- (R) *`q` is mixed, and `G` has the greatest `a` among the lonely sets with the same `q`.*

*Proof.* Suppose neither holds. Choose `y`: if `p` is not mixed, `y = p` (then `p ≠ a`, because `a ∈ A`); otherwise there is a lonely `G₁ = (a₁, w₁)` with the same `p` and `w₁ < w`, and `y = a₁`. By 1 (or because `a₁ < a`) `y ∈ G`, and `y ≤ p`.
Choose `t`: if `q` is not mixed, `t = q + 1` (then `q < w`); otherwise there is a lonely `G₂ = (a₂, w₂)` with the same `q` and `a₂ > a`, and `t = w₂ + 1`. By 1 `t ∉ G`, and `t > q`.
Let `X = (G ∖ y) ∪ {t}`. It is not initial, `mex X = min(a, y)`, `w + 1 ∈ X`.
- *Some `U ⊇ X` with `mex U < max X`.* If `y ∉ U`: `U` contains every point below `y` except perhaps `a`; `a ∉ U`, `a < y` gives `mex U = a`, `U = G`, but `t ∉ G`. So `mex U = y`. If `y = p`, then `p ∈ A` would be mixed. If `y = a₁`, then `U = G₁`, but `w + 1 ∈ X` and `max G₁ = w₁ + 1 < w + 1`.
  If `y ∈ U`: `U ⊋ G`, so `mex U > w + 1` by (1) of the definition. Hence `t > w + 1`, so `t = w₂ + 1`, and `mex U ∈ A ∩ (w + 1, w₂]`; but `q` is the greatest point of `A` in `[a₂, w₂]`, and `q ≤ w`.
- *Some `D ⊆ X` with `max D > mex X`.* If `t ∉ D`: `D ⊊ G`, so `max D < a` by (1). So `y < a`, `y = a₁`, and `max D − 1 ∈ B ∩ [a₁, a)`; but `p ≥ a` is the least point of `B` in `[a₁, w₁]`.
  If `t ∈ D`: the points of `X` above `q` are `t` and `w + 1`. `max D = w + 1` gives `D = G`, but `y ∉ X`. So `max D = t`. If `t = q + 1`, then `q ∈ B` would be mixed. If `t = w₂ + 1`, then `D = G₂`; but `a < a₂` gives `a ∈ G₂`, and `a ∉ X`. ∎

**3. `K ≤ 2ρ`:** each mixed point is the `p` of at most one set of kind (L), and the `q` of at most one of kind (R), because different lonely sets have different `w` and different `a`.

**4. Count.** Let `V` be `A` and `B` taken apart, `|V| = |A| + |B| = N − 1 + ρ`. A set in `𝒰` serves its `mex` in `A`, a set in `𝒟` serves its `max − 1` in `B`; so a set serves at most two points of `V`. Let `d` be the number of points of `V` served by exactly one set. Then `2|𝒰 ∪ 𝒟| ≥ 2|V| − d`, and `d ≤ |𝒰 ∪ 𝒟| + K`, because only a lonely set is the only one at two points.
Add: `3|𝒰 ∪ 𝒟| ≥ 2|V| − K ≥ 2(N − 1) + 2ρ − 2ρ`. ∎

Names in Lean: `First`, `Last` (`p`, `q`), `Fam.mem_of_first`, `Fam.notMem_of_last` (step 1), `Fam.owner` (step 2), `Fam.two_mul_le_three_mul` (steps 3 and 4).

## What is lost, and the conjecture that would give `2n`

Step 4 is sharp only if no point is mixed and every set is the only one at exactly one of its two points. Take the bipartite graph with the points of `A` and of `B` (taken apart) as vertices and the sets as edges `mex G — max G − 1` (a set with one role only is a loop at its point). A component with `k` vertices has at least `k − 1` edges, and `k − 1` only if it is a tree. With `τ` = number of trees:

`|𝒰 ∪ 𝒟| ≥ |A| + |B| − τ = N − 1 + ρ − τ`.

> **Conjecture (trees).** In a maximal family with (P): `τ ≤ ρ`. *It gives `|𝒢| ≥ n − 1`, so `sat*(n, 2C₂) = 2n`.*

A lonely set is a tree with one edge, and step 2 is the case "one edge" up to a factor 2. **Not proved.** Evidence (`two_chains_system.py trees`): all maximal families for `n = 4, 5, 6` (16, 265, 26 616), samples for `n = 7` (20 000), 8 (300), 9 (200): no failure. `τ = ρ` occurs often, so nothing can be given away.

For lonely sets alone, `K ≤ ρ` (instead of `2ρ`) has no counterexample among all systems for `N ≤ 7` (`owners`, UNSAT). By itself it does not improve the constant: the worst case of step 4 has `ρ = 0`. There all trees have at least two edges, and they must be excluded.

## The good-set statement: one local claim that gives `2n` (tested, not proved)

*Vertices:* `2(N − 1)` of them, `(A, v)` and `(B, v)` for `v = 1, …, N − 1`. A set `G` that is not initial is the edge `(A, mex G) — (B, max G − 1)`. Let `E` be a collection of such sets that respect (1) among each other (`D ⊊ U ⇒ max D < mex U`), and `O` a set of vertices that `E` does not touch. A *possible role at `(A, v)`* is a set `U` with `mex U = v` such that no `D ∈ E` violates (1) with it; at `(B, v)`: a set `D` with `max D = v + 1`, the same way.

> **(Good set)** If `|E| + |O| ≤ N − 2`, there is a non-initial `X` that is blocked by no member of `E` (from above or from below) and by no possible role at a vertex of `O`.

**It gives `τ ≤ ρ`, hence `|𝒰 ∪ 𝒟| ≥ N − 1` and `sat*(n, 2C₂) = 2n`.** *Proof.* The vertices of a system are the `(A, a)`, `a ∈ A`, and `(B, w)`, `w ∈ B`; there are `N − 1 + ρ`. Suppose `ρ + 1` components are trees. Let `W` consist of one vertex of each, `E = ∅`, and `O` = the vertices of the system outside `W`: `|O| = N − 2`. The good `X` is blocked by some role, not at a vertex of `O`, so at a vertex of `W`, by a set `J ∉ E`. Its component is a tree, so `J` has both roles and its other end is not yet in `W`. Add `J` to `E`, and move that end from `O` to `W`: `|E| + |O|` stays `N − 2`. This never stops, but the system is finite. ∎

For `O = ∅` the statement contains the conjecture itself for families. It is about a few sets, not about systems, so it can be tested exhaustively:

**Evidence** (`two_chains_system.py goodset`): all pairs `(E, O)` with `|E| + |O| = N − 2` for `N = 3, 4, 5, 6` (8, 92, 2 242, 161 338 pairs), random ones for `N = 7, 8`: **no failure**, also when `E` is not a forest. Control with `|E| + |O| = N − 1`: failures appear (`N = 4, 5`), **and only when `E` is a forest**. So the right measure seems to be `rank(E) + |O| ≥ N − 1`, with the rank of the graph (the number of edges of a spanning forest): a statement of linear algebra or topology.
The condition (1) towards `E` is needed for the possible roles: without it, `E = {3, 25}`, `O = {(A, 3)}` fails for `N = 5`.

**Proved by hand** (not in Lean):
- **`E = ∅`.** `(A, v) ∈ O` asks for `v ∈ X`, `(B, v) ∈ O` asks for `v + 1 ∉ X`, only for points between `mex X` and `max X`. Each point gets at most two wishes; if there are `c` points with two (contradictory) wishes, at least `c + 2` points have none. So two points `m < M` without a wish have no contradictory point between them, and `X = [m − 1] ∪ {points between with the wish "in"} ∪ {M}` is good. ∎ With `k` edges in `E`, the same count gives `k + 1` such pairs, so `k + 1` sets `X₁, …, X_{k+1}` on intervals that follow one another; each can be blocked only by members of `E`, and a member of `E` blocks at most one from above, `X_i`, and one from below, `X_j`, with `i ≤ j`.
- **Two edges at the same `mex`, `ρ = 0`.** `G = (a, w)`, `H = (a, w')`, `w < w'`, the only sets at `w`, `w'`, `a`. With `p` = least point of `B` in `[a, w]`, `q`, `q'` = greatest points of `A` in `[a, w]`, `[a, w']`. If `(G ∖ p) ∪ {q + 1}` is not good, then `H` contains it, and `(G ∖ p) ∪ (H ∩ (w + 1, N]) ∪ {q' + 1}` is good.

**Idea for a proof: merge.** If `G ∈ E` blocks `X_i` from above and `X_j` from below, take `X_i` up to its maximum `M_i`, leave out `M_i`, follow `G` up to `m_j = mex X_j`, take `m_j` in, and follow `X_j`. This set is not comparable to `G`; one edge and one test set are used up. Lemma "owners" and the two-edge case are of this form. **Where it stops:** when other test sets lie between `i` and `j`, or when two members of `E` cross (`1 → 3`, `2 → 4`).

**Idea for a proof: topology.** Chains of proper non-empty subsets of `[N]` form a sphere of dimension `N − 2`; the initial segments `[1] ⊂ … ⊂ [N − 1]` are one facet. The other sets form a ball, and blocking is a labelling of its vertices by members of the system; `N − 1` labels is what a lemma of Sperner type gives. What is missing is the right condition on the labels near the facet.
A first try with Borsuk–Ulam gives only `|𝒰| + |𝒟| ≥ N − 1`, which is trivial because `A ∪ B = [N − 1]`: take for `U ∈ 𝒰` the odd function `max f + min f − 2f(mex U)` over `mex U` and the later points of `U`, and dually for `𝒟`; at a common zero `f` the first change from the minimum to the maximum of `f` gives a set that nothing blocks. It deals with the vertices in `O` in one step, but a member with both roles needs both functions.

## The degree conjecture: the sharpest form so far (end of session 273, tested, not proved)

A *complete chain* is `X₁ ⊂ X₂ ⊂ … ⊂ X_{N−1}`, `|X_i| = i`, of subsets of `[N]`, none of them initial (a permutation of `[N]` with no initial segment in front). Give every non-initial `X` as label one *set* of the system that blocks it, by the rule

> **wide:** the blocking set with the greatest `max − mex`; if there are several, the first one in a fixed order (in the script: as binary numbers, the smallest).

> **(Degree)** In a system with exactly `N − 1` sets, the number `D` of complete chains whose `N − 1` labels are all different, counted with the sign of the permutation times the sign of the order of the labels, is `1` or `−1`.

**(Degree) gives `|𝒰 ∪ 𝒟| ≥ N − 1`, hence `sat*(n, 2C₂) = 2n`.** *Proof.* Take a system with fewer than `N − 1` sets. The `N − 1` sets `J_a = [a − 1] ∪ {a + 1}` are not all in it. Let `J_a` be missing; it is blocked, say from above by `U₀ ∈ 𝒰`, so `mex U₀ = a` and `max U₀ > a + 1`. Add `J_a` to `𝒰`. Condition (1) still holds: `D ⊊ J_a` with `max D ≥ a` would give `D ⊊ U₀` with `max D ≥ mex U₀`.
All that `J_a` blocks is blocked by the wider `U₀`, so `J_a` is never a label. The dual is the same. Go on until there are `N − 1` sets. One of them is never a label, so `D = 0`. ∎

**Evidence** (`two_chains_system.py degree`; the larger runs were a scratch script with the same rule): no exception in 94 systems for `N = 4`, 385 for `N = 5`, 2 439 for `N = 6`, 16 for `N = 7`. The rule "members of `𝒰` first, least `mex`; else greatest `max`" (`up`) and its dual have no exception either.
**The rule matters:** with labels chosen at random, or the narrowest set, `D = 0` appears from `N = 6` on, for example `𝒰 = {24, 235, 1346, 12356}`, `𝒟 = {24, 45, 1346}`.

**The same count with points as labels is proved.** Label `X` with a point: `mex U` or `max D − 1` for a role that blocks it, chosen freely. **Lemma.** *The signed number of complete chains with the labels `1, …, N − 1`, all different, is `±1`.* *Proof.* Let `𝒞` be the signed sum of all complete chains, a chain of simplices. Take `X_k` out of a complete chain. Exactly two sets fit between `X_{k−1}` and `X_{k+1}`, and their terms cancel, unless one of the two is the initial set `[k]`. So

`∂𝒞 = Σ_k ± (complete chains inside [k]) × (complete chains above [k])`, `k = 1, …, N − 1`. (∗)

A set `X ⊂ [k]` has a label `< k`, a set `X ⊃ [k]` a label `> k`. So the labels `{1, …, N − 1} ∖ {v}`, all different, come only from the cut `k = v`, and there by induction with the sign `±1`. There are only `N − 1` labels, so the image of `𝒞` is `D` times one simplex, and `D` is, up to the sign, the coefficient of each of its faces in the image of `∂𝒞`. ∎ (Test: all families for `N = 4, 5`, 700 other systems, three rules each: `±1`.)

**The recursion (∗) holds for sets as labels too**, and gives the way to a proof. Let `𝒮` be the `N − 1` sets and `J ∈ 𝒮`. Then `D = ± Σ_k` (number of pairs of chains, inside and above `[k]`, whose labels are the sets `𝒮 ∖ J`, each once). **Seen in every test: for each `J` exactly one cut `k(J)` contributes, with `±1`** (mode `cuts`: 94 systems for `N = 4`, 257 for `N = 5`, 901 for `N = 6`, 75 for `N = 7` with the rule `up`; the same with `wide` for `N = 5, 6`).
Both sides of a cut are systems again, with fewer points: the traces `U ∩ [k]` and the `D ⊆ [k]` below, the dual above. So an induction is possible: at most `N − 1` sets in total, at least `k − 1` labels below and `N − k − 1` above by induction, and a label can occur on both sides only if it is a double with `mex < k < max − 1`.
What has to be shown is that for one well chosen `J` one cut remains. Which cut it is (scratch run, rule `up`, `N = 5, 6`, 384 systems): if the first set `J` in the order has only the role in `𝒰`, always `k = mex J`; if it is a double, mostly `mex J` or `max J − 1`, but 5 times a point between them. So a proof can start with the case of a first set with one role.

**Proved by hand, not in Lean (steps of an induction on `N`).** Write `z` for the signed sum of the complete chains, as a combination of sets of `N − 1` labels. With only `N − 1` sets, `z = D·𝒮`.

1. *(Degree) is true if no set has both roles*, for every choice of labels. Each set then has one point (`mex` or `max − 1`). Replace each label by its point: `z = D·𝒮` becomes `D` times `0` or `±1` times the simplex `{1, …, N − 1}`, and by the lemma for points the result is `±1`. So `D = ±1`, and **the sets of `𝒮` have the points `1, …, N − 1`, each once**. ∎
2. *Rule `up`, `J` the first set, only in `𝒰`, `a = mex J`; suppose (Degree) and "at least `n − 1` labels" for fewer points. Then the cut `k = a` contributes `±1` when `J` is left out.* Every member of `𝒰` has `mex ≥ a`, so a set `X ⊂ [a]` has only labels from `𝒟` with `max ≤ a`. A set `X ⊃ [a]` has labels from `𝒰` with `mex > a` or from `𝒟` with `max ≥ a + 2`. So the two sides have no label in common, and `J` is on neither.
   There are at least `a − 1` labels below and `N − a − 1` above, together at most `|𝒮 ∖ J| = N − 2`. So both sides are tight, and by induction each has the count `±1`. ∎
3. *In the situation of 2:* by 1, used below `[a]`, there is **exactly one `D ∈ 𝒟` with `max D = v + 1` for each `v = 1, …, a − 1`**, and these are not in `𝒰`; no `D` has `max D = a + 1`; every other `U` with `mex U = a` is a double. (Test: 791 systems, `N = 4, …, 7`, no exception.)
4. *If `a ≥ 2`:* leave out `{2}`, which is in `𝒟` by 3, instead of `J`. The cut `k = 1` contributes `±1` by induction, and the cuts `2 ≤ k ≤ a` give `0`, because all `k − 1` labels below `[k]` are needed there and `{2}` is one of them.

5. *Flow, for `a = 1` and `J` only in `𝒰`.* All `X ⊆ J` have the label `J` (`J` is first, `1 ∉ X`). So a chain with different labels has `X₁ = {x}` with `x ∈ J`, and `J` is no other label: `X₂ ⊄ J`. Write `X₂ = {x, y}` and let `c(x, y)` be the signed number of ways to go on from there with the labels `T = 𝒮 ∖ J`, each once; exchanging `x` and `y` changes the sign.
   So `D` is the flow `Σ c(x, y)` over `x ∈ J`, `y ∉ J`. With `D_x = Σ_y c(x, y)`, the signed number of chains `{x} ⊂ X₂ ⊂ …` with the labels `T`, we get `Σ_x D_x = 0` and `D = Σ_{x ∈ J} D_x = − Σ_{x ∉ J} D_x`. By induction `D_1 = ±1`. **So it is enough that `D_x = 0` for every `x ∉ J`, `x ≥ 2`.**
   Seen in every test (420 systems, `N = 4, 5, 6`, scratch run): all these `D_x` are `0` one by one, and exactly one `x ∈ J` has `D_x ≠ 0`. A fact to use: by (1) no `D ∈ 𝒟` is a subset of `J`, so every `D` contains a point outside `J`. If `J` is a double, the picture is false (`D_1` can be `0`).

**Missing:** that the cuts `k > a` give `0` (the only gap when the first set has one role), and the case that the first set is a double. In the tests (254 systems, `N = 4, 5, 6`, scratch run) `z = ± J ∧ (below [a]) ∧ (above [a])` always holds in the first case. For systems with more than `N − 1` sets it is false, so the proof has to use the number of sets.

`k(J)` is *not* always a bijection (it fails for 18 % of the systems with `N = 5`, 33 % with `N = 6`), not always an end of `J`, and not always inside `[mex J, max J − 1]`.

**A weaker form that is also enough:** some complete chain has `N − 1` *different* sets that block its members (Hall's condition). No exception among all families for `N = 4, 5`, 300 for `N = 6`, 40 for `N = 7`, 900 other systems. A system with only one such chain: `𝒰 = {2, 1245}`, `𝒟 = {3, 1235}`, `N = 5`, chain `2, 25, 235, 1235`.
**Refuted:** to ask at the same time that the points are different too (`𝒢 = {2, 3, 14}`, `N = 4`); and that the chains that use a double twice cancel out in the count with points.

## Other things seen in session 273 (tests, nothing proved)

A system is *irredundant* if no role can be dropped. A *double* is a set with both roles.

- **Rank, for systems.** `v_U = Σ β_u (e_u − e_mex)` over the points `u ∈ U` after the `mex`, and dually `w_D`; for a double take one of the two. The rank seems to be `N − 1` for all positive weights `β`, for every *irredundant* system; for tight ones (`N − 1` sets) the determinant seems to have a constant sign. Modes `rank` (`N = 5, 6, 7`) and `kernel` (68 000 pairs of a function and weights, each one over all irredundant systems, `N = 5, 6, 7`): no failure. **Without "irredundant" it is false** (37 of 6 000 pairs for `N = 5`), for example `3/U 3/D 14/D 125 245` with `β = (2, 1, 1, 1, 1)`.
- **One set for each `mex` and one for each `max`:** if each point has at most one member of `𝒰` with that `mex` and at most one of `𝒟` with that `max`, then "doubles ≤ mixed points" is UNSAT to refute for `N ≤ 6`, irredundant or not (scratch run). It would give `N − 1` for these systems.

**Refuted** (do not try again):
- "doubles ≤ mixed points" for every irredundant system: false with more than `N − 1` sets. `N = 4`: `𝒰 = {23, 124, 34}`, `𝒟 = {13, 23}`. With at most `N − 1` sets it is UNSAT to refute for `N = 4, …, 7` (mode `mixed`).
- "Every double can be split into two sets by inserting a point": false when there are more sets than needed.
- Purely combinatorial forms of the rank statement (choose one edge `{mex, u}` for each set by a fixed rule, so that the edges connect `[N]`): false for irredundant systems for each rule tried.
- "The sets `[v − 1] ∪ {v + 1}` can always be made free by dropping one member": one failure for `N = 12`.

## Next steps

1. **Prove (Degree) by induction on `N` with the recursion (∗).** Choose `J` (for example the first or the last in the order of the rule) and show that only one cut contributes. Steps 1–4 above are done; the next step is that the cuts `k > a` give `0` when the first set has one role (for `a = 1` this is `D_x = 0` in step 5; for `a ≥ 2` leave out `{2}`). Then the case of a first set with both roles. The rule `up` is easier than `wide`: it stays the same rule on both sides of a cut.
   Otherwise **(Good set)** for forests `E`: two and three edges in general, then the crossing case of "merge".
2. A partial result already improves the constant: with `τ₁`, `τ₂` = number of trees with one and two edges, `4|𝒰 ∪ 𝒟| ≥ 3(N − 1 + ρ) − 2τ₁ − τ₂`; so `2τ₁ + τ₂ ≤ 3ρ` would give `|𝒢| ≥ 3(n − 1)/4`, `sat* ≥ (7n + 1)/4`.
3. The rank conjecture for irredundant systems, if 1 fails: it is linear and has no failure either.
4. If (Good set) is proved: Lean, with `TwoChainsMixed.lean` as the model (`Fam.exists_touch` and `Fam.cover` are the only facts about families that are needed).
5. Session 274 (`two-chains-neutral.md`) tried a different route, linear algebra and unsatisfiable clauses. It leaves the systems of rank at most `N − 2`; read its table of refuted statements before trying a shortcut.
6. Session 275 (`two-chains-split.md`): the graph `{mex G, max G}` on `[N]` and the split at a point `z`. `K ≤ ρ` cannot come from a matching of the lonely sets with their points `p, q` (false for `n = 13`).
