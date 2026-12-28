# `2C₂`: a rank conjecture that gives `sat*(n, 2C₂) = 2n` (session 269, 2026-12-27)

**Continue in `two-chains-cut.md` (session 270):** an induction that cuts the ground set in two, and a form of the conjectures below that is weaker than both ("Partition").

**Not proved: the two conjectures below (rank, priority).** Proved: that each is enough, two cases of the first, and two lemmas on the members (Lean, except the easy "priority is enough"). It replaces the "gain" conjecture of `two-chains-induction.md` as the best open step:
it is linear, it needs no "least completion", it holds on every family tested, and for most functions the reason is already visible.

## The conjecture

Words as in `two-chains-induction.md`: `F` is a maximal family with (P) on `[n]`, `𝒢` its members that are not initial segments. Take any weights `β(u) > 0` on the points. For `G ∈ 𝒢` with `g = mex G` let

> `w_G = Σ_{u ∈ G, u > g} β(u) (e_u − e_g)`.

**Conjecture (rank).** The vectors `w_G`, `G ∈ 𝒢`, have rank `n − 1`, for all positive weights `β`.

**The weights must not depend on the gap `g`.** With weights `c(g, u)` the statement is false from `n = 6`; see "Refuted".

They all lie in the space of vectors with sum 0, so the conjecture says that they span it. It gives `|𝒢| ≥ n − 1`, so `sat*(n, 2C₂) = 2n` for every `n`; one choice of weights for each family would be enough.
The same with a function: call `λ : [n] → ℝ` *balanced* on `G` if `λ(mex G)` is the weighted average of `λ` over the later points of `G`. The conjecture says: **only the constants are balanced on all members.** As a search problem:

> **(T)** If `λ` is not constant and `F` is a family with (P) whose members are all balanced, then some set `X` that is not balanced is not linked to any member.

**Signs.** For a family with `n − 1` members the determinant of the `w_G` (coordinates `2, …, n`) is a polynomial in the `β(u)`. In every family tested **all its coefficients have the same sign**: all families of least size for `n = 4, 5, 6, 7` (12, 65, 422, 3145; mode `signs`).
This is stronger than the conjecture for these families, and it suggests a proof by an expansion like the matrix-tree theorem.

## A simpler conjecture: a priority order

For `G ∈ 𝒢` with `g = mex G` let `G₊ = {u ∈ G : u > g}`. Take an order of priority on the points and give `G` **one edge**, `{g, first point of G₊ in this order}`.

**Conjecture (priority).** For every maximal family some order makes this graph connected on `[n]`.

A connected graph on `n` points has at least `n − 1` edges, and each member gives one, so this gives `|𝒢| ≥ n − 1` with no linear algebra. It also gives the rank conjecture for one choice of `β` (`β(u)` very large for the first point, much smaller for the second, …).

- Tested, no failure (mode `priority`): **every maximal family for `n ≤ 6`**; all 3145 families of least size for `n = 7` and 600 for `n = 8`; 3745 random families with `n = 7, 8`; the families (A), (B) with `n = 11` (scratch run).
- **A warning:** for `n = 8` two families of least size have exactly **one** good order of 5040: `24, 1345, 46, 168, 123567, 1234578, 235678` (order `3 5 7 8 6 4 2`) and the same with `167, 123568` for `168, 123567`. Here all coefficients of the determinant still have one sign. So this conjecture may fail for some larger `n`, and the rank conjecture is the safer one.
  A search for a counterexample found none (scratch run): over 26 000 families of least size with `n = 8`, two samples of at least 1034 with `n = 9`, and a descent towards few good orders (exchange two members; 4707 families with `n = 8`, 4042 with `n = 9`). The fewest good orders for `n = 9` were 2 of 40 320: `24, 1345, 46, 167, 68, 123569, 235679, 12345789`.
- *Greedy version.* `C` starts as one point. A member *crosses* `C` if exactly one of these holds: `mex G ∈ C`; `G₊` meets `C`. If a member crosses, add a point of `G₊` or add `mex G`; later points have lower priority, so the edge stays.
  - If `1 ∉ C`, some member crosses. (Let `c = min C`. The set `{c}` is a member, or is linked to a `G ∋ c` with `mex G < c`; both cross.)
  - If `1 ∈ C ≠ [n]`, there may be none ("dead"). Then a member contains all of `[n] ∖ C`, has its `mex` in `C` below `max([n] ∖ C)`, and has points of `C` after its `mex`. (`X = [n] ∖ C` must be linked to a member.)
  - Some start and some choices reach `[n]` in 26 608 of the 26 616 families for `n = 6`. In the other 8 (first one: `23, 24, 46, 1345, 12356`) 36 to 60 of the 720 orders work, but none of them is greedy.
- *The point 2 can always be the last in the order:* all families for `n = 4, 5`, all of least size for `n = 6`, a sample of 2218 for `n = 6` and of 263 of least size for `n = 7` (scratch run). No other point has this property, for the last place or for the first, and none has it for the last but one after 2 is put last.
  First step of a proof: by the swap lemma with `a = 1`, `b = 2`, either `{2} ∈ F` or some member has `mex = 2`.
- *Local search.* Take a component `K ∌ 1` of the graph and move `c = min K` to the front of the order. The edges inside `K` stay (their members have `mex ≥ c`), and `K` gets at least one new edge, to a point before `c`. But another component can break, and **this can run in a circle**: `3, 25, 1236, 14567, 568, 1234578, 124678` with the orders `2 8 7 5…`, `5 2 8 7…`, `7 5 2 8…`, `8 7 5 2…`; from 1575 of its 5040 orders no choice of components leads to a good one.
  For `n ≤ 7` it ended in every run (mode `moves` and scratch runs). So the tests up to `n = 7` were not enough to see this.
  Two points alone never form a circle if one always takes the component with the least `c`: if `z < z'` are moved in turn, `[z−1] ∪ {z'}` is linked to nothing.
- *Fixed rules for the order fail:* decreasing, increasing, by the number of `G₊` that contain the point (either way). Decreasing: 6 failures in the 265 families for `n = 5`.

## The self-dual form

Put `P_u = (β(u), β(u) λ(u))`, vectors in an open half-plane, and `Inv(X) = {(v, u) : v < u, v ∉ X, u ∈ X}`. Then:

- `G` is balanced if and only if `P_{mex G}` is parallel to the sum of the `P_u`, `u ∈ G`, `u > mex G`;
- `X` is initial if and only if `Inv(X) = ∅`, and **nested sets `T ⊊ W` are linked if and only if `Inv(T) ∩ Inv(W) ≠ ∅`** (a common pair is `v ∉ W`, `u ∈ T`, `v < u`; this is the definition of (P));
- area version of the conjecture: let `Φ(X) = Σ_{(v, u) ∈ Inv(X)} det(P_v, P_u)`. If `Φ = 0` on all members of a maximal family, then all `P_u` are parallel. Equivalent: the vectors `z_G = Σ_{Inv(G)} β(v) β(u) (e_u − e_v)` have rank `n − 1`.

The area version also gives `|𝒢| ≥ n − 1`, and it does not change under the duality `X ↦` reversed complement. It is a different statement from the first one (another notion of "balanced"), with its own evidence below.

## In Lean (`ErdosResearch/TwoChainsRank.lean`, no `sorry`, standard axioms; output in `data/two-chains-rank-check.txt`)

1. **`card_le_card_core_add_one`.** If only the constants are balanced on all members of `𝒢`, then `n ≤ |𝒢| + 1` (any weights, also `c(g, u)`).
2. **`IsMaximal.const_of_first_least`.** If `λ` is balanced on `𝒢` and takes its least value at the point 1, then `λ` is constant. With `−λ`: the same for the greatest value.
   *Proof.* `X = {u : λ(u) > λ(1)}`. A member `G ⊇ X` with a gap `g < max X`, or a member `G ⊆ X` with a gap at 1, or `X` itself, has the least value at its gap and a larger one later. So it is not balanced, and `X` is linked to nothing. ∎
   A `λ` with two values is covered, so the sets `{mex G} ∪ {u ∈ G : u > mex G}` always form a connected hypergraph.
3. **`IsMaximal.exists_below_star` (star lemma).** For a point `q` let `A(q) = {q} ∪ {mex G : q ∈ G ∈ F, mex G < q}`. If `A(q) ⊆ X ⊆ [q]` and `X ≠ [q]` is not initial, then a member `H ⊂ X` is linked to `X`.
   (A member above `X` would contain `q`, so its `mex` would be in `A(q) ⊆ X`.) For `A(n) = [n]` the bound is immediate: `n − 1` members with different `mex`.
4. **`IsMaximal.exists_swap` (swap lemma).** Let `a < b`. If a member `G` contains `b` and misses `a`, then some member `H` contains `a` and misses `b`. If `X = (G ∖ b) ∪ a` is not initial, `H` is not initial either.
   *Proof.* If `X ∉ F`, it is linked to a member `H`. If `H ⊃ X` contained `b`, then `G ⊂ H` would be linked; if `H ⊂ X` missed `a`, then `H ⊂ G` would be linked. ∎ In words: for no pair `a < b` do the members only "prefer" the later point. No loss, no extremal choice is needed (unlike `exists_exchange` in `TwoChainsRemovable.lean`).

## By hand, not in Lean

- **Lemma A.** Let `M_g` be the average of `λ` over `(g, n]`. If `G` is balanced, `λ(g) ≤ t` for `g = mex G`, and `G` contains every `u > g` with `λ(u) > t`, then `M_g ≤ t`. (Adding the missing points, all `≤ t`, does not raise the average.) Mirror image for `≥`.
  So for `W ⊆ {m < n : λ(m) ≤ t < M_m}`, `W ≠ ∅`, the set `[n] ∖ W` is not balanced and nothing above it is linked to it.
- **Trimming.** For a non-member `X`, replace it by `X ∪ [mex G]` if `G ⊃ X` is linked to it, and by `X ∩ [max H − 1]` if `H ⊂ X` is. The `mex` never falls, the `max` never rises, and one of them changes. So every `X` ends at a member or at an initial segment, and every set on the way has the form `[a] ∪ (X ∩ (a, b])`.
  For a level set `{u : λ(u) > t}` all these sets are unbalanced, so for a balanced family it always ends at an initial segment.

## Evidence (`scripts/diamond/two_chains_rank.py`; output in the same data file)

- **Every maximal family for `n ≤ 6`** (3, 16, 265 and 26 616 families for `n = 3, 4, 5, 6`; mode `all`): full rank, with weights 1 and with one random choice of `β`. (A SAT solver that lists the families in another way finds the same four numbers.)
- **Rank, 32 kinds of weights for each family, no failure:** all families of least size for `n = 5, 6, 7` (65, 422, 3145), 600 for `n = 8`, 60 for `n = 9`; 5950 random families, `n = 5, …, 8`; the families (A), (B) with `n = 11`, the 7-point family and the glued 15-point family of `two-chains-induction.md`, and their duals (these killed our earlier conjectures).
  The ranks are computed modulo `2⁶¹ − 1`; a full rank there is a full rank over ℚ.
- **Area version:** 49 436 random families for `n = 3, …, 6` always leave an unlinked `X` with `Φ(X) ≠ 0` (mode `area`). The `z_G` have full rank, and a determinant of constant sign over 20 random choices of `β`, for all families of least size with `n = 4, 5, 6` and 700 with `n = 7` (scratch run).
- **(T) with random `λ` and `β`:** 38 564 families, `n = 4, …, 7`, always an unlinked `X`, and always one of the form `[x] ∖ W` with `W = {m < x : λ(m) ≤ t < average of λ on (m, x]}` (or the mirror image). Without the cut at `x` this is false (`λ = −1, 0, 2, −2`; `134, 24`: only `23` is unlinked).
- **Without ties in `λ`, and if no `λ(m)` equals `M_m`, (P) is not needed:** there is *one* set `X` that is linked to no balanced set at all. 660 random orders, `n = 5, 6, 7`; only signs and Lemma A are used as conditions, so this is a finite statement about permutations and averages.
  Always a level set of a prefix, `{u ≤ x : λ(u) > t}` or `{u ≤ x : λ(u) < t}`; often, but not always, `[m−1] ∪ {m+1}`. So the difficulty is in ties and in `λ(m) = M_m`, where `[n] ∖ m` is balanced.
- **Orders.** The same problem inside the down-sets of an order on `[n]` with "`i ≺ j` implies `i' ≺ j'` for `i' ≤ i`, `j' ≥ j`" (Catalan many). The least size is the number of incomparable pairs `(i, i+1)`: all 622 orders with `n ≤ 7`. The rank is full in 1900 random families for the orders where all these pairs are incomparable.
  The two ends are the cube and the order where *only* neighbours are incomparable; there the only sets are `[i−1] ∪ {i+1}`, and the statement is trivial. Adding one relation `i ≺ j` removes exactly the sets with `mex = i` and `max = j`. **This is an induction with a trivial base.**

## Refuted (do not test again)

- ***Weights `c(g, u)` that depend on the gap.*** False for `n = 6`: `3, 1245, 246, 12356, 1456` is maximal with (P), and with `c(1,2) = 2`, `c(2,5) = 4`, `c(3,4) = 3`, `c(4,6) = 4` and all others 1 the determinant is 0 (all weights 1: 15). So a proof must use that the weights are the same for all gaps.
  *Why:* each `c(g, u)` has exponent 0 or 1, so each monomial can be made the largest one; here one of 17 has the opposite sign. This happens in 32 of the 422 families for `n = 6` and in 660 of the 3145 for `n = 7`, never for `n ≤ 5`.
  *Why the first tests missed it:* 8 random tables with entries 1, …, 5 for each family gave no failure. For a claim "for all weights", look at the signs of the coefficients, not at random weights.
- *Area version with one weight for each pair `(v, u)`:* the determinant takes both signs (1 of 65 families for `n = 5`, 37 of 422 for `n = 6`; scratch run), so it vanishes for some positive weights.
- *Take the `X` with the greatest or the least `Φ(X)`:* both can be linked to a member. `n = 3`, `P = (1,0), (3,−2), (2,2)`, member `23`.

- *The step in the orders by size:* take out the members with `mex = i`, `max = j`; as many new sets are enough. False (3 in 4000): `3, 25, 124, 145`, `n = 5`, needs `2` and `125` for `25`.
- *Any set of allowed pairs `(mex, max)`, not only closed orders:* least size `n − 2` for `n = 4` with the pairs `(1,3), (1,4)` and the neighbours.
- *Order alone:* `λ(mex G)` strictly between a smaller and a larger later value. False: `234, 235, 1245, 1345` with `λ = 2, 1, 3, 0, 4`. The averages are needed.
- *Small fields:* the rank falls modulo 2, 3, 5, 7, 11, 13. Positivity is essential.
- *One edge for each member:* `{mex G, next point of G}` or `{mex G, max G}` for all `G` do not always connect `[n]` (`n = 5`). With one priority order on the points, chosen for each family, some order always worked (all families of least size for `n ≤ 6`, 400 for `n = 7`; scratch run, script not kept).
- *All weight on the point `n`:* the limit loses rank (`3, 14, 125, 245`).
- *The sets `X ↦ X ∪ {mex G}`, `X ↦ X ∖ {max H}` as moves:* they have cycles (`2, 3, 14`: `4 → 24 → 4`). The moves of "Trimming" have none.
- *Merging an initial block `[q]` with `A(q) = [q]` into one point:* the rest is not always a maximal family with (P) (`13, 34, 235, 1245`; scratch run).
- *Choosing `X` by one extremal rule* (greatest `mex` or greatest `max` among the sets with nothing below, least size among those with nothing above, …): each fails somewhere, the last one only when `λ` has ties.
- *Assigning to each `r < n` that is no `mex` a member `H ∌ r` with `mex H < r < max H` and a second member with the same `mex`:* false for `2, 3, 14`.

## Next steps

0. **First look for a family with no good order for `n = 10, 11`** (start from the families with one or two good orders; count the orders with a small C program). If there is one, go to step 1. If not, **the priority conjecture with 2 as the last point.** Look for the induction: which family on `[n] ∖ 2` has a good order that stays good for `F` when 2 is added at the end? Tools: the swap lemma, the two facts about crossing members.
   If a proof by induction needs a wider class of families, test the class first with mode `priority`.
1. **Prove that the coefficients have one sign**, for families with `n − 1` members. First question: what does one coefficient count? Start with the families for `n = 4, 5` (12 and 65) and the function `polynomial` in the script.
   This alone does not give the bound (a smaller family would have no determinant), but the expansion should show what replaces it.
2. **Or the area version**, where linked means `Inv(T) ∩ Inv(W) ≠ ∅`: for a chain of members `Φ` is additive, and for sets that are not nested `Φ(T) + Φ(W) − Φ(T ∪ W) − Φ(T ∩ W)` only has pairs between `T ∖ W` and `W ∖ T`.
3. Prove the case without ties and with `λ(m) ≠ M_m` for all `m`: a finite statement, no family in it. Conditions for `X` with gap `p`: each `h < p` has the least or the greatest value among `h` and the later points of `X`; the points of `X` after `p` lie on one side of `λ(p)`;
   for each gap `g < max X`, `X` contains all `u > g` with `λ(u)` on the side of `M_g` and at least as far, or `λ(g)` is extreme in `[g, n]`. These are enough for `X`, and they can be met in 1200 random orders with `n ≤ 6`, **but not always**:
   for `λ = 2.5, 2, 0, 3, 1, 4` one also has to use that a gap `g` with only *one* later point on the side of `M_g` is harmless (then `35` works). So start from the exact conditions.
   *Induction on the first point, tried for an hour:* if `X'` works on `[2, n]` and lies on one side of `λ(1)`, then `{1} ∪ X'` works on `[n]`. If no `X` without 1 works, there is a gap `g` with `λ(g)` and `M_g` on the far side of `λ(1)`, and `X'` could then almost always be taken on one side, mostly the far one. It fails in the example above.
4. Then `λ(m) = M_m`. If `[n] ∖ m` is a member, every other member contains `m` or lies in `[m−1]`. If it is not, Lemma A excludes more sets than in step 3, so step 3 should apply.
5. Then ties.
6. Or the induction over the orders, now for the rank statement: if no member has `mex = i` and `max = j`, the step is free.
