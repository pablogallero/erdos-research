# Do saturated families span? A conjecture for every poset, and the poset "V and a point" (sessions 265–266)

`F ⊆ 𝒫([n])` is **`P`-saturated** if it has no induced copy of the poset `P` and adding any other set creates one; `sat*(n, P)` is
the smallest size. Known (Keszegh, Lemons, Martin, Pálvölgyi, Patkós): if for some `n` a `P`-saturated family does not separate
two points `i, j` (every member contains both or neither), then `sat*(n, P)` is bounded. Their conjecture: `sat*(n, P)` is bounded
or at least `n + 1`. The best general bound is `2√n` (Freschi, Piga, Sharifzadeh, Treglown). Both facts are quoted here from the
introduction of arXiv:2610.06527, read on 2026-12-26; the original papers were not opened.

## The conjecture

**Conjecture (span).** If some `P`-saturated family in `𝒫([n])` does not span `ℚⁿ`, then some `P`-saturated family in `𝒫([n])` does not
separate two points.

Not separating `i` and `j` means lying in the hyperplane `a = e_i − e_j`; the conjecture says that if some hyperplane is possible, one of
these is. It would give: `sat*(n, P)` is bounded or `≥ n`, and `≥ n + 1` when `∅` is in every saturated family. That is the
conjecture of Keszegh et al. except for at most one unit, so expect it to be hard, or false for a larger poset.

**Evidence** (`scripts/diamond/poset_span.py`, one SAT problem per poset and hyperplane, all hyperplanes; exhaustive for each line):

| points of `P` | posets | `n` | non-separating family exists | all families span | counterexamples |
|---|---|---|---|---|---|
| 2, 3, 4 | 2, 5, 16 | 3, 4 | 1, 2, 3 (`n = 3`); 1, 2, 5 (`n = 4`) | the rest | 0 |
| 4 | 16 | 5 | 5 | 11 | 0 |
| 5 | 63 | 3, 4, 5 | 1, 7, 13 | 62, 56, 50 | 0 |
| 6 | 318 | 4, 5 | 4, 31 | 314, 287 | 0 |

For 4 points the five are exactly the posets known to be bounded (`C₄`, `C₃ + A₁`, `C₂ + A₂`, the diamond without an edge and its dual).
**Limits:** `n ≤ 5` is small next to 6 points, and many posets are in "all span" only because `n` is small (the count changes from
4 to 31). One implementation, no second program.

## The poset `V̂` = "V and an isolated point" (`v < p, q`; `z` incomparable to the three): SOLVED, `sat* = n + 2`

**Theorem** (session 266, Lean, no `sorry`, standard axioms: `isLeast_card_saturated` in `ErdosResearch/VPointSaturation.lean`; output in `data/vhat-lean-check.txt`).
`sat*(n, V̂) = n + 2` for every `n ≥ 2`, and the same for the dual poset. Proof in prose: `../paper/vhat-saturation-draft.md` (draft, not reviewed by a person).

- **Before:** Ivan and Jaffe, arXiv:2610.06527 (5 October 2026, "The bounded-linear dichotomy holds for all 4 point posets"), Theorem 9: `n/2 + 2 ≤ sat* ≤ n + 2`. In Section 5 they write about the value `n + 2`:
  "We strongly believe that this is true." It is a small result: their paper already settled the main question (bounded or linear); this gives the exact number.
- **What the proof shows** (`Insep.eq_zero`): if no set but `∅` and `[n]` is comparable to every member, the members other than `∅` and `[n]` span `ℚⁿ`. So the span conjecture above holds for `V̂` in the strong form.
- **How the gap of session 265 closed.** Steps 4–9 of that session were made for `T = [n]`. They also work inside any member `T` with `a = 0` outside it and with the incomparable members in a chain (a *frame*), and they give a smaller frame. The case that was left
  open is an ordinary step of that descent, and only one of the two sides is needed. The steps of session 265 are in git history (commit c0ab290), with `scripts/diamond/vhat_structure.py`, which tested them.
- **Checks that do not depend on the proof:** `scripts/diamond/vhat_exact.py` (exhaustive, from the definition: 4, 5, 6 for `n = 2, 3, 4`), `scripts/diamond/vhat_random.c` (about 15 million random families, `n ≤ 6`, no failure).
- **Literature, 2026-12-26.** Zenodo, OpenAlex (since September 2026) and GitHub: nothing on the exact value. Semantic Scholar: no paper cites 2610.06527. arXiv (three queries and Ivan's author page): nothing after 2610.06527, which is still at version 1. Repeat the search before anything is sent to anybody.

## Forks `V_k` (one point below `k` incomparable ones), `k ≥ 2`: `sat* ≥ n + 1`

**Theorem** (session 266, Lean: `fork_add_one_le_card` in `ErdosResearch/ForkSaturation.lean`; prose: `../paper/fork-saturation-draft.md`). The members span `ℚⁿ`, and there are at least `n + 1`; the same for the dual posets.
Published: exactly `n + 1` for `k = 2` (Ferrara et al.), `n/2` for `k = 3` (arXiv:2507.08353), `(n + 1)/9` for more general posets (arXiv:2509.10294, Theorem 13), which is all we found for `k ≥ 4`.
- **The step that does it** (`Saturated.erase_mem`): if `S` is a smallest member that contains `i` and some member is inside `S ∖ {i}`, then `S ∖ {i}` is a member. It works because every tooth is maximal in the poset. For other posets it fails only when the copy has a member above `S ∖ {i}` that misses `i`.
- **Not the end for `k ≥ 3`:** exact values for `k = 3` are `6, 8, 10` for `n = 3, 4, 5`, so `2n`. If `∅` is a member, `F` is saturated for the antichain `A_k`, and for `k = 3` that already gives `2n` (Ferrara et al., quoted). So for `k = 3` only families without `∅` are left.

## The N poset (`a < c`; `b < c, d`): `sat* ≥ n + 1`, in Lean

Published: `(n + 6)/4 ≤ sat*(n, N) ≤ 2n` (Ivan and Wang, arXiv:2511.08965v2). Exact values `6, 8, 10` for `n = 3, 4, 5`.

**Theorem** (session 266, Lean: `exists_pair` and `add_one_le_card` in `ErdosResearch/NPosetSaturation.lean`; proof in prose, one page: `../paper/n-poset-saturation-draft.md`). If `F` is `N`-saturated, then *for every `i` there are two members that differ exactly by `i`*. So `F` spans `ℚⁿ` and `|F| ≥ n + 1`.
- **Idea.** A poset without an induced `N` is a tree of series sums and disjoint unions. Go down the tree to a smallest disconnected part that has both sets with `i` and sets without `i`, and in which no component has both. If `R` is the member just above that part, then `R ∖ {i}` can be added, so it is a member. (If there is only a member `P` just below, the same with `P ∪ {i}`.)
- **Test:** no failure in about 5.8 million random families, `n ≤ 7`, and in `scripts/diamond/n_tree.py` (claim 6), `n ≤ 6`.
- **Literature:** arXiv on 2026-12-26 (newest papers on saturation and posets): nothing on `N` after arXiv:2511.08965v2. Semantic Scholar refused the query (429), and Zenodo, OpenAlex and GitHub were not searched for `N`. Do that before calling it new to anybody.
- **Relation to the published proof** (read on 2026-12-26): their Proposition 11 finds the same kind of pair, but only for some `i`, those outside a middle set `M` of a component. They then finish with the acyclic graph that we also use. Setting `M = ∅` in their argument seems to give all `i` as well; we checked that only quickly, and our proof does not use it.
- **Not `2n`:** the pairs give a forest with `n` edges, so nothing beyond `n + 1`. The data say `2n`.

**Other structure facts** (by hand; tested by the same script). `G = F ∖ {∅, [n]}`; a *cut* of a component of `G` is a member comparable to all of it. (1) Only `∅` and `[n]` are comparable to every member, for `n ≥ 2`. (2) Each component of `G` has one or two cuts: for three consecutive cuts `C₀ ⊂ C₁ ⊂ C₂`, the set `C₀ ∪ (C₂ ∖ C₁)` could be added.
(3) With two cuts `C ⊂ D`, the members between them form an `N`-saturated family in the cube `[C, D]`. **Refuted:** the part of a component below its least cut is saturated in its own cube (`n = 4`: in `∅, 1, 12, 13, 14, 23, 34, 124, 234, 1234`, the part `23, 34` below `234`: `2` can be added inside the cube of `234`).

## The poset `2C₂` (two disjoint chains of two points): open, `sat* = 2n`?

Known (Keszegh et al., quoted from arXiv:2610.06527): `n + 2 ≤ sat*(n, 2C₂) ≤ 2n`. **Data (session 266):** exactly `6, 8, 10` for `n = 3, 4, 5` (SAT with a cardinality bound, `scripts/diamond/poset_min.py`), and never less than `2n` in random families for `n ≤ 7`.

**Proved by hand (not in Lean).** Let `F` be `2C₂`-saturated. Without `2C₂`, inclusion on `F` is an *interval order*: the sets `D(S) = {S' ∈ F : S' ⊊ S}` form a chain `D_0 ⊂ … ⊂ D_m`. Let `l(S)` be the index of `D(S)`, and `r(S)` the largest `t` with `S ∉ D_t`;
so `S ⊊ T` if and only if `r(S) < l(T)`. For `1 ≤ t ≤ m` let `A_t` be the union of the members with `r < t`, and `B_t` the intersection of those with `l ≥ t`. Then `A_t ⊆ B_t`, `A_1 = ∅`, `B_m = [n]`.
- *Every set `X` with `A_t ⊆ X ⊆ B_{t+1}` is a member.* The down-sets of `F ∪ {X}` still form a chain. If `X ⊊ T`, then `l(T) ≥ t`. If `S ⊊ X`, then `r(S) ≤ t`. If `T` does not contain `X`, then `l(T) ≤ t`. The only possible conflict is `S ⊊ X ⊊ T` with `r(S) = t = l(T)`, but `S ⊊ T` needs `r(S) < l(T)`.
- *`|B_{t+1} ∖ A_t| ≤ 2`:* members strictly between them have `l = r = t`, so they are pairwise incomparable.
- So **`F` contains a full chain `∅ = C_0 ⊂ C_1 ⊂ … ⊂ C_n = [n]`**, and what is missing for `2n` is that there are `n − 1` members outside it. (Checked on millions of random families, `n ≤ 7`: no failure.)

**Refuted ways to count the other `n − 1`:** (a) join, for each member `G` outside the chain, the first step it misses with the last step it needs: this graph on the `n` steps is not always connected (`n = 5`: `∅, 3, 15, 23, 25, 235, 345, 1234, 2345, 12345`, no chain works);
(b) the members outside the chain have rank `≥ n − 1`: false (`∅, 1, 3, 5, 12, 13, 123, 1234, 1235, 12345` with the chain `1, 13, 123, 1234`); (c) there are at least as many members with `l < r` as indices `2 ≤ t < m` with `A_t = B_t`: false (`∅, 1, 2, 4, 14, 124, 134, 1234`).
In (c) other members at a single level make up for it, so the count has to mix both kinds: `|F| = 2 + Σ_t (p_t + (λ_t + ρ_t)/2)` over the inner levels, where `p_t` members have `l = r = t`, and `λ_t`, `ρ_t` of the others have `l = t` or `r = t`.

## Next steps

1. Card #505 asks Pablo what to do with these results. For `V̂` and the forks the natural step is to write to Ivan and Jaffe, or a short arXiv note; both are his decision.
2. **N poset:** finish the literature check (section above). Then: is it `2n`? The pairs only give `n + 1`. Does the same descent work for other posets whose free families have a tree structure?
3. Forks with `k = 3`: is it `2n`? Only families without `∅` are open.
4. `2C₂`: the count of the `n − 1` members outside the chain (section above).
5. Does the descent through frames work for other posets with an isolated point? Ivan and Jaffe ask how the saturated families of `P` and of "`P` and a point" are related.
6. Try to break the span conjecture: 6 points with `n = 6`, 7 points with `n = 5`. A counterexample would also be worth writing down.
