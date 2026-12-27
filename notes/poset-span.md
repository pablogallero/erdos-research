# Do saturated families span? A conjecture for every poset, and the posets V̂, forks, N and 2C₂ (sessions 265–268)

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
- **Correction, 2026-12-27: we are not the first.** Álex Lidón Murcia published the same theorem first, also with a Lean proof (commit of 2026-12-21 00:33 CET, [loose-ends](https://github.com/73is37backwards/loose-ends/tree/main/problems/ivan_jaffe_fork_isolate)); ours is a later, independent proof by another method. Found with a general web search; our search in arXiv, Zenodo, OpenAlex and GitHub on 2026-12-26 missed it. Lesson: before calling anything new, also look at repositories of Lean proofs (`loose-ends` and its RESULTS.md, forks of lean-eval, formal-conjectures).
- **Literature, 2026-12-26 (incomplete, see the correction).** Zenodo, OpenAlex (since September 2026) and GitHub: nothing on the exact value. Semantic Scholar: no paper cites 2610.06527. arXiv (three queries and Ivan's author page): nothing after 2610.06527, which is still at version 1. Repeat the search before anything is sent to anybody.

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
- **Literature, 2026-12-26 (sessions 266 and 267):** arXiv, Zenodo, OpenAlex and GitHub: nothing on `N` after arXiv:2511.08965v2, which appeared in a SIAM journal on 2026-09-17 with the same title. Semantic Scholar still refuses the query (429). Repeat the search before anything is sent to anybody.
- **Relation to the published proof** (read on 2026-12-26): their Proposition 11 finds the same kind of pair, but only for some `i`, those outside a middle set `M` of a component. They then finish with the acyclic graph that we also use. Setting `M = ∅` in their argument seems to give all `i` as well; we checked that only quickly, and our proof does not use it.
- **Not `2n`:** the pairs give a forest with `n` edges, so nothing beyond `n + 1`. The data say `2n`.

**Other structure facts** (by hand; tested by the same script). `G = F ∖ {∅, [n]}`; a *cut* of a component of `G` is a member comparable to all of it. (1) Only `∅` and `[n]` are comparable to every member, for `n ≥ 2`. (2) Each component of `G` has one or two cuts: for three consecutive cuts `C₀ ⊂ C₁ ⊂ C₂`, the set `C₀ ∪ (C₂ ∖ C₁)` could be added.
(3) With two cuts `C ⊂ D`, the members between them form an `N`-saturated family in the cube `[C, D]`. **Refuted:** the part of a component below its least cut is saturated in its own cube (`n = 4`: in `∅, 1, 12, 13, 14, 23, 34, 124, 234, 1234`, the part `23, 34` below `234`: `2` can be added inside the cube of `234`).

## The poset `2C₂` (two disjoint chains of two points): `sat* = 2n`? Reduced to a problem about one order (session 267)

**Correction (session 267).** Session 266 took the known bounds from the introduction of arXiv:2610.06527 (`n + 2 ≤ sat* ≤ 2n`) and missed two sources. Published today:
`3n/2 + 1/2 ≤ sat*(n, 2C₂) ≤ 2n`, with `2n` checked by computer for `n ≤ 6` (Martin and Veldt, *Induced saturation of the poset 2C₂*, arXiv:2408.14648, Annals of Combinatorics 2025), and `sat*(7, 2C₂) = 14`
(Piantedosi, Zenodo 21471031, July 2026, SAT with a checked certificate; not refereed). That a saturated family contains a full chain is Theorem 3.11 of Keszegh et al., not ours.

**Reduction, in Lean** (`TwoChains.Saturated.exists_maxChain` in `ErdosResearch/TwoChainsReduction.lean`; output in `data/two-chains-lean-check.txt`). *A `2C₂`-saturated family `F` contains a maximal chain `M` such that for all `T ⊊ W` in `F` some `Z ∈ M` has `T ⊆ Z ⊆ W`. No other set can be added to `F` without losing this.*
*Proof.* For a member `W` let `A(W)` be the union of the members strictly inside `W`. Without `2C₂` the sets of members below `W` are nested, so the sets `A(W)` form a chain, and `T ⊆ A(W) ⊆ W` when `T ⊊ W`.
A family with a chain through every inclusion has no `2C₂`. So if `X` is comparable to every `A(W)`, then `F ∪ {X}` has the chain `{A(W)} ∪ {X}` and no `2C₂`, and `X ∈ F`. Take for `M` any maximal chain that contains the `A(W)`. ∎ (This also proves the theorem of Keszegh et al.)

**The problem that is left.** Rename the points so that `M = {∅, 1, 12, …, [n]}`. Write `mex W` for the least point not in `W`. Then `F` is a *maximal* family with

> (P) `T ⊊ W` in `F` implies `max T < mex W`,

and it is enough to show that **a maximal family with (P) has at least `2n` members**, that is, `n − 1` members besides the sets `[k]`. (P) is self-dual (complements and the reversed order). No mention of `2C₂` is left.
- **Exact computation** (`scripts/diamond/two_chains_sat.py link N`): the minimum is `2n` for `n = 3, …, 9`. With the reduction this gives `sat*(8, 2C₂) = 16` and `sat*(9, 2C₂) = 18`; we found no published value beyond `n = 7`.
  Limits: the lower bounds are the "UNSAT" of a solver (CaDiCaL; 3 s and 66 s), without a certificate. A second solver with a separately written encoding (`two_chains_sat2.py`, Glucose) agrees for `n = 5, 6, 7, 8` (266 s for `n = 8`); for `n = 9` there is only one solver. `n = 10` was stopped after 18 minutes without an answer. **Session 268:** another route (`two-chains-induction.md`) gives `2n` for `n ≤ 11`, with LRAT proofs accepted by Lean's verified checker, so `sat*(10, 2C₂) = 20` and `sat*(11, 2C₂) = 22`.
- **How much of the hypothesis is needed.** Only "every other set is linked to a member", without (P) inside `F`, is not enough: 3 sets for `n = 5`, 4 for `n = 6` (`weak`). Only the sets `[k−1] ∪ {k+1}` ("shackles", all that Martin and Veldt use) is not enough either: sizes 7, 9, 10, 11 for `n = 4, 5, 6, 7` (`shackle`),
  so their method cannot reach `2n`. The sets `[k] ∪ {x}` and `[k] ∖ {x}` are enough for `n = 4, 5, 6` (`near`).

**Two statements that would each give `2n`; no failure in millions of random families** (`scripts/diamond/two_chains.c`, `n ≤ 7`; not proved):
- *H1.* The positions `1, …, n − 1` can be matched to different members `G ∉ M` with `mex G ≤ i < max G` (that is, `G` incomparable to `[i]`). By Rado's theorem this is the same as: from each `G` one can choose a pair `v ∉ G`, `u ∈ G`, `v < u`, so that the pairs form a connected graph on `[n]`.
- *Width.* For `1 ≤ i ≤ n − 1`, the number of members `G ∉ M` with `mex G ≤ i` is at least `i + w − 1`, where `w` is the largest number of members with `mex G ≤ i < max G` whose parts outside `[i]` are pairwise incomparable. (Tested at the cuts `A(W)`.)

**Proved by hand, tested by the same script, not in Lean.**
- *Lemma (★).* For `1 ≤ e ≤ n − 1` let `α` be the largest `mex G` of the members `G ∋ e + 1` with `[e] ⊄ G`. Then `α = e`, or `[α−1] ∪ {e+1}` is a member, or there are two different members, one with `mex = α` that contains `e + 1`, and one with maximum `e + 1` inside `[α] ∪ {e+1}`. (Proof: the set `[α] ∪ {e+1}` is not a member if `α < e`; it must be linked.) The dual holds too.
- *Induction on `n`, one step short* (session 268 has this step in Lean, for more points than `n`, and says exactly when it falls short: `two-chains-induction.md`). Let `F₀` be the members without `n`, and `𝒰` the sets `U ≠ [n−1]` with `U ∪ {n} ∈ F`. Then `F₀` can be completed to a maximal family with (P) on `[n−1]` by adding at most one set for each `U ∈ 𝒰`, always of the form `U ∩ [s]`. (Go through the `U` by decreasing `mex`, and take an inclusion-maximal `U ∩ [s]` that fits.)
  If one `U` adds nothing, then `|F| ≥ 2(n−1) + 2 = 2n`. It can happen that every `U` adds a set (`n = 5`: `13, 34, 235, 1245` besides the chain; about 0.5 % of random families), and very rarely the same for the dual step (`n = 6`: `4, 13, 35, 236, 1256`; about 1 in 15 000).
  In both examples the completed family is larger than `2(n−1)`, so what is missing is a stronger statement to carry through the induction.

**Refuted.** (a) The graph with the edges `{mex G, max G}` is connected: false in 0.3 % of the cases (`n = 5`: `3, 14, 125, 245`). (b) H1 where `G` may only be matched to its two end positions: false, about 1 in a million for `n = 7` (`34, 136, 1235, 23567, 123457, 124567`).
(c) The step from `i` to `i + 1` in *Width* is local: false from `n = 6`. (d) Some one-point reduction (trace, link or deletion) of a saturated family is saturated and loses two members: false for 1.7 % of the families with `n = 5`. (e) From session 266, for an arbitrary full chain: the members outside it have rank `≥ n − 1`; `#(l < r) ≥` number of cuts.

## Next steps

1. Card #505 asks Pablo what to do with these results. For `V̂` and the forks the natural step is to write to Ivan and Jaffe, or a short arXiv note; both are his decision.
2. **`2C₂`: prove that a maximal family with (P) has `2n` members** (section above). This is the best open step: a short statement with exact data up to `n = 11`. Session 268 (`two-chains-induction.md`) proves in Lean the removal of a point at the ends and the splitting of a family. That gives `2n` for `n ≤ 11` (with checked certificates) and cannot give it for all `n`. Session 269 (`two-chains-rank.md`) has a better conjecture, on the rank of one vector for each member; it would be enough too. Continue from its "Next steps". Idea not tried to the end:
   a minimal set of positions that violates H1, with every edge choice allowed (exchange argument). The certificates for `n ≤ 11` exist since session 268.
   **N poset:** is it `2n`? The pairs only give `n + 1`. Does the same descent work for other posets whose free families have a tree structure?
3. Forks with `k = 3`: is it `2n`? Only families without `∅` are open.
4. Does the descent through frames work for other posets with an isolated point? Ivan and Jaffe ask how the saturated families of `P` and of "`P` and a point" are related.
5. Try to break the span conjecture: 6 points with `n = 6`, 7 points with `n = 5`. A counterexample would also be worth writing down.
