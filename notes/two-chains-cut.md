# `2C₂`: cut the ground set in two (session 270, 2026-12-27/28)

**Session 271: the published bound is now improved without any conjecture**, by another method: `sat*(n, 2C₂) ≥ (50n + 14)/33`, in Lean. See `two-chains-bound.md` and continue there. "Three points" below (`5n/3 − O(1)`) would still be better.

**Not proved: the cut conjecture below.** If it is true, `sat*(n, 2C₂) = 2n` for every `n`. Proved in Lean: that it is enough, the completion lemma behind it, two cases (one crossing member; all members cross), and the case `k = 3` of a weaker form.
At the end of session 270 it was the best open step: it is an induction with two smaller families, both halves are in Lean, and it holds on the families that killed the earlier conjectures.

## Words

As in `two-chains-induction.md`: `F` is a maximal family with (P) `T ⊊ W ⇒ max T < mex W` on `[n]`, `𝒢` its members that are not initial segments. Wanted: `|𝒢| ≥ n − 1`. Two sets are *linked* if one is strictly inside the other and (P) fails for them.

Cut after the point `c`, `1 ≤ c < n`: `S₁ = [c]`, `S₂ = (c, n]`. A member `G ∈ 𝒢` *crosses* if `mex G ≤ c < max G`. The others lie in `S₁` or contain `S₁`. Two crossing members are never nested. Let `s` be the number of crossing members.

- **Above the cut.** The members `T ⊇ S₁` give the *old sets* `T ∖ S₁`. They are part of a maximal family on `S₂`; let `ν⁺` be the **least** possible number of *new* sets.
- **Below the cut.** The members inside `S₁` are the old sets, and `ν⁻` is the least number of new sets that complete them on `S₁`.
- **The procedure** gives a completion, not always a least one: start with all the `G ∩ S₂`, `G` crossing; if a set `H` lies in a set `K` and is linked to it, replace `K` by `K ∪ [max H]`; delete initial segments and duplicates. Below the cut: the same for the dual family. So `ν⁻, ν⁺ ≤ s`.

## The conjecture

> **Conjecture (cut).** If `𝒢 ≠ ∅`, some cut has `ν⁻ + ν⁺ ≤ s − 1`.

Then the two smaller families have together at most `|𝒢| − 1` members, and by induction `|𝒢| ≥ 1 + (c − 1) + (n − c − 1) = n − 1`.
Write `e(c) = s − 1 − ν⁻ − ν⁺`; a cut with `e(c) ≥ 0` is *good*. For the first and the last cut this is the old "loss at one end".

**"Least" matters.** With the numbers that the procedure gives, the conjecture is false for `n = 11` (families C1, C2 below). Some "refutations" made with the procedure alone turned out to be wrong when repeated with least numbers; they are not in the list below. Always test with least numbers.

## In Lean (`ErdosResearch/TwoChainsCut.lean`, no `sorry`, standard axioms; output in `data/two-chains-cut-check.txt`)

1. **`card_le_of_cut`.** The conjecture (in the form "two maximal families with together fewer members") gives `|S| ≤ |𝒢| + 1`.
2. **`IsMaximal.exists_aboveCut`, `IsMaximal.exists_belowCut`, `card_core_cut_le`.** For any cut: a completion above, where each new set contains `G ∩ S₂` for its own crossing member `G`; a completion below, where each new set lies in its own crossing member; and the count `|𝒢₁| + |𝒢₂| + s ≤ |𝒢| + (number of new sets)`.
   *Proof.* Choose unlinked free sets, small ones first. If two chosen sets `N, N'` contain the same `G ∩ S₂` and `mex N ≤ mex N'`, look at `Z = (c, mex N) ∪ (G ∩ S₂)`, which lies in both. Either `Z = N`, and then `N` is linked to `N'`; or `Z` would have been chosen before `N`. Below the cut: large sets first, and `Z = G ∩ [max N]`. ∎
3. **`IsMaximal.exists_cut_of_unique`.** If exactly one member crosses, `ν⁻ = ν⁺ = 0`, so the cut is good.
   *Proof.* `(S₁ ∖ c) ∪ (c, m]` must be linked to the crossing member `G`; this shows that `G ∩ S₂` is an initial segment of `S₂`. In the same way for `G ∩ S₁`. ∎ And some member always crosses (`exists_crossing`).
4. **`IsMaximal.card_le_of_common_cut`.** If *all* members of `𝒢` cross one cut (the same as: largest `mex` < smallest `max`), then `|𝒢| ≥ n − 1`. No induction.
   *Proof.* Rows `i ∈ S₁`, columns `j ∈ S₂`. The set `(S₁ ∖ i) ∪ {j}` is a member or linked to one, so there is a member `G` with `G ∩ S₁ = S₁ ∖ i`, `j ∈ G` (a *row member* of `i`), or one with `G ∩ S₂ = {j}`, `i ∉ G` (a *column member* of `j`).
   Every row but `i = c` and every column but `j = c + 1` has a member (look at `S₁ ∖ i` and at `S₁ ∪ {j}`), and one of these two has one too. So there are at least `n − 1` rows and columns with a member. A member can serve one row and one column.
   If all members of row `i` are also column members, and all members of column `j` are also row members, then `(S₁ ∖ i) ∪ {j}` itself is a member; and if there are such an `i` and such a `j`, then row `c` and column `c + 1` both have members, `n` in total. Choosing with care, at most one member is counted twice. ∎
5. **`IsMaximal.exists_two_meetsTwo`.** (Partition), below, for `k ≥ 3` classes gives at least *two* members that meet two classes. This is the full statement for `k = 3`. *Proof:* below.

## By hand, not in Lean

- **The crossing members as edges.** Take completions as in theorem 2 (the procedure gives such ones). A new set `N` below is *next to* the crossing member `G` if `N ⊆ G ∩ S₁` and `mex G < max N`; a new set `N` above if `G ∩ S₂ ⊆ N` and `mex N < max (G ∩ S₂)`. Each `G` is next to at most one new set on each side (proof of 2 above), each new set to at least one `G`.
  So the crossing members are the edges of a graph on the new sets: full edges, half edges, loose edges. Hence for these completions `s − 1 − #new = #loose − 1 + Σ (edges − vertices)` over the components, and a component counts `−1` exactly if it is a tree without half edges. **So such a cut is bad only if there are at least as many pure trees as loose edges and extra edges together.** (Checked for the procedure on all families for `n ≤ 6`, least size for `n = 7`.)
- **Products.** Let `P ⊊ S₁` be initial, or not linked to any member inside `S₁` and not a member; let `Y ⊆ S₂`, `Y ≠ ∅`, be the same above the cut. Then `P ∪ Y` is a crossing member, or lies in one, or contains one. For fixed `P` the sets `Y` of the first and of the second kind never meet, because crossing members are not nested. This gives a monotone table with the crossing members as corners; case 4 is the table with single points.
  *A trap:* if `N` is a new set below and `G ⊇ N ∪ Y`, then `G` need not be next to `N`: it can contain `[max N]`. This is why the argument of case 4 does not work for every cut.
- **A weaker form of the rank and priority conjectures.** For a partition of `[n]` in `k` classes say that `G` meets a class if `{mex G} ∪ {u ∈ G : u > mex G}` does.
  > **(Partition)** For every partition in `k` classes, at least `k − 1` members meet two or more classes.

  By the theorems of Rado and Lovász this is *equivalent* to: one can choose for each member one edge `{mex G, u}`, `u ∈ G`, `u > mex G`, so that the edges connect `[n]`. So it follows from each of the two conjectures in `two-chains-rank.md`. `k = n` gives `|𝒢| ≥ n − 1`; `k = 2` is `const_of_first_least`.
  For intervals as classes it says: for every set `C` of cuts at least `|C|` members cross a cut of `C`; by Hall's theorem, then, each cut has its own crossing member.
- **`k = 3` is true** (in Lean, number 5 above). *Proof.* Suppose only one member `G` meets two classes. Call `X` *free* if `p = mex X < max X`, no class of a point of `X` after `p` occurs in `[p]`, and for every `h ∉ X` with `h < max X` the points of `X` after `h` are not all in the class of `h`. A free `X` is `G` or linked to `G`.
  Let `A ∋ 1` be a class, `q + 1` the least point outside `A`, `B` its class, `c` the least point of the third class. `[q−1] ∪ {q+1}` is free, so `q ∉ G` and `q + 1 ∈ G`. `[q] ∪ {c}` is free too, but it contains `q` and misses `q + 1`: contradiction. ∎

## Evidence (`scripts/diamond/two_chains_cut.py`; output in the same data file)

The script uses the procedure first (an upper bound for the number of new sets), and a solver for the least number only if the procedure shows no good cut.

- **A good cut exists in every maximal family with `n ≤ 6`** (16, 265, 26 616 families for `n = 4, 5, 6`), in all 3145 of least size with `n = 7`, in 3000 of least size for `n = 8` and 800 for `n = 9` (scratch runs; 600 with the script), in random families, and in 300 families with `n = 9` without a loss at the points above `q`.
- **The families that killed the earlier conjectures have good cuts, in the middle:** (A) `e ≥ −1 −1 2 3 6 7 4 5 1 0`, (B) `e = −1 0 3 3 4 4 3 3 0 −1`, the 7-point family `−1 0 0 −1 −1 −1`, the glued 15-point family (6 good cuts of 14).
- **200 more families with `n = 11` without a loss at either end** (mode `noloss 11 200 3 ends`): 198 have a good cut already with the procedure, the other two with least completions: `e = −1 −1 0 0 0 0 0 0 −1 −1` for both. They have 10 members, the least size:
  (C1) `3, 1.5.6, 7, 2.4.5.6.8, 5.6.9, 1.2.3.5.9.10, 1.2.3.4.5.8.9.11, 1.2.3.4.5.6.7.8.10.11, 1.2.4.5.8.9.10.11, 1.2.3.4.6.8.9.10.11`; (C2) the same with `2.5.6, 1.4.5.6.8, 1.2.3.4.5.8.9.10, 1.2.3.5.9.11` for the 2nd, 4th, 6th and 7th.
- A descent that exchanges members to make the number of good cuts small never went below two good cuts by the procedure (`n = 7, 8, 9`; 0.66 million steps).
- The families completed by the procedure were checked against the definitions: 1108 for `n ≤ 5` and 2875 for `n = 6`, all maximal with (P).
- **(Partition):** a SAT solver finds no maximal family that violates it, for *all* partitions with `n ≤ 7` and for all sets of cuts with `n ≤ 9`; for `n = 10` up to four cuts. (The search covers all maximal families, not a sample, but it is the word of one solver.)

## Refuted (do not test again)

Those marked (least) were checked with least completions.

- *(P) is not needed, only that every set is a member or linked to one:* false for `n = 5` (`3, 235, 1245`), so (P) must be used for the members themselves.
- *Fixed shares:* each member divides the weight 1 among the cuts it crosses, by a rule that depends only on the member, and each cut gets at least 1. Impossible for `n = 4` (linear program). So the choice "one member for each cut" must depend on the family.
- *Counting each member alone:* "some cut has more members that are lost on both sides than members that survive on both sides". False for 6 families with `n = 6` (first: `34, 1235, 6, 237, 1357, 12457`). One has to count that two members can give the same new set.
- *Every cut has `ν⁻ + ν⁺ ≤ s`* (least): false for `n = 8`, `c = 4`: `135, 2358, 34, 36, 357, 1245678, 123478` has `s = 5` and needs three new sets on each side. It holds for all families with `n ≤ 6`.
- *The cut after `q` (largest `mex`) or the cut before `p₀` (smallest `max`) is always good* (least): true in all tests for `n ≤ 9` and for (A), (B); false for (C1), (C2).
- *No loss at `n` only if `q = n − 2`* (least): false for `n = 6` (`q = n − 3`).
- *Other means instead of the weighted average in the rank conjecture* (by Borsuk–Ulam any continuous odd mean would do): the mean of the greatest and the least value fails for `n = 7` (`3, 15, 45, 1236, 12347, 12467, 2567`). "As many greater as smaller values" had no failure for `n ≤ 7`, but it is not continuous, so it does not give the bound.

## A smaller goal: a better bound without a conjecture

Let `f(n)` be the least `|𝒢|`; `sat*(n, 2C₂) = n + 1 + f(n)`, `f(n) = n − 1` for `n ≤ 11`, and the published bound is `f(n) ≥ (n − 1)/2`. If `e(c) ≥ −K` at a cut with `c = n − m`, then `f(n) ≥ f(n − m) + f(m) + 1 − K`. For every `m ≤ 11` with `m − K > m/2` this beats the published bound for large `n`. The first case:

> **(Three points)** `e(n − 3) ≥ −1` for every maximal family. It would give `f(n) ≥ f(n − 3) + 2`, so `sat*(n, 2C₂) ≥ 5n/3 − O(1)`.

Tests, always with least completions (mode `last`): for all families with `n = 5, 6`, `e(n − 3)` is never negative; a descent that exchanges members to make `e(n − 3)` small found no value below `−1` for `n = 7, 8, 9, 10, 11` (about 0.17, 0.11, 0.21, 0.05 and 0.06 million steps). With the procedure alone the value `−2` does appear (`n = 9`), so a proof has to choose the completion well, not only use theorem 2.
Not proved. The descents for `n = 10, 11` were short, and of the families with `n = 11` and 10 members only C1 and C2 were looked at (`e(8) = 0` for both).
The same for two points, `e(n − 2) ≥ −1`: no failure (all families with `n = 6`; descents for `n = 8, 9`), but it would only give `f(n) ≥ f(n − 2) + 1`, the published slope.

**What to show.** On three points the sets that are not initial are `2, 3, 13, 23`, the linked pairs are `2–23, 3–13, 3–23`, so every maximal family has exactly two members (`{2,3}`, `{2,13}` or `{13,23}`). Hence `ν⁺ = 2 − o`, where `o ≤ 2` is the number of old sets above, and (Three points) says
`ν⁻ ≤ s + o − 2`. For `o = 2` this is theorem 2. For `o < 2` one needs a completion below with `2 − o` crossing members that have no new set.
The same with two points: `ν⁺ = 1 − o`, and for `o = 0` one crossing member without a new set is needed.

*A first step (by hand, two points, `o = 0`, so `c = n − 2`).* Some crossing member contains `n`: `{n}` is a member or lies in a member linked to it. Among these take `K` with the largest `p = mex K`; `p ≤ c`. By this choice and `o = 0`, `[p] ∪ {n}` is not a member and lies in no member linked to it. So it contains a linked member `K₂`, and `n ∈ K₂`.
If `p ∉ K₂`, then `K₂ ⊆ [p−1] ∪ {n} ⊆ K`, and crossing members are not nested, so `K = K₂ = [p−1] ∪ {n}`. A new set next to `K` would lie in `[p−1]` and have its maximum above `p`: impossible, so `K` is the member we want.
**Open: the case `p ∈ K₂`.** Then `K` and `K₂` can both have a new set, and the completion has to be changed. For three points do this for `n − 1` and for `n`.
(Checked on all families with `n ≤ 6`: the formulas for `ν⁺` and this step. For `n = 6`, `o = 0` in 24 265 families, and 6758 of them are in the open case.)

## Next steps

0. **(Three points)**, above: small, and a result by itself. Start with the open case for two points. Also try to break it for `n = 11, 12` on families of least size, always with least completions.
1. **Prove that not all cuts are bad.** In a family with `n − 2` members and least `n`, every cut has `e(c) ≤ −1`, and the first and the last cut have no loose edge. Start from the cut where the first loose edge appears, and use the products there.
   A bad cut has a pure tree; if there are several, their new sets are nested like an onion around the cut (below: each contains `[max]` of the next; above: the reverse). Moving the cut into the onion should remove layers. Make this precise.
2. Or join case 4 and the induction: rows below `p₀`, columns above `q`, and a smaller family on `[p₀, q]`. In a family with `q ≥ p₀` there are at least `p₀ − 2` row members and `n − q − 1` column members (same proof).
3. **To break it:** families without a loss at the ends for `n = 11, 12` (mode `noloss`), and families with several layers in the sense of step 1; an onion with three layers needs at least 12 points, so the tests up to `n = 9` do not see it.
4. (Partition) for `k = 4` by hand: the free sets of `k = 3` are not enough, because members inside one class can be linked to them (`235, 1245` with the classes `{1,3}, {2}, {4}, {5}`).
