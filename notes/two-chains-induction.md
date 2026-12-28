# `2C₂`: an induction that removes one point (session 268, 2026-12-27)

**Goal, not reached:** a maximal family with (P) on `[n]` has at least `n − 1` members besides the sets `[k]`. With the reduction in `poset-span.md` this gives `sat*(n, 2C₂) = 2n`.
What we have: four theorems in Lean, the values for `n ≤ 11` with checked certificates, two families with `n = 11` that show what the theorems cannot do, a new conjecture that would be enough, and a list of shortcuts that are false.

## Words

(P): `T ⊊ W` in `F` implies `max T < mex W`. `𝒢` = the members of `F` that are not initial segments `[k]`. Two sets are *linked* if one is strictly inside the other and (P) fails for them.
`F` maximal: every set outside `F` is linked to a member. The *dual* of a family: take complements and reverse the order of the points; (P) and maximality survive.
`q` = largest `mex` of a member of `𝒢`; `p₀` = smallest `max`. For a point `z > q`:
- a *free set* is a `Q ⊆ [n] ∖ z`, not initial, not a member, and not linked to a member that misses `z`;
- there is a *loss at `z`* if some member `G ∋ z` has no free set `Q ⊆ G ∖ z` with `max Q ≥ mex G`. (It is enough to look at `Q = (G ∖ z) ∩ [s]`.) The dual gives losses at points `z < p₀`.

## Proved in Lean (`ErdosResearch/TwoChainsRemovable.lean`, no `sorry`, standard axioms; output in `data/two-chains-removable-lean-check.txt`)

1. **`IsMaximal.exists_erase`.** For `z > q`, the members that miss `z` can be completed to a maximal family on `[n] ∖ z` with `|𝒢'| ≤ |𝒢|`, and `|𝒢'| ≤ |𝒢| − 1` if there is a loss at `z`.
   *Idea.* A free set always lies inside some `G ∖ z`, `z ∈ G`. Choose pairwise unlinked free sets greedily, larger sets first. Each chosen set is an initial part of the `G ∖ z` above it, and `G` determines it.
2. **`IsMaximal.exists_removable`.** If `𝒢 ≠ ∅` there are `z > q` and `G ∋ z` in `𝒢` such that `G ∖ z` is initial, or a member, or linked to a member other than `G`.
   *Idea.* Let `A` have `mex A = q` and let `Q` be its part above `q`. If the claim fails, `[q] ∪ (Q ∖ c)` gives a member `W ∋ q` whose part above `q` is a proper non-empty subset of `Q`; exchange a point of it with a point of `Q` outside it, and the new set cannot be covered.
3. **`IsMaximal.exists_split`.** If `{v}` and `[n] ∖ v` are in `𝒢`, the other members lie in `[v−1]` or contain `[v]`, and they form two independent maximal families, on `v − 1` and `n − v` points. By induction `|𝒢| ≥ 2 + (v − 2) + (n − v − 1) = n − 1`.
4. **`IsMaximal.mem_of_noLoss`.** Let `W` be the lexicographically least member of `𝒢` (at the first point where another member differs from `W`, the other one has the point). If there is no loss at any `z > q`, then `W` contains no point above `q` or all of them.
   *Idea.* `W` misses the point 1. Take `z ∈ W`, `z > q`, `y ∉ W`, and a free set `Q ⊆ W ∖ z` with `max Q = t`. The set `(W ∖ z) ∪ {y} ∪ (t, z)` cannot be covered from above: a member above it that contains `z` contains `W`, and one that misses `z` contains `[z−1]`, so its `mex` is `z > q`.
   So a member `K` lies below it, and since `W` is least, `K` agrees with `W` below `y` and contains `y`. If `y > z` this contradicts `z ∈ W ∖ K`. If `y` is the last missing point before `z` and `y > q`, a free set for `K` at `y` lies inside `W`, which misses `y`: contradiction.

**So a counterexample with the least `n` has no loss at any `z > q`, none at any `z < p₀`, and does not split.** For `n ≤ 10` no family has these three properties (next section). For `n = 11` some do, so these theorems alone cannot prove the conjecture.

## Consequence: `sat*(n, 2C₂) = 2n` for `n ≤ 11`, with checked certificates

Let `N(n)` be the statement "no maximal family on `[n]` is without a loss at both ends", and `N'(n)` the same for families with at most `n − 2` members in `𝒢`. A family with `|𝒢| ≤ n − 2` and a loss at one end gives, by theorem 1 (or its dual), one on `n − 1` points with `|𝒢'| ≤ n − 3`. So `N'(3), …, N'(n)` give `|𝒢| ≥ n − 1`
(start: `n = 2`, where `𝒢 = {2}`). `N(n)` needs no counting and is much easier for a SAT solver than the search for a small family: `n = 10` takes seconds, while the direct search was stopped after 18 minutes.
- For `N(3), …, N(10)` and `N'(11)` CaDiCaL says UNSAT and gives an LRAT proof, and **the verified checker in Lean's standard library accepts all nine** (`scripts/diamond/lrat_check.lean`; two controls, a wrong proof and a changed clause, are rejected). Published values stop at `n = 7`; for 16, 18, 20, 22 (`n = 8, …, 11`) we found no source (search of session 267, 2026-12-26).
- *What is still trusted:* the Python program that writes the formula (`cnf N FILE [M]`), the parser, the Lean compiler, two short hand arguments (duality, and that initial parts `Q` are enough), and the published upper bound `2n`. The proofs are not in the repository (23 MB for `n = 10`, 154 MB for `n = 11`); making and checking them again takes about three minutes up to `n = 10` and five more for `n = 11`.

## Two families with `n = 11`: ends and splitting are not enough

(A) `3, 2.4.5.6, 1.2.3.6.7, 5.6.7, 1.4.5.6.8, 1.2.3.4.5.7.8, 4.5.6.9, 1.2.3.4.6.8.9, 5.7.8.9, 1.2.3.4.5.7.9.10, 1.2.3.5.7.9.11, 1.2.3.4.5.6.7.8.10.11, 1.2.3.4.6.9.10.11, 1.2.4.5.7.9.10.11, 1.2.3.4.5.8.9.10.11, 1.2.3.5.6.8.9.10.11, 1.2.3.4.7.8.9.10.11, 1.2.4.6.7.8.9.10.11`

(B) `3, 1.4, 1.2.3.5, 4.6, 6.7, 1.2.3.4.5.6.8, 2.4.5.7.8, 4.5.8.9, 6.8.9, 1.2.3.6.9.10, 1.2.3.4.5.6.7.9.11, 1.2.3.4.5.6.7.8.10.11, 1.2.5.6.9.10.11, 1.2.3.4.5.7.9.10.11, 1.2.3.4.7.8.9.10.11, 1.2.5.7.8.9.10.11`

18 and 16 members (far more than 10, so they say nothing against the conjecture), both maximal with `q = 9`, no loss at the points 10, 11 or, dually, 1, 2; they do not split. Each checked twice: `check 11 …`, and a separate short program written from the definitions, with all subsets `Q` and not only initial parts.
In (B) every point up to `q` is the `mex` of a member and every point from `p₀` on is a `max`. At the points that are never a `mex` (10, 11) or never a `max` (1, 2) not even the best completion is smaller, if all members on the kept side are kept (6 members go, 6 sets come).

## The way out: remove any point

For **any** `z ∈ [n]` keep the members without `z` that are not initial segments of `[n] ∖ z`. They still satisfy (P), because `max` stays and `mex` can only grow. Complete them with as few sets as possible to a maximal family on `[n] ∖ z`, and call `|𝒢| − |𝒢'|` the *gain* at `z`.

| `z` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| gain in (A) | 6 | 6 | 6 | 5 | 7 | 8 | 6 | 3 | 6 | 0 | 2 |
| gain in (B) | 3 | 3 | 2 | 4 | 4 | 5 | 0 | 4 | 4 | 0 | 0 |

**Conjecture (gain).** If `𝒢 ≠ ∅`, the gain is positive for some `z`. This gives `|𝒢| ≥ n − 1` by induction.
- Tested on 9275 random families with `n = 4, …, 8` (`anypoint`); on *all* families with `|𝒢| ≤ n` for `n = 5, 6` (119 and 1174) and 500 of them for `n = 7, 8` (`anysmall`); and on the four special families of this note. Always a positive gain somewhere.
- **The gain can be negative**, so not every `z` is good: `n = 7`, `24 45 1346 12356 17 47 23567`, `z = 2`, gain `−1`. None of the 47 950 points of the random test showed this; the families of least size did.
- Limits: the least completion is computed by a SAT solver, one program. Not proved.

## Structure of the least member (no loss at the ends)

Proved by hand, not in Lean. `W` is as in 4, `W*` its dual (at the last point where another member differs from `W*`, `W*` has the point), `v = min W`.
- A set below `W` in this order can only be covered from above, because a member inside it would also be below `W`. Dually, a set beyond `W*` can only be covered from below.
- Either `W = W* = [v, n]`, or `v ∉ W*`, `(v, n] ⊆ W*`. (The set `(v, n]` is below `W`, so a member contains it, hence `W* ⊇ (v, n]`. If `v ∈ W*` then `W ⊆ [v, n] ⊆ W*`, and `W ≠ W*` would contradict (P).)
- If `W ⊇ (q, n]`: for `z > q` and a non-empty set `A` of points missing from `W`, the set `(W ∖ z) ∪ A` is not covered from above (same argument as in 4), so a member that misses `z` and meets `A` lies below it.

*Tested, not proved:* `W` has no point above `q` if there is also no dual loss at the point 1 (SAT, `n = 8, 9`; without the dual condition it is false from `n = 8` on). The minimal contradictions are long for `36789` and `35789`. Not worth more time now, because the end of that road (the family splits) is false.

## Evidence (`scripts/diamond/two_chains_induction.py`; output in the same data file)

- No maximal family satisfies the strict condition of theorem 2 at all points `z > q` (`privacy N top`: UNSAT for `n = 5, …, 8`), as the theorem says. Only at `z = n`, or only at the largest point that is never a `mex`: possible, so the freedom in the choice of `z` is needed.
- There is a loss at one of the two ends for all maximal families with `n ≤ 10` (`noloss N ends`). **This is false for `n = 11`**, see above: small cases mislead here.
- Theorem 4 was found by this test first: `lexnoloss`, 0 failures in the 4 families with `n = 7`, 500 with `n = 8` and 100 with `n = 9`.
- Points `z < q` that are never a `mex` (`remove`, and a larger scratch run with 1053 such points, `n = 5, 6, 7`): never more added sets than removed members, and fewer in all but one case. There a free set need not lie inside some `G ∖ z` (false for about one point in ten), but it was always comparable with one.

## Refuted (do not test again)

- *One end is always enough:* no loss at any `z > q` for `n = 7`, `34 2356 12357 123467 13567 124567`, and for `n = 8`, `24 35 123467 2368 1234578 134678 125678 145678`. In the first one the size does fall at `z = 7`, but with a different completion.
- *There is always a loss at one of the two ends, or the family splits:* false for `n = 11`, families (A) and (B).
- *Some point that is never a `mex` or never a `max` gives a loss (even with the best completion):* false for `n = 11`, family (B).
- *There is always a loss at one of the two ends:* also false for a simple reason, `n = 15` (`sum15`): glue the dual of the 7-point family above, the point 8, and the 7-point family. 14 members, maximality checked over all `2¹⁵` sets.
- *Removing a point never makes the least completion larger:* false for `n = 7`, see "The way out".
- *Pairs `A ⊆ B` instead of single members need `n − 1` pairs too:* false for `n = 5` (`∅/3, 2/1235, 1245/12345`).
- *Without losses at `1` and `n` the members span modulo `1`:* false for `n = 6` (`3 24 45 146 12356`).
- *Counting when no member contains `n` and misses `1`:* let `E` be the points of `(1, n)` that are neither the `max` of a member missing `1` and `n` nor the `mex` of a member containing both. At least `|E|` members contain `1` and miss `n`: false for `n = 6` (`23 134 35 12346 12456`).

## Next steps

**Superseded (sessions 269, 270):** continue with `two-chains-cut.md` (cutting in two; it generalises the removal of an end point) and `two-chains-rank.md`. It is linear, needs no "least completion", and is checked on every maximal family for `n ≤ 6`. The list below is kept for reference.

1. **The conjecture on the gain.** First try to break it: ask a solver for a family where the greedy completion gains nothing at any point, for `n = 6, …, 11` (the gain itself is a minimum, so it needs a loop: propose a family, compute its gains, exclude it with the completion that gains). Glue and dualise the known examples too.
2. If it survives, find a rule for the choice of `z`. Theorem 1 is the case `z > q`; its proof needs "a free set lies inside some `G ∖ z`", which is false for other `z`.
3. Which `z` gives the gain? In (A) and (B) most points in the middle do, and the two last points do not (except 11 in (A), by 2).
