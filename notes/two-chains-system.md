# `2C₂`: systems, a self-contained form of the conjecture (session 272, 2026-12-28)

**Session 273: continue in `two-chains-mixed.md`** (bound `(5n + 1)/3`, and a local statement that gives `2n`).

**No new bound in this file.** New here: a cleaner statement that implies `sat*(n, 2C₂) = 2n` and that is closed under taking out points at the ends, so induction on `n` makes sense for it. In Lean: the frame of that induction. By hand: strong conditions on a smallest counterexample.

Words as in `two-chains-bound.md`: `𝒢` is the set of members that are not initial segments, in a maximal family with (P); wanted is `|𝒢| ≥ n − 1`. `mex X` is the least missing point.

## The statement

A **system** on `[N]` is a pair `(𝒰, 𝒟)` of families of sets that are not initial segments, with

1. `D ∈ 𝒟`, `U ∈ 𝒰`, `D ⊊ U` ⇒ `max D < mex U`;
2. every `X` that is not initial is *blocked*: `X ⊆ U` with `mex U < max X` for some `U ∈ 𝒰`, or `X ⊇ D` with `max D > mex X` for some `D ∈ 𝒟`.

> **Conjecture (systems).** `|𝒰 ∪ 𝒟| ≥ N − 1`.

`(𝒢, 𝒢)` is a system, so this gives `sat*(n, 2C₂) = 2n`. Members of `𝒰` only have to respect members of `𝒟`, not each other; that is what is lost when a point is taken out of a family, and why families alone gave no induction.
Checked by SAT solver (its word, no certificates): no system with `N − 2` sets for `N ≤ 8` directly, and for `N ≤ 11` by induction (see "Is there a proof with these rules alone?").

**Window form** (it led to the systems). For `1 ≤ m < M ≤ n` at least `M − m` members `G` satisfy: `m ≤ mex G` and the first point of `G` after `mex G` is `≤ M`; or `max G ≤ M` and the last missing point below `max G` is `≥ m`. The window `(1, n)` is the whole conjecture. No maximal family with `n ≤ 9` violates it (all windows, SAT; `n = 9` was a scratch run). It follows from the conjecture for systems on `[m, M]`.

## Proved

**In Lean** (`ErdosResearch/TwoChainsSystem.lean`, no `sorry`, standard axioms; output in `data/two-chains-system-check.txt`):

- `IsMaximal.isSystem`, `IsMaximal.two_mul_le_of_bound`: the conjecture for systems gives `2n`.
- `IsSystem.erase_last`: look only at the sets `X` without `N`; the traces `U ∖ N` and the `D ∌ N` form a system on `[N − 1]`.
- `IsSystem.erase_second`: the same for the point `N − 1`, unless `[N] ∖ {N − 1} ∈ 𝒰`.
- `IsSystem.erase`: the general condition. `card_lt_of_lost`: when a removal makes the family smaller. `IsSystem.erase_up`: when a member is superfluous.

**By hand:** `|𝒰 ∪ 𝒟| ≥ N − max(d, 1)`, where `d` is the dimension of the space of the `λ` with `λ([N]) = 0` and `λ(E) = 0` for all `E ∈ 𝒰 ∪ 𝒟`. So **the conjecture holds if `d ≤ 1`** (in Lean since session 274: `IsSystem.le_card_of_finrank`, `two-chains-neutral.md`). (This is one more than the rank gives, `N − 1 − d`, "Linear algebra" in `two-chains-bound.md`.)
*Proof for `d ≥ 1`.* Take `λ ≠ 0` with support `S`, `A = {λ > 0}`, `B = {λ < 0}`, `R = [N] ∖ S`. A member that meets `S` without containing it has points of `A` and of `B` inside and outside, so it is not comparable with any `X` that contains `A` and is disjoint from `B`.
Suppose some `μ` on `R` has `μ(R ∖ U) > 0` for all `U ⊇ S` in `𝒰 ∪ 𝒟` and `μ(D) < 0` for all `D` in `𝒰 ∪ 𝒟` disjoint from `S`. Then `X = A ∪ {μ > 0}` is comparable with no member. Replace `λ` by `−λ` if `X` is initial; now `X` contradicts 2.
So there is no such `μ`, and by Gordan's theorem `Σ pᵢ ([N] ∖ Uᵢ) = Σ qⱼ Dⱼ` on `R` with `p, q ≥ 0` not all 0. Both sides vanish on `S`, so this is a linear relation between the members and `[N]`: `|𝒰 ∪ 𝒟| + 1 ≥ (N − d) + 1`. ∎
`d` is not always `≤ 1`: among the systems with exactly `N − 1` sets `d = 2` occurs from `N = 5` and `d = 3` from `N = 7`.

## A smallest counterexample

Let `N` be least and `|𝒰 ∪ 𝒟| ≤ N − 2`. Each removal below gives a system on fewer points, so **taking out one point loses no member, and two points at most one**. Duality (complements in reversed order, `𝒰 ↔ 𝒟`) turns "`X` without `N`, `N − 1`" into "`X` with `1`, `2`". Let `q ∈ {N − 1, N}` and `y ∈ {1, 2}`. Then:

- **(a)** `D ∈ 𝒟`, `q ∈ D` ⇒ `D ∈ 𝒰`. Dually `U ∈ 𝒰`, `y ∉ U` ⇒ `U ∈ 𝒟`. Call the sets in `𝒰 ∩ 𝒟` *full*. No member becomes an initial segment when `q` or `y` is taken out; so `{2, …, k}`, `{1, 3, …, k}`, `[k] ∪ {N}` and `[k] ∪ {N − 1}` are not members (for the `k` for which they are not initial).
- **(R)** Let `J ∈ 𝒰`, and `q ∈ J` or `J ∉ 𝒟`. No other `V ∈ 𝒰` has `V ⊇ J ∖ q` and its least missing point `≠ q` before the second run of `J ∖ q`. (Else `J` is superfluous after the removal.) Dually **(L)**.
- **(E)** For each pair `y, q` at most one member contains `q` and not `y`.

**Lemma.** No full set contains exactly one of `1, 2` and exactly one of `N − 1, N`. More precisely, if `V` is full, `V ∩ {1, 2} = {y}` and some `t ∈ {N − 1, N}` is not in `V`, then `max V ≤ N − 2`.
*Proof.* `X = (V ∖ y) ∪ {t}`. If `D ⊆ X` blocks it from below and `t ∉ D`, then `D ⊊ V`, so `mex X < max D < mex V ≤ 2`, impossible. If `t ∈ D`, then `D` is full by (a), `D ∖ t ⊆ V`, `D` misses 1 and 2, and `mex V ≤ 2`: excluded by (R).
So `U ⊇ X` with `mex U < max X`. If `y ∈ U`, then `V ⊊ U`, so `max V < mex U < t`. If `y ∉ U`, then `U` is full, `V ⊆ U ∪ y`, and (L) gives a point `m ∉ U` with `max V < m < max U`. In both cases `max V ≤ N − 2`. ∎

**Consequence.** Let `M` be the members that miss 1 or 2 and contain `N − 1` or `N`. By the lemma each set in `M` misses both 1 and 2 or contains both `N − 1` and `N`; by (E) the two kinds do not occur together, except as one set of both kinds. Duality exchanges the kinds, so we may assume that **no member contains exactly one of `1, 2` and a point of `{N − 1, N}`**. Then:

- some `V ∈ 𝒰` contains 2 and not 1 (look at `X = {2}`); every `V ∈ 𝒰` that contains exactly one of `1, 2` is full and has `max V ≤ N − 3` (the lemma with `t = N − 1`);
- take such a `V` with the greatest `max V`, let `y ∈ V`, `y'` be the other one, and exchange them: `X = (V ∖ y) ∪ y'` is blocked from below, by some `D ∋ y'` with `D ∖ y' ⊆ V` and `max D <` the last missing point below `max V` (this is (L) for `V`).

For `6 ≤ N ≤ 8` one of the two test sets `(V ∖ y) ∪ {N − 1}`, `(V ∖ y) ∪ y'` always gives a contradiction (solver, mode `extremal`). **For `N = 9` they are not enough** (`V = 146, 246, 1346, 2346`), and also not together with all `V ∪ z`, `(V ∖ y) ∪ z`.

## Is there a proof with these rules alone?

Not in this form. "No system satisfies (a), (R), (L), (E)", without counting members, is true for `N = 5, …, 9` and **false for `N = 10`** (mode `local`; the solver found a system with 15 sets; that is no counterexample to the conjecture, which only needs 9). So a proof must count, or use more.

- **With counting, `N = 10` closes.** No system on `[10]` with at most `N − 2 = 8` sets satisfies the rules (mode `count`, 14 s; it uses that one of the two dual cases of the "Consequence" is enough). With the smaller `N` this gives the conjecture for `N = 10`. The same for `N = 11` and 9 sets (132 s; here the dual case is really used, so this one also depends on the hand proof of the lemma). So the conjecture holds for `N ≤ 11`, on the word of the solver. That gives no new value of `sat*`: `n ≤ 11` was known, with certificates (`two-chains-induction.md`). `N = 12` and 10 sets (session 274): UNSAT, 3 043 s, one solver, no certificate, so the conjecture holds for `N ≤ 12` and `sat*(12, 2C₂) = 24` with the same caveats.
- **At `N − 1` sets the rules are not enough:** for `N = 10` there is a system with 9 sets in which no rule shows a loss. So the rules do not show that a system with exactly `N − 1` sets loses a set under some removal, which is true in all the cases we looked at (below).
- **Longer removals at the ends do not help with that.** One may also look only at the `X ⊇ [i]`, or the `X ∌ j, …, N`; with `k` points at most `k − 1` members are lost. With all of these for `k ≤ 5` there are still systems for `N = 10` (one has 9 sets) and `N = 11` (scratch run).
- **Taking "superfluous" exactly does.** (R) and (L) look at one other member at a time. In this system on `[10]` with 9 sets all rules hold, also the longer removals:
  in `𝒰 ∩ 𝒟`: `4`, `235`, `36`, `1357`, `{3, 8, 10}`, `1234789`, `[10] ∖ {3, 4}`; only in `𝒟`: `358`; only in `𝒰`: `[10] ∖ {8}`.
  Without the point 10 the trace `{3, 8}` is superfluous, but only because of two members together: `1234789` blocks `{8}` and `{3, 8}`, and `36` blocks `{3}`. (Checked by a separate brute-force program.)
  Mode `refine` adds such cases step by step: every system on `[10]` with at most 9 sets loses a set under some removal of 1, 2, `N − 1`, `N` (31 rounds, 76 s). For `N = 11` and 9 sets this mode gave no answer in 10 minutes. Without a limit on the number of sets, `N = 10` was still open after 400 rounds.

Mode `exact` lets every point be taken out, with the validity checked set by set: then some valid removal of one point loses a member in every system with `N ≤ 7` (checked again for `N = 8, 9` with a scratch version). For the systems with exactly `N − 1` sets the points `1, 2, N − 1, N` were enough (all families for `N = 4, 5, 6`, with one choice of `𝒰, 𝒟` for each; 400 for `N = 7`; scratch run).

## Mistakes and refuted ideas (do not repeat)

- **"A point inside can be taken out if no `U ∈ 𝒰` has `mex U = t`, `t + 1 ∈ U`": false.** `X = {1, 3, 5}`, `t = 2`, `D = {3}`: `D` blocks `X`, but not after 2 is gone. For half of the session the rules were used for all points; the runs with them (no system for `N = 10, 11` even without counting; a similar claim for the weaker bound `2(N − 1)/3`) are **worthless**. The error was found when the lemma was written in Lean. Hypothesis `h1` of `IsSystem.erase` is the missing condition.
- For a window `(m, M)`, counting only the members that can be linked to a set with `mex = m`, `max = M`: false (`n = 4`: `3, 24, 14`, window `(1, 3)`).
- "Systems with `N − 1` sets have `d ≤ 1`": false (`N = 5`).

## Next steps

0. **Session 275 (`two-chains-split.md`, "Taking out any point"):** a point inside can be taken out without the condition `h1`, if the points below `t` are added to the `D ∋ t` (`IsSystem.erase_push`). With it no example is left in which the induction stops. Start there.
1. A proof that uses the rules **and** the number of sets `N − 2`: for `N ≤ 12` nothing else is needed. `count 12 10` is UNSAT (session 274). If mode `count` finds a system for a larger `N` (`COUNT = N − 2`), then (R) for several members together: `J ∖ q` is superfluous when every `X ⊆ J ∖ q` with `max X > mex(J ∖ q)` is blocked by some other member (mode `refine`).
2. A weaker goal by the same induction: `|𝒰 ∪ 𝒟| ≥ c(N − 1)` with `c > 17/33` would beat the bound we have. For `c ≤ 2/3` a smallest counterexample loses at most one member with **three** points, so the rules are stronger (mode `extremal N 23`; the two test sets fail for the same `V` as above).
3. More relations: for `d ≥ 2` find `d` independent ones. If `S` is one class of twins `c₁ < … < c_r`, each window `(cᵢ, cᵢ₊₁)` has its own members and its own relation, which is the right number; for overlapping supports nothing is known.
