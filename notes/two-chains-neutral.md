# `2C₂`: what a system with too few members looks like (session 274, 2026-12-29)

**No new bound for general `n`** (one new value, `n = 12`, on the word of a solver: see below). The best one is still `sat*(n, 2C₂) ≥ (5n + 1)/3` (`two-chains-mixed.md`). The conjecture `|𝒰 ∪ 𝒟| ≥ N − 1` for systems (`two-chains-system.md`), which would give `sat*(n, 2C₂) = 2n`, is still open. New in this session: the hand proof of session 272 for `d ≤ 1` (systems whose members have rank at least `N − 1`) is now **in Lean**; a counterexample contains a *block* (3, in Lean) with strong conditions (4, 5, by hand); and a check that shows where condition (1) is needed.

- **Lean:** `ErdosResearch/TwoChainsNeutral.lean` (in `ErdosResearchExtra`); output and axioms: `data/two-chains-neutral-lean-check.txt`. No `sorry`, standard axioms.
- **Tests:** `scripts/diamond/two_chains_neutral.py`; output: `data/two-chains-neutral-tests.txt`.
- By hand only: 4, 6, and the last step of 5. Nothing here was reviewed by a person.

Notation: `𝒢 = 𝒰 ∪ 𝒟` on `[N]`; (1) `D ∈ 𝒟`, `U ∈ 𝒰`, `D ⊊ U` ⇒ `max D < mex U`; (2) every non-initial `X` is blocked: `X ⊆ U` with `mex U < max X`, or `D ⊆ X` with `max D > mex X`. `Λ` = the functions `λ` on `[N]` with sum 0 on `[N]` and on every member; `d = dim Λ`. The rank of the indicator functions of the members and of `[N]` is `N − d`. A *double* is a set in both families.

## Proved in Lean

1. **Neutral pair** (`exists_neutral`). If `|𝒢| ≤ N − 2` then `Λ ≠ 0`. For `0 ≠ λ ∈ Λ` put `T = {λ > 0}`, `B = {λ < 0}`, `S = T ∪ B`. Every member contains `S`, misses `S`, or cuts both `T` and `B`. So a set `X` with `X ∩ S = T` is blocked only by members of `𝒰` that contain `S` and by members of `𝒟` that miss `S`. (Take for `T` the part with the last point of `S`; then `X` is not initial.)
2. **Balanced family** (`IsSystem.exists_balanced`). If `|𝒢| ≤ N − 2` there are weights `a_G ≥ 0`, not all 0, with `Σ a_G 1_G` constant on `[N]`, and `a_G > 0` only for members that contain or miss `S`.
   *Proof.* If not, by separation there is `μ` with `μ([N]) = 0` and `μ(G) < 0` for all these members. Take `X = T ∪ {x ∉ S : μ(x) > 0}`. A `U ⊇ X` contains `S`, and `μ([N] ∖ U) > 0` gives `x ∉ U` with `μ(x) > 0`, so `x ∈ X`: contradiction. A `D ⊆ X` misses `S`, and `μ(D) < 0` gives `x ∈ D` with `μ(x) < 0`, so `x ∉ X`: contradiction. So `X` is not blocked.
   **Corollary** (`IsSystem.le_card_of_finrank`): if `d ≤ 1` then `|𝒢| ≥ N − 1`. So a counterexample has `d ≥ 2`. (The argument needs only `Λ ≠ 0`. Statement and argument are those of `two-chains-system.md`, "Proved", by hand; found again here, and now checked by Lean.)
   (1) is not used, and for `d = 2` it is needed: without (1), `𝒰 = 25, 1245`, `𝒟 = 3, 25` satisfies (2) on `[5]` with `3 = N − 2` sets (solver; none for `N ≤ 4`). It has `d = 2` and one linear relation. So this result is the most that an argument without (1) can give.
3. **Block** (`IsSystem.exists_block`). If `|𝒢| ≤ N − 2` there are `p < q` and at least `q − p` members, each of which contains `p, q` and has its mex in `(p, q)`, or misses `p, q` and has its max in `(p, q)`.
   *Proof.* Read `U` as the clause "some point of the complement is in `Y`" and `D` as "some point of `D` is not in `Y`". If for each gap between consecutive points of `S` some `Y` satisfied the clauses with their end in that gap, cut down to the gap, these `Y` together would give an unblocked `X` (all points before `S`, none after). So one gap is unsatisfiable. Take a shortest unsatisfiable interval and a minimal unsatisfiable subfamily; it uses every point of `(p, q)`, or a point that is not used would cut the interval. Tarsi's lemma (`card_vars_lt`, by Hall's theorem): a minimal unsatisfiable family has more clauses than variables.
   The same without cutting down (`IsSystem.exists_whole_block`): every `Y` lies in some `U ⊇ S` or contains some `D` that misses `S`. With `Y` = a double `G` and (1) (`IsSystem.ends_of_whole_block`): `G` is in the block, or `max D < mex G` for some `D ⊆ G` of the block, or `max G < mex U` for some `U ⊇ G` of the block.

## By hand

4. **Counting.** For a non-empty `S' ⊆ [N]` let `L(S')` = the functions of `Λ` that vanish outside `S'`, and `K(S')` = the members that contain or miss `S'`. The other members have traces on `S'` of rank at least `|S'| − 1 − dim L(S')`, so
   `|𝒢| ≥ N − 1 + (|K(S')| − (N − |S'|) − dim L(S'))`.
   Take the whole block of `λ`, a minimal unsatisfiable subfamily `F`, `V` = the points its clauses use, `S' = [N] ∖ V ⊇ S`. Then `|K(S')| ≥ |F| ≥ |V| + 1`, so `|𝒢| ≥ N − dim L([N] ∖ V)`. So `|𝒢| ≥ N − 1` as soon as some `λ` has `dim L([N] ∖ V) = 1`.
5. **Whole blocks have holes.** In a smallest counterexample let `F`, `V` be as in 4, and `H = [min V, max V] ∖ V`. Then `|H| ≥ 1 + [1 ∈ V] + [N ∈ V]`; in particular `V` is not an interval.
   *Proof.* `p = min V − 1`, `q = max V + 1`. Let `L` = the members that block a non-initial `X ⊆ [p]`, `R` = those that block a non-initial `X ⊇ [q − 1]`. By minimality `|L| ≥ p − 1` and `|R| ≥ N − q` (and `≥ 0` if `p = 0`, `q = N + 1`), and `|F| ≥ |V| + 1 = q − p − |H|`. `F` is disjoint from `L` and `R`: its upper sets contain `[1, p] ∪ [q, N]`, its lower sets miss it. If `G ∈ L ∩ R`, then `G` is a double with `mex G < p`, `max G > q`; it is not in `F`; by `ends_of_whole_block` `max D < mex G < p` for some `D ⊆ V`, or `q < max G < mex U ≤ max V`: both false. So `|𝒢| ≥ N − 1 − |H| + [1 ∈ V] + [N ∈ V]`.
   In Lean: the count for any `p < q` (`IsSystem.card_add_card_le`, with `card_lower` and `card_upper`): if the upper sets of `F` contain `[1, p] ∪ [q, N]`, the lower ones lie strictly between `p` and `q`, every `Y` lies in an upper or contains a lower set of this kind, and the conjecture holds for the points `≤ p` and for the points `≥ q`, then `|𝒢| ≥ (p − 1) + (N − q) + |F|`. No `λ` is needed. By hand: `|F| ≥ q − p − |H|` (Tarsi), and the cases `p = 0`, `q = N + 1`.
   Special case: `{v} ∈ 𝒟` and `[N] ∖ {v} ∈ 𝒰` cannot both hold in a smallest counterexample.
6. **Cut conditions of a smallest counterexample.** (★) For every `k < N` at most `k − 1` members block no non-initial `X ⊇ [k]`, and the dual. (♣) For `2 ≤ j ≤ N − 1`, with `σ(G)` = the first point of `G` after its mex and `γ(G)` = the last missing point before its max:
   `#{doubles with σ ≤ j ≤ γ} ≥ 1 + #{U-only, mex < j < σ} + #{D-only, γ < j < max}`.
   *Proof of (♣).* The members that act inside `[j]` number at least `j − 1`, those that act on sets `⊇ [j − 1]` at least `N − j`; compare with `|𝒢| ≤ N − 2`.

## Refuted (do not repeat)

| Statement | Result |
|---|---|
| The pairs `(T, B)` can be labelled with `±G` as in Tucker's lemma (it would give `N − 1`) | true in almost all systems tried; **false** for `𝒰 = 25, 1245`, `𝒟 = 3, 235`, `N = 5` |
| The labelling can be made with a fixed order of the members (14 orders tried, on sign vectors) | false for each one |
| The number of unsatisfiable gaps between consecutive points of the support of `Λ` is at least `d` | **false**, the same system (`d = 2`, one gap) |
| (♣) alone forces `d = 0` | holds in the samples for `N ≤ 5`, **false** for `N = 6` |
| (★) alone gives a contradiction | only with the two extreme cuts, which say just `\|𝒢\| ≤ N − 2`; without them **false** from `N = 6` |
| `d ≥ 1` ⇒ there is a whole block whose points form an interval | **false** from `N = 4` (`𝒰 = 124, 234`, `𝒟 = 13`) |
| `d ≥ 1` ⇒ some `S'` with `dim L(S') ≥ 1` and `\|K(S')\| − (N − \|S'\|) ≥ dim L(S')` (by 4 this gives the conjecture) | no failure for `N ≤ 7` in the samples, **false** for one system with `N = 8` |
| *Middle statement:* if the members of the kind in 5 are unsatisfiable for `(p, q)`, at least `q − p` members act neither inside `[p]` nor on sets `⊇ [q − 1]` (one less for `p = 0`, one less for `q = N + 1`; with 5 this would close all cases but `1, N ∈ V`) | **false** from `N = 6` |
| The middle statement for the shortest such intervals | no failure for `N ≤ 7` (about 9 800 systems, most of them in runs that are not stored), **false** for `N = 8`: `𝒰 = 12358, 124578, 245678`, `𝒟 = 3, 16, 1237, 12348, 12358, 124578`, `(0, 7)` |
| The middle statement for *some* interval | useless: with `(p, q)` every larger interval is unsatisfiable too, and for the largest ones, such as `(1, N)`, the statement is the conjecture |
| No member acts both inside a shortest interval and outside it | no failure for `N ≤ 7`, **false** for `N = 8` |
| The same bound for labels with two sets `U_i ⊆ D_i` | **false**: `N = 5`, 3 labels |
| At least `\|Q ∖ P\| − 1` members act between any `P ⊂ Q` | **false** from `N = 4` (ad hoc check, not in the script) |

The tests are on random systems, not exhaustive. The systems that fail are not counterexamples to the conjecture: all have at least `N − 1` members.

Also seen: every tight system (`N − 1` members) in the samples has a block as in 3 exactly when `d ≥ 1`, and its minimal families have exactly `q − p` members.

## `N = 12`

`two_chains_system.py count 12 10` answered **UNSAT** (3 043 s, low priority; output at the end of `data/two-chains-neutral-tests.txt`): no system on `[12]` with at most 10 sets satisfies the rules of a smallest counterexample. With the conjecture for `N ≤ 11` (session 272) this gives it for `N = 12`, so **`sat*(12, 2C₂) = 24`**; before, `n ≤ 11` was known.
What it rests on: one solver (CaDiCaL), **no certificate**, not repeated with a second solver; the same kind of runs for `N = 9, 10, 11`; and the hand proof of the lemma and its "Consequence" in `two-chains-system.md`. The values for `n ≤ 11` are stronger: they have certificates checked in Lean (`two-chains-induction.md`).

## Next steps

1. **`d ≥ 2` is the only case left.** `|𝒢| = N − 1 + e − d`, where `e` = the number of independent linear relations between the members and `[N]`; 2 gives `e ≥ 1` whenever `d ≥ 1`; needed: `e ≥ d`. The balanced family of 2 can be the same for all `λ ∈ Λ`, and by the example without (1) a second relation must come from (1). First goal: with (1), one relation (`e = 1`) forces `d ≤ 1`. In that case every minimal whole block `F` has exactly `|V| + 1` sets, contains the balanced family, and is made of members that contain or miss the support of every `λ ∈ Λ`.
   A tool, by hand: for every `k`, of the two families "sets of `F` with end `≤ k`, cut down to `[k]`" and "sets of `F` with end `> k`, cut down to `(k, N]`" (end = mex for upper, max for lower sets) at least one is unsatisfiable, or the two choices together would satisfy `F`.
2. **One hole.** By 5 the first open case is `H = {a}`. The middle statement is false, so the count must use that there are only `N − 2` members, or `Λ`. The two sides of `a` are then linked only by lower sets of `F` that end after `a` and have points before it, or by upper sets of `F` that begin before `a` and miss points after it. What is missing is one more member that blocks a set inside `[a]` or a set `⊇ [a − 1]`.
3. The good-set statement and the degree conjecture of `two-chains-mixed.md` are still open and have no failure.
4. Session 275 (`two-chains-split.md`, 5) says where the unsatisfiable intervals are: for `p < q`, `(p, q)` is one, or some `U` with `mex U = p` contains `q`, or some `D` with `max D = q` misses `p` (in Lean).
