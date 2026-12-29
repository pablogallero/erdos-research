# `2C₂`: taking out any point, the graph `{mex, max}`, the split at a point (session 275, 2026-12-29)

**No new bound for general `n`.** The best one is still `sat*(n, 2C₂) ≥ (5n + 1)/3` (`two-chains-mixed.md`); the conjecture `|𝒰 ∪ 𝒟| ≥ N − 1` for systems, which would give `2n`, is still open.
New, most important first:
- **a way to take out almost any point of a system, in Lean, and the statement (S) that would give `2n` with it by induction. (S) had no failure in any test** (section "Taking out any point");
- four facts and one special case of the conjecture, in Lean; a second test statement, (Components), that would give `2n`; a list of statements that hold for small `N` and are false.

- **Lean:** `ErdosResearch/TwoChainsPush.lean` and `ErdosResearch/TwoChainsSplit.lean` (in `ErdosResearchExtra`); output and axioms: `data/two-chains-split-lean-check.txt`. No `sorry`, standard axioms.
- **Tests:** `scripts/diamond/two_chains_push.py`, `scripts/diamond/two_chains_split.py`; output: `data/two-chains-split-tests.txt`. "UNSAT" is the word of one solver, without certificate.
- Nothing here was reviewed by a person or sent to anybody.

Notation as in `two-chains-system.md` and `two-chains-mixed.md`: `mex X` = least missing point; `A` = the set of all `mex U`, `B` = the set of all `max D − 1`; `v` is *mixed* if it is in both, `ρ` = number of mixed points. (1) is the condition `D ⊊ U ⇒ max D < mex U`. A *family* is a system with `𝒰 = 𝒟 = 𝒢`.

## Taking out any point

**Theorem** (`IsSystem.erase_push`). Let `(𝒰, 𝒟)` be a system on `[N]`, and let `t` be the `mex` of no `U ∈ 𝒰`. Then
`𝒰' = {U ∖ {t}}` and `𝒟' = {D : t ∉ D} ∪ {(D ∪ [t]) ∖ {t} : t ∈ D}`, without the initial sets, form a system on `[N] ∖ {t}`. Dually for a point that is the `max` of no `D ∈ 𝒟`.
*Proof.* Take a non-initial `X ⊆ [N] ∖ {t}`. If `X` misses a point below `t`, use what blocks `X`; if not, use what blocks `X ∪ {t}`. A `D ∋ t` is only used in the second case, where `X ⊇ [t − 1]`, so the points below `t` can be added to it. This keeps (1): if `(D ∪ [t]) ∖ {t} ⊊ U ∖ {t}`, then `[t − 1] ⊆ U`, so `t ∈ U` because `mex U ≠ t`, so `D ⊊ U` and `max D < mex U`. ∎
**The price** (`card_erase_push_le`): only a member with both roles can give two sets, and only if it contains `t` and misses a point below `t` (and, not in Lean, also a point between `t` and its `max`; else its new lower set is initial). We say it is *cut*.
Session 272 had this only for points at the ends, or under a condition on all `X` that is not true in general (`IsSystem.erase`; see "Mistakes" in `two-chains-system.md`). For `t = N` and `t = N − 1` (dually `t = 1, 2`) nothing is cut.

> **(S)** In every irredundant system on `[N]`, `N ≥ 2`, there is a step like this (a `t`, or a `t` of the dual kind) with at least one set less afterwards.

(S) gives `|𝒰 ∪ 𝒟| ≥ N − 1` by induction on `N`, so `sat*(n, 2C₂) = 2n`. (Take out superfluous roles first; the new system need not be irredundant.) **(S) is not proved.** It is enough to have it for systems with at most `N − 2` sets, and superfluous roles may be dropped from the new system before counting.

**Evidence** (script `two_chains_push.py`; the sets are only counted, no superfluous ones are dropped):
- all 16 and 265 maximal families for `n = 4, 5` and 300 random ones for each of `n = 6, …, 10`, made irredundant: always a loss;
- 4 381 systems with 6 sets on `[7]` and 1 242 with 7 sets on `[8]`, from the solver: always a loss;
- **`N = 10`, 9 sets, only systems where the points `1, 2, 9, 10` show no loss by the rules of session 272.** These were the obstacle to the induction. All irredundant ones were found (92 systems in all, 11 s), and in each of them a point inside gives a loss. For the example in `two-chains-system.md` it is `t = 4`.
- `N = 11`, 10 sets, the same kind of systems: 270 found in 330 s (not all). In 269 a loss by counting. The other one has superfluous roles (18 roles; 13 are enough); without them it has a loss by counting too, with nothing cut. So "irredundant" is needed in (S), or superfluous roles must be dropped from the new system.
- With `N − 1` sets a loss means exactly one set less, so tight systems go to tight systems.

**Which point?** A step in which a member is cut never gave a loss in the tight systems for `N = 8` and in the hard ones for `N = 10` (mode `points`). In the hard ones a loss was only seen at points `t` that are the `max` of some `D`, mostly with `t − 1` also the `mex` of some `U` (`t − 1` mixed: 223 of the 255 losses). One kind of step is not enough: both sides are needed (scratch run).

## Proved in Lean

**1. The points `1` and `N` are connected** (`IsSystem.eqvGen_one`). Let `H` be the graph on `{1, …, N}` with one edge `{mex G, max G}` for each member `G`. Then `1` and `N` are in the same component.
*Proof.* Let `R` be the component of `N`, and suppose `1 ∉ R`. `R` is not initial, so it is blocked. If `R ⊆ G`, then `max G = N ∈ R`, but `mex G ∉ G ⊇ R`. If `G ⊆ R`, then `mex G = 1 ∉ R`, but `max G ∈ R`. ∎
`|𝒢| ≥ N − 1` would follow if `H` were connected, but it is not always (6 of the 265 families for `n = 5`; already seen in session 269).

**2. Split at a point** (`not_blocks_both`). No member blocks both a set `X` with `max X = z` and a set `Y` with `mex Y = z`. So for every `z` the members that act on the first kind and those that act on the second kind are different.

**3. Points given by `z`** (`le_card_of_split`). Fix `z`. A member gets the point `mex G` if `mex G < z` and `z ∈ G`, or if `mex G > z`; it gets `max G − 1` if `max G < z`, or if `max G > z` and `z ∉ G`. No member gets two points. So if for some `z` all points `1, …, N − 1` are given, then `|𝒰 ∪ 𝒟| ≥ N − 1`.

**4. A special case of the conjecture** (`IsSystem.le_card_of_separated`, `IsMaximal.two_mul_le_of_separated`). If some `z` satisfies `mex U < z` for all `U ∈ 𝒰` and `z < max D` for all `D ∈ 𝒟`, then `|𝒰 ∪ 𝒟| ≥ N − 1`.
*Proof.* For `v < z` the set `[z] ∖ v` can only be blocked from above, by a `U` with `mex U = v` and `z ∈ U`. For `v ≥ z` the set `[z − 1] ∪ {v + 1}` can only be blocked from below, by a `D` with `max D = v + 1` and `z ∉ D`. Use 3. ∎
The hypothesis can be satisfied: `14, 234, 25, 135, 45` for `n = 5`, `z = 3`.

**5. Gap or end** (`IsSystem.gapUnsat_or`). For all `p < q` one of these holds: some `U ∈ 𝒰` with `mex U = p` contains `q`; some `D ∈ 𝒟` with `max D = q` misses `p`; or `(p, q)` is a *gap*, that is, the members strictly between `p` and `q` block every choice of points there (`GapUnsat` of session 274: the `U ∋ p, q` with `p < mex U < q` and the `D ∌ p, q` with `p < max D < q`).
*Proof.* Look at `X = [p − 1] ∪ Y ∪ {q}`, `Y ⊆ (p, q)`. `mex X = p`, `max X = q`. ∎
**Consequence** (`IsSystem.exists_gapUnsat_of_card`): in a system with at most `N − 2` sets, every `z` that is not the `mex` of a `U ∈ 𝒰` and not the `max` of a `D ∈ 𝒟` is an end of a gap. *(By 3: if `z` does not give `v < z`, then `(v, z)` is a gap; the same on the other side.)*
Session 274 had: such a system has some gap, and a gap without smaller gaps inside has at least `q − p` members strictly between `p` and `q`. So where a point is not given there are other members to make up for it, but it is not shown that there are enough.

**6. A point that is never an end** (`IsSystem.exists_of_not_end`, `IsSystem.singleton_notMem_of_not_end`). Let every member have both roles, and let `x ≥ 2` be neither a `mex` nor a `max`. Then there are members `U` and `D` with: `mex U = x − 1`, `x ∈ U`; `D ⊆ U ∪ {x − 1}`, `x − 1 ∈ D`, `x ∉ D`, `mex D < x − 1`, `max D > x`. So `x ≥ 3`, and `{x − 1}` is not a member.
*Proof.* `[x − 2] ∪ {x}` can only be blocked by a `U` as described. Let `X = (U ∪ {x − 1}) ∖ {x}`, so `mex X = x`, `max X = max U > x`. If `V ⊇ X` blocks it, then `mex V > x` (`x` is no `mex`), so `U ⊊ V`, and (1) says `max U < mex V`; but `mex V < max X = max U`. So some `D ⊆ X` with `max D > x` blocks it. If `x − 1 ∉ D`, then `D ⊊ U`, and (1) says `max D < mex U`, false. ∎
The dual holds as well (not in Lean): `x ≤ N − 2`, and `[N] ∖ {x + 1}` is not a member.

## By hand

7. **Two counters.** Let `λ(z)` be the least number of members that block all non-initial `X` with `max X = z`, and `μ(z)` the same for `mex X = z`. By 2, `|𝒰 ∪ 𝒟| ≥ λ(z) + μ(z)` for every `z`. If `z ∉ B`, then `λ(z + 1) ≥ λ(z) + 1`; dually, if `z ∉ A`, then `μ(z) ≥ μ(z + 1) + 1`.
   *Proof.* Take members that block all `X` with `max X = z + 1`. The set `[z − 1] ∪ {z + 1}` is among these `X`; no `D` has `max D = z + 1`, so some `U` in the list has `mex U = z`. The members without this `mex` still block every `X` with `max X = z`: look at `X ∪ {z + 1}`. ∎ If `z ∈ B`, `λ` can fall to 1: `𝒟 ∋ {z + 1}`.
8. **When `z` does not give `v`.** For `v < z`: `v ∈ A ∖ B`, and no `U` with `mex U = v` contains `z`. For `v ≥ z`: `v ∈ B ∖ A`, and every `D` with `max D = v + 1` contains `z`. At `z = 1` only the second kind occurs, at `z = N` only the first.
9. **Components without `1` and `N`.** Let `R` be a union of components of `H`. If `1, N ∉ R`, then `R` is blocked only from above, and `[N] ∖ R` only from below. (As in 1.)

## A statement that would give `2n` (tested, not proved)

> **(Components)** In a family with at most `N − 2` members some non-initial `X` that contains, or is contained in, a union of components of `H` is not blocked.

With `N − 2` edges on `N` points `H` has at least two components, so the statement is not empty. A family with too few members never blocks everything if it is true, so it gives the conjecture for families and `sat*(n, 2C₂) = 2n`.
It is stronger than the conjecture (only few `X` are looked at), and it says where to look for the free set. **Evidence:** UNSAT for `N = 4, …, 7` (mode `component`). For `N = 8` the solver gave no answer in 40 minutes.

**The case of two trees.** If `H` consists of exactly two trees, on `S` and `T = [N] ∖ S`: UNSAT for every `S` and `N ≤ 9` (mode `twotrees`; `N = 9`: 255 splits, 53 s), and for `N = 10` (271 splits up to symmetry, 2 285 s, scratch run). What is known about it:
- By 1, the points `1` and `N` are on the same side, say in `S`. So `X ⊆ T` is blocked only from above, `X ⊇ S` only from below.
- (1) is needed: without it there are examples from `N = 6` (`23, 4, 136, 12356`, `T = {5}`). So an argument with linear algebra alone cannot work.
- If `T = {x}`, every `X` is comparable with `T`, and the statement is: *a family in which `x` is never a `mex` nor a `max` has at least `N − 1` members.* This is the first case to prove. UNSAT for `N ≤ 9` and every `x`, also without the condition on trees (mode `neverend`). Known:
  - Each member gives exactly one point at `x` (3). The points `x − 2, x − 1, x, x + 1` are always given: look at `[x − 3] ∪ {x − 1, x}`, `[x − 2] ∪ {x}` and their duals. So the statement holds for `N ≤ 5`. Each other point can be missing (`N ≤ 9`).
  - The two sides cannot be counted one by one: the members that give points `< x` can be fewer than `x − 1`. First case `N = 8`, `x = 6`: `15, 57, 123467, 1238, 1248, 1348, 168, 234568, 78` has 4 of them, not 5. In the three cases where this happens for `N ≤ 9` the least size of such a family is `N + 1`, two more than needed.
  - *Taking `x` out* (by hand). The traces `G ∖ {x}` block every non-initial set of the other `N − 1` points: for `X'` with `max X' < x` use `X'`, else use `X' ∪ {x}`; no `mex` and no `max` changes. Only (1) can fail for the traces, for a pair `D ∋ x`, `U ∌ x` with `D ∖ {x} ⊆ U`, `max D > mex U`. (The theorem above repairs (1), but then members can be cut.) If it does not fail, the conjecture for `N − 1` gives `N − 2` members, one less than needed. This case occurs (least sizes for `N ≤ 9`: `N − 1` or `N`; scratch run).
    More is true: if `mex X' < x < max X'`, then both `X'` and `X' ∪ {x}` are blocked. So `X'` is blocked by a `U ∋ x` or by a `D ∌ x`, or by two members, a `U ∌ x` and a `D ∋ x`. This was not used yet and should give the missing member.

**How it was found.** For `N − 2` members choose a function `λ` that is not constant and satisfies one linear equation for each member; look at the sets `X` between two level sets of `λ`. For the equation "`λ(mex G)` = average of `λ` over the later points of `G`" (session 270) such an `X` is nearly always free, but not always. For `λ(mex G) = λ(max G)` it was free in all 1 275 hard families (exactly one free set in all, `N = 5, 6, 7`; scratch run, one `λ` for each family), and in all but one of 7 039 others. In that one the tried `λ` was one of several.

## Topology: what the conjecture says there

The chains of proper non-empty subsets of `[N]` form a sphere of dimension `N − 2`. For a member `G` let `W_G` be the part made of the chains that contain a set blocked by `G`. `W_G` is contractible, also when `G` has both roles. (Think of a chain as a function `f` on `[N]` with these level sets. Adding `t` on the points of `G` after its mex and subtracting `t` on the missing points before its max keeps `f` in `W_G`.)
The `W_G` and a neighbourhood `W₀` of the simplex of initial segments cover the sphere. By the Mayer–Vietoris spectral sequence `M ≤ N − 2` members cannot do that if, for each choice `σ` of some of these `M + 1` sets, the intersection has no reduced homology in degree `N − 1 − |σ|`.

**Tests** (mode `homology`, and a list of all pairs for `N = 4, 5` and all triples for `N = 5`, scratch runs): the homology is 0 with one kind of exception. It has rank 1 for some families with exactly `N − 2` members and `W₀`, where the degree is 0: the chains with an initial segment that meet every `W_G` form *two* parts. (`13, 34` for `N = 4`; 78 of the 786 triples of members with both roles for `N = 5`.)
In each of these (52 for `N = 5` where the two parts are connected without `W₀`) there is a member such that the parts stay apart when it is left out; that is what the spectral sequence asks for. So the conjecture is a statement about these two parts. No proof.

**The border is enough and nothing less.** No system with `N − 2` sets blocks all `X` with `N ∉ X` or `1 ∈ X` (UNSAT for `N ≤ 7`, mode `border`). So it would be enough to show: *the traces on `[N − 1]` and on `{2, …, N}` cannot both be systems with the same `N − 2` sets.* With all `X` such that `max X − mex X ≤ N − 3` only, `N − 2` sets are enough (mode `short`): there is no local version with short windows.

## Refuted (do not repeat)

| Statement | Result |
|---|---|
| For every maximal family some `z` gives all points in the sense of 3 | true for `n ≤ 4`; **false** for 8 of the 265 families for `n = 5` (`2, 3, 4, 125`) and 540 of the 26 616 for `n = 6` (mode `split`) |
| The same if a member with an end at `z` may choose between its two points | true for `n ≤ 5`; **false** for 24 families for `n = 6` (`34, 135, 12346, 2356, 12456`; scratch run). There a lonely member is the only one at two points; mixed points make up for it |
| The last one with a search tree of points `z` instead of one | **false** for 6 of these 24 (scratch run) |
| For every family without mixed points some `z` gives all points | true for `n ≤ 7`, **false** for `n = 8` (12 members, mode `unmixed`); with the choice at `z` true for `n = 8`, **false** for `n = 9` (19 members, scratch run). So a proof must use the number of members |
| In a lonely member `G = (a, w)` the points `p` and `q` of `two-chains-mixed.md` are both mixed | true for `n ≤ 7`, **false** for `n = 8` |
| Two lonely members never have the same `p` | **false** from `n = 7` |
| Lonely members can be matched to mixed points among their `p` and `q` (it would give `K ≤ ρ`) | no failure for `n ≤ 12` (1 716 positions for `n = 12`), **false** for `n = 13` (mode `clash`) |
| If `x` is never an end, at least `x − 1` members give points `< x` | true for `n ≤ 7`, **false** for `n = 8`, `x = 6` (mode `neverend`) |
| (Components) for one given union `S` of components that is not connected | **false** for `N = 6` (`3, 15, 1246, 2456`, `S = 1346`) |
| (Two trees) for systems with separate roles, with the edge `{mex, max}` for every set | **false** for `N = 7` |
| `λ(mex G)` = average over the later points, or the averages over the later points and the earlier gaps are equal, or `λ` has the same average on `G` and outside: the level sets give a free `X` | **false** (1–8 % of the hard families for `N = 6, 7`; scratch run) |

`K ≤ ρ` itself (`K` = number of lonely members) is still without a counterexample: UNSAT for families with `n ≤ 10` (30 s for `n = 10`; scratch run). `K = ρ ≥ 1` occurs from `n = 7` (`1245, 146, 23456, 247, 13457, 123567, 34567`), so nothing can be given away. Without mixed points the least size is `n`, not `n − 1`, for `n = 5, …, 8` (mode `unmixed`), and there is no such family for `n = 3, 4`.

## Next steps

0. **Prove (S)**, or find a counterexample. First look for a rule that names the point: in tight systems, is there always a `t` with `t − 1` mixed (or the dual) where nothing is cut and two sets become one? Then use the solver as in session 272: write "nothing is cut and nothing is lost, for no `t`" as clauses, add the bound on the number of sets, and see up to which `N` it is UNSAT *without* counting. If (S) fails for large irredundant systems, use it only for `≤ N − 2` sets.
1. **(Two trees) for `T = {x}`:** `x` is never an end. Use 6 and the facts under "The case of two trees". With `N − 2` members some point `v ≤ x − 3` or `v ≥ x + 2` is missing, so `x` is an end of a gap (5). A side that is too short has to be paid for on the other side: find where the extra members come from in the example for `N = 8`. The `D` in 6 is one such member: it gives a point `≥ x` and is forced by a `U` that gives `x − 1`. Or take `x` out and look for the one missing member; first case: the traces satisfy (1) and are `N − 2` different sets, so a smallest possible system on `N − 1` points (see 2 for what is known about these).
2. **A stronger induction hypothesis.** *In a system with exactly `N − 1` sets and no superfluous role, no two sets have the same `mex` in `𝒰`, and no two the same `max` in `𝒟`.* It is the same as "doubles = mixed points", tested for `N ≤ 7` in session 273 and now for `N = 8` (UNSAT, 209 s; mode `mixed` of `two_chains_system.py`).
   A counterexample with `N − 2` sets gives two such systems, without `N` and without `1`. In the first the sets with `N` have only the role in `𝒰`, in the second the sets without `1` only the role in `𝒟`. So the sets with `N` have different `mex`, the sets without `1` different `max`. Not yet used.
3. **Take out a gap.** Let `(p, q)` be a gap without smaller gaps inside and `F` a minimal unsatisfiable subfamily, `|F| ≥ q − p`. If `𝒢 ∖ F` gave a system on the `N − (q − p)` points that remain when `p, …, q` become one point, induction would give `|𝒢| ≥ N − 1`. Where it stops: (a) the members with `p ∈ G`, `q ∉ G`, `mex G < p`, `max G > q`: as upper sets they lose the new point, as lower sets they keep it, so one member becomes two sets, and for such pairs the bound is false (table of `two-chains-neutral.md`);
   (b) the `X` that contain the points below `p` of all lower sets of `F` and lie, above `q`, in all upper sets of `F`: for these `F` itself may be needed. First case to try: no member of the kind (a).
4. For a better constant: `K ≤ αρ` with `α < 2` **and** a bound "trees with two edges `≤ βρ`" are both needed; one alone gives nothing. The matching with `p, q` is excluded as a way to `K ≤ ρ` (table).
