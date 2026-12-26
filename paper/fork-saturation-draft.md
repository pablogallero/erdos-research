# Saturated families for forks have at least n + 1 members

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-26.
> The theorem is checked by Lean in full (`ErdosResearch/ForkSaturation.lean`; no `sorry`, standard axioms; output in `notes/data/vhat-lean-check.txt`).
> The names in `code` are the Lean theorems.

The *fork* `V_k` has one bottom point and `k` pairwise incomparable points (*teeth*) above it. A family `F` of subsets of `[n]` is `V_k`-saturated if it has no induced copy of `V_k`, but adding any other subset of `[n]` creates one; `sat*(n, V_k)` is the smallest size.

**Theorem** (`fork_add_one_le_card`, `fork_dual_add_one_le_card`). *`sat*(n, V_k) ≥ n + 1` for all `k ≥ 2` and `n ≥ 0`, and the same holds for the dual posets.*

*What was known.* For `k = 2` the exact value is `n + 1` (Ferrara et al. 2017, quoted from [1]). For `k = 3` the published lower bound is `n/2` [2]. For `k ≥ 4` we found only `(n + 1)/9`, a case of a theorem on more general posets [3, Theorem 13].
Keszegh et al. conjecture that `sat*(n, P)` is bounded or at least `n + 1` for every poset `P` (quoted from [1]); the theorem confirms this for forks. For `k ≥ 3` it is probably not the exact value: for `k = 3` and `n = 3, 4, 5` the exact value is `2n` (SAT solver, `scripts/diamond/poset_min.py`).

*Proof.* For `a : [n] → ℚ` write `a(S)` for the sum of `a` over `S`. "Member" means member of `F`. The set `[n]` is always a member: in a copy it could not be a tooth or the bottom. For the same reason no tooth of a copy is `[n]`. We show that enough members have independent indicator vectors.

**(1) `S − i` is a member** (`erase_mem`). *Let `S` be a smallest member that contains `i`, and suppose that some member `M` is inside `S − i`. Then `S − i` is a member.*
Suppose not. Then `X = S − i` completes a copy of `V_k` with members. If `X` is the bottom, `M` is below all the teeth and can take its place: a copy in `F`. So `X` is a tooth. We put `S` in its place. The bottom is inside `S`. Let `q` be another tooth. `S ⊄ q`, because `X ⊄ q`. If `q ⊆ S`, then `i ∉ q`, since `S` is a
smallest member with `i` (and `q ≠ S`, because `X ⊄ q`); so `q ⊆ X`, impossible. So this is a copy in `F`, a contradiction.

**(2) `∅` is a member.** Let `a(S) = 0` for all members. For each `i`, take a smallest member `S` that contains `i`; (1) with `M = ∅` gives `S − i ∈ F`, so `a_i = a(S) − a(S − i) = 0`. So the nonempty members span `ℚⁿ`, and `|F| ≥ n + 1`.

**(3) `∅` is not a member.** Let `a(S) = 0` for all members `S ≠ [n]`. We show `a = 0`. Then the members other than `[n]` span `ℚⁿ`, and `|F| ≥ n + 1`. As `∅ ∉ F`, the set `∅` completes a copy as its bottom, so there are members other than `[n]`.

*`a = 0` on every minimal member `A ≠ [n]`.* We may suppose `a([n]) ≤ 0`. Suppose that `a` is not zero on `A`, and let `X = {a < 0} ∪ (A ∩ {a = 0})`. If a member `C` is inside `X`, then `a ≤ 0` on `C`. If `C = [n]`, then `a(A) = 0` gives `a = 0` on `A`. If not, `a(C) = 0`, so `a = 0` on `C`, `C ⊆ A` and `C = A`. Both are impossible.
So `X` contains no member, and it completes a copy as its bottom. Let `q` be a tooth. Outside `q` we have `a ≥ 0`, and the sum there is `a([n]) − a(q) ≤ 0`. So `a = 0` outside `q`. So `A ⊆ q`: the points of `A` with `a = 0` are in `X`, and the others are in `q`. Then `A` is below all the teeth: a copy in `F`, a contradiction.

*Other points.* Let `i` be in no minimal member except perhaps `[n]`. Let `S` be a smallest member that contains `i`, and let `M ⊆ S` be a minimal member. `M ≠ [n]`, so `i ∉ M`, and by (1) `S − i` is a member. If `S ≠ [n]`, then `a_i = a(S) − a(S − i) = 0`. If `S = [n]`, no other member contains `i`. If `{i}` were a member, then `{i} = [n]` and `M = ∅`, impossible. So `{i}` completes a copy.
It is not the bottom, because a tooth would be a member other than `[n]` that contains `i`. It is not a tooth, because the bottom would be `∅`. Contradiction.

The dual statement follows by taking complements. ∎

**Remark** (`Saturated.add_one_le_card`). The Lean theorem is stated for every poset `P` with at least two points and a bottom, such that all other points are maximal and only the bottom is below all of them. These are the forks with at least two teeth (the set of teeth may be infinite, and then the only saturated family is the family of all sets).

## References

1. M.-R. Ivan, S. Jaffe, *The bounded-linear dichotomy holds for all 4 point posets*, arXiv:2610.06527 (introduction and Section 5 read).
2. *The induced saturation number for V₃ is linear*, arXiv:2507.08353 (abstract read: `sat*(n, V₃) ≥ n/2`).
3. M.-R. Ivan, S. Jaffe, *Saturation for sums of posets and antichains*, arXiv:2509.10294 (abstract and the statement of Theorem 13 read).

Search of 2026-12-26 (arXiv, OpenAlex, Zenodo, GitHub, Semantic Scholar): no better bound for `k ≥ 3` found. That does not show that none exists.
