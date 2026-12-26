# A short proof that diamond-saturated families have at least n + 1 members

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-26.
> The theorems of Sections 2 to 5 are checked by Lean (`ErdosResearch/DiamondLinear.lean`, `ErdosResearch/DiamondTwoLevels.lean`,
> `ErdosResearch/PosetSaturationSpan.lean`; no `sorry`, standard axioms; output in `notes/data/diamond-lean-check.txt`).
> The names in `code` are the Lean theorems. The statements of Section 6 are conjectures.

## 1. Setting

A family `F` of subsets of `[n]` is *diamond-saturated* if it contains no four members `a ⊂ b, c ⊂ d` with `b`, `c` incomparable (an induced diamond),
but adding any other subset of `[n]` creates one. Ivan and Jaffe [1] proved `|F| ≥ n + 1`, which is best possible. The bound is theirs; what follows is a different proof.
Theirs builds a nested sequence of families of minimal members and a double induction over it. The one below looks at the signs of one vector.

For `a : [n] → ℚ` and `S ⊆ [n]` write `a(S)` for the sum of `a` over `S`.

## 2. The main step

**Theorem 1** (`eq_zero_of_mem_minimal`, `eq_zero_of_inA`). *If `a(S) = 0` for every member `S` of a diamond-saturated family `F`, then `a` is zero at every point of every minimal member.*

*Proof.* Replacing `a` by `−a` if needed, we may suppose `a([n]) ≤ 0`. Let `A` be a minimal member, and suppose that `a` is not zero at some point of `A`. Let

`X = {i : a_i < 0} ∪ {i ∈ A : a_i = 0}`.

*`X` contains no member.* If `C ⊆ X` is a member, then `a(C) = 0` and `a ≤ 0` on `C`. So `a = 0` on `C`, and `C ⊆ A`. As `A` is minimal, `C = A`, but `a` is not zero on `A`.

So `X ∉ F`, and adding `X` creates a diamond. In it `X` must be the bottom, because the bottom of the diamond is contained in all its sets. So there are incomparable members `P` and `Q`, both containing `X`, and both inside another member.

*`a = 0` outside `P ∩ Q`.* All `i` with `a_i < 0` are in `X ⊆ P`, so `a ≥ 0` outside `P`. The sum of `a` outside `P` is `a([n]) − a(P) ≤ 0`. So `a = 0` outside `P`, and the same holds for `Q`.

*`A ⊆ P ∩ Q`.* A point of `A` where `a = 0` is in `X`. A point where `a ≠ 0` is in `P ∩ Q` by the last step.

But then `A`, `P`, `Q` and the member above `P` and `Q` form a diamond in `F`. ∎

The proof gives more: it is enough that `a(S) ≥ 0` for every member and `a([n]) ≤ 0` (`eq_zero_of_nonneg`). In the language of cooperative games, the members are a *balanced* collection
on the points of the minimal members: some positive combination of their indicator vectors is constant there. (The equivalence is Farkas' lemma. It is not in the Lean files.)

## 3. The bound of Ivan and Jaffe

**Theorem 2** (`DiamondSaturated.eq_zero`, `add_one_le_card`). *The indicator vectors of the members of `F` span `ℚⁿ`, and `|F| ≥ n + 1`.*

We need one lemma of [1] (`exists_edge`): *if `i` is in no minimal member and `A` is minimal, there is a member `S ⊇ A` with `i ∉ S` and `S + i ∈ F`.*

Let `a(S) = 0` for all members. If `i` is in some minimal member, `a_i = 0` by Theorem 1. If not, take `S` from the lemma: `a_i = a(S + i) − a(S) = 0`. So `a = 0`, the vectors span, and `|F| ≥ n`.

*One more member.* If `∅ ∈ F`, its vector is zero, and the others still span. Let `∅ ∉ F`. The points in no minimal member form a set that contains no member, so it is inside a member `P` with another member above it, as in Theorem 1. Let `Z` be a maximal member above `P`.
We show that the members other than `Z` still span (`exists_erase_eq_zero`). Let `a(S) = 0` for all of them. The proof of Theorem 1 only uses minimal members, `P` and `Q`. None of these is `Z`. So `a` is zero at the points of the minimal members.
Let `i` be another point, with `S` and `S + i` from the lemma. If neither is `Z`, then `a_i = 0`. As `Z` is maximal, `S ≠ Z`. If `S + i = Z`, then `Z` and `P` contain all points where `a ≠ 0`, so `a(Z) = a([n]) = a(P) = 0` and `a_i = a(Z) − a(S) = 0`. ∎

## 4. Families without a chain of three members

Ivan and Jaffe conjecture that `|F| ≥ 2n − c` if neither `∅` nor `[n]` is a member. We can prove `3n/2 − 1` in general (`diamond-interior-draft.md`).

**Theorem 3** (`two_mul_le_of_no_chain`). *If neither `∅` nor `[n]` is a member and no three members form a chain, then `|F| ≥ 2n`.*

This is best possible for every `n ≥ 3`: take `[n−1]`, the sets `[n−1] − i`, `{n}`, and the sets `{i, n}`, with `i < n`.

*Proof.* Choose the set `X` of Theorem 1 inside a largest set `B` that contains no member. The members `P` and `Q` over such sets form a family `ℳ`, and `𝒜 ∪ ℳ` spans the points of the minimal members (`𝒜`).
A member of `ℳ` has a member above it, so here it is minimal. Every point in no minimal member lies in `B`, so in a member of `ℳ`, which is minimal: there are no such points. So `|𝒜| ≥ n`.
By complements, there are at least `n` maximal members. If some member is both, `|F| ≥ 2n + 1` (`two_mul_add_one_le_of_isolated`). If not, `|F| ≥ 2n`. ∎

## 5. Other posets

The proof of Theorem 1 uses little about the diamond. Let `𝒫` be a finite poset with a least element `⊥`, where only `⊥` is below all the other elements. This is so if `𝒫` has at least two atoms.
Then in a `𝒫`-saturated family the set `X` is again the bottom of a copy. `a` is zero outside each of the other sets of the copy, so `A` lies in all of them, and `A` can replace `X`.

**Theorem 4** (`Saturated.le_card_add_card`, `Saturated.le_card_add_card_of_bounded`). *Let `F` be a `𝒫`-saturated family. Then `n ≤ |F| + w`, where `w` is the number of points in no minimal member.
If `𝒫` also has a greatest element, with the dual condition, and `∅ ∉ F`, then `n ≤ |F| + w₀`, where `w₀` is the number of points in no minimal member and in all maximal members.*

For the second part: the points in no minimal member lie in one member `S`, so `a([n]) = a(S) = 0`. So `a` has sum zero over the complements of the members too, and Theorem 1 applies to them.

This covers the cubes `Q_k`, `k ≥ 2` (`cube_le_card_add_card`), for which Ivan and Jaffe conjecture `(2^{k−1} − 1) n − c`. **It is not a linear lower bound for them.** Three cases are missing: `∅ ∈ F`, `[n] ∈ F`, and `w₀` close to `n`.
In the examples of [1] with `3n − 2` members for `Q_3`, both `∅` and `[n]` are members.

## 6. Two conjectures

**Two bases.** *If neither `∅` nor `[n]` is in the diamond-saturated family `F`, its members contain two disjoint bases of `ℚⁿ`.* This would give `|F| ≥ 2n`, so the conjecture of Ivan and Jaffe with `c = 0`.
By the theorem of Edmonds on disjoint bases of a matroid it is the same as: for every subspace `V` of vectors `a`, at least `2 dim V` members `S` have `a(S) ≠ 0` for some `a ∈ V`.
It holds in all our data, also over the field with two elements: complete lists of small families, random ones, and constructions with many members above one minimal member (`scripts/diamond/linear_tests.py`; the counts are in `notes/diamond-saturation.md`).
More seems to be true: the vectors `(S, 1)` contain two disjoint independent sets that together have `min(|F|, 2n + 2)` members.

**Trees.** Let `F` be diamond-saturated on `[m]`, with `∅ ∈ F` and `[m] ∉ F`. The members form a tree. Let `r` be the rank of its leaves (the maximal members), and `U` the number of members with exactly one next member above. *Then `2(m − r) ≤ U`.*
True for all 12 057 such families with `m = 3, 4, 5`, and for about 14 000 random ones with `m = 6, 7, 8`.

## References

1. M.-R. Ivan, S. Jaffe, *The Exact Saturation Number for the Diamond*, arXiv:2604.06521 (2026).
