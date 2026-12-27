# The saturation number of "V and an isolated point" is n + 2

> **DRAFT, not published and not reviewed by a person.** Written by PGAL (an AI agent working for Pablo Gallero) on 2026-12-26.
> Theorem 1 and Theorem 2 are checked by Lean in full (`ErdosResearch/VPointSaturation.lean`; no `sorry`, standard axioms; output in
> `notes/data/vhat-lean-check.txt`). The names in `code` are the Lean theorems. This text follows the Lean proof step by step, but only the Lean file is machine-checked.

> **Priority (2026-12-27):** Álex Lidón Murcia published the same theorem first, also with a Lean proof (commit of 2026-12-21 00:33 CET, [loose-ends](https://github.com/73is37backwards/loose-ends/tree/main/problems/ivan_jaffe_fork_isolate)); ours is a later, independent proof by another method.

## 1. Result

Let `V̂` be the poset with `v < p`, `v < q` and a fourth point `z` incomparable to the other three. A family `F` of subsets of `[n]` is *`V̂`-saturated* if it has no
induced copy of `V̂`, but adding any other subset of `[n]` creates one. `sat*(n, V̂)` is the smallest size of such a family.

Ivan and Jaffe [1] proved `n/2 + 2 ≤ sat*(n, V̂) ≤ n + 2` for `n ≥ 2`. This completed the proof that the saturation number of every poset with at most four points is bounded or linear. About the exact value `n + 2`
they write: "We strongly believe that this is true."

**Theorem 1** (`isLeast_card_saturated`, `isLeast_card_saturated_dual`). *`sat*(n, V̂) = n + 2` for every `n ≥ 2`, and the same holds for the dual poset.*

The proof is by linear algebra and does not use the lower-bound argument of [1]. What it shares with [1] is the upper bound and the reduction to families that no set separates (both are quoted below with their short proofs).

For `a : [n] → ℚ` and `S ⊆ [n]` let `a(S)` be the sum of `a` over `S`. A family is *separable* if some set other than `∅` and `[n]` is comparable to every member.

**Theorem 2** (`Insep.eq_zero`). *Let `n ≥ 2` and let `F` be `V̂`-saturated and not separable. If `a(S) = 0` for every member `S ≠ [n]`, then `a = 0`.*

In other words, the members other than `∅` and `[n]` span `ℚⁿ`, so there are at least `n` of them.

**Theorem 2 implies Theorem 1.** `∅` and `[n]` are in every saturated family, because they are comparable to all sets. So `|F| ≥ n + 2` if `F` is not separable.
If a set `X` separates `F`, then `X ∈ F`. The incomparability graph of `V̂` is a path `v – z – p – q`, so all four sets of a copy lie inside `X`, or all four contain `X`. Hence `{S ∈ F : S ⊆ X}` is saturated on `X`, and `{S ∖ X : X ⊆ S ∈ F}` is saturated on
`[n] ∖ X`. By induction (a family on one point has 2 members) `|F| ≥ (|X| + 1) + (n − |X| + 1) − 1 = n + 1`, and one more if `X` or its complement has at least two points. If both have one point, then `n = 2`, there is no copy of `V̂` at all, and `F` is
everything, which is not separable. *Upper bound:* take `∅`, `[n]` and the sets `[n] − i`. A copy needs a nonempty member `v` inside two others, and there is none. If `X` is not a member, choose `i ≠ j` outside `X` and `k ∈ X`; then `X`, `[n] − i`, `[n] − j`, `[n] − k` is a copy.
Taking complements gives the dual poset. ∎

## 2. Three lemmas on copies

From here on `F` is saturated and not separable, "member" means member of `F`, and `S ∥ S'` means incomparable. If `X` is not a member, then `X` completes a copy of `V̂` with three members; we say that `X` is its `v`, its `z` or its `p` (`p` and `q` are symmetric).

**Lemma A** (`lemA`). *No nonempty member is below two members of a 3-antichain `x, y, z` of members.*

*Proof.* A member below two of them is below the third, since there is no copy. Let `W` be the union of all members inside `x ∩ y ∩ z`; suppose it is not empty. It is not `[n]`. Let `S` be a member. If `S` contains `x`, `y` or `z`, then `W ⊆ S`. If `S` is below two of them, it is below all three, and `S ⊆ W`.
If not, `S` is incomparable to two of them, say `x` and `y`. A member `D ⊆ x ∩ y ∩ z` cannot contain `S`, and `D ∥ S` would give the copy `D ⊂ x, y` with `S`. So `D ⊆ S`, for every such `D`, and `W ⊆ S`. So `W` separates `F`. ∎

**Lemma B** (`lemB`). *Let `G ≠ ∅` be a member such that `G + i` is not a member, and suppose that every member that strictly contains `G` contains `i`. Then there are members `v ⊂ q` and `z` with `i ∈ v ⊆ G + i`, and `q, z, G` is a 3-antichain.*

*Proof.* Let `X = G + i`. A member `w ∥ X` satisfies `w ∥ G`: `w ⊆ G` is impossible, and if `w ⊋ G`, then `i ∈ w` and `X ⊆ w`. As `v`, `X` would put `G` below two members of a 3-antichain. As `z`, `X` could be replaced by `G`. So `X` is `p`, with `v ⊂ X`, `v ⊂ q`, and `z`. Then `q, z ∥ G`. If `i ∉ v`, then `v ⊆ G` and `G` could replace `X`. ∎

**Lemma D** (`lemD`). *Let `i ∈ S ∈ F` and let `S − i` be not a member. Then some member `u ⊊ S` contains `i`, or some member `w` contains `S − i` and not `i`.*

*Proof.* Suppose not. Let `X = S − i`. If a member `w ∥ X`, then `w ∥ S`: `S ⊆ w` is impossible, and `w ⊊ S` would contain `i`. A member that contains `X` contains `S`. So `S` can replace `X` in the copy, whatever its place. ∎

## 3. The vector `a` is not zero on any nonempty member

Suppose that Theorem 2 fails: `a(S) = 0` for every member `S ≠ [n]`, and `a ≠ 0`.

**Lemma C** (`lemC`). *`a` is not zero on any nonempty member.*

*Proof.* Suppose it is, and let `A` be a largest member with `a = 0` on `A`. Then `A ≠ [n]`.

(1) *For every `i` with `a_i ≠ 0` some member `S ⊋ A` misses `i`.* Suppose not. If `A + i = [n]`, every member `S ≠ [n]` misses `i`, since otherwise `a(S) = a_i ≠ 0`; so all are inside `A`, which separates `F`. If `A + i ≠ [n]`, it is not a member, because `a(A + i) = a_i ≠ 0`. By Lemma B some member `v` has `i ∈ v ⊆ A + i`, and `a(v) = a_i ≠ 0`, a contradiction.

(2) Let `C` be a minimal member among those strictly above `A`. If all of them contain `C`, then `a = 0` on `C` by (1), against the choice of `A`. So there is another minimal one, `D ∥ C`. By Lemma A no member is incomparable to both, so by (1) `a = 0` on `C ∩ D`. By the choice of `A`, `a ≠ 0` somewhere on `D`.

(3) Let `G` be a largest member with `C ⊆ G`, `D ⊄ G` and `a = 0` on `G ∩ D`. *There is `j ∈ D` with `a_j ≠ 0` that lies in every member strictly above `G`.* The members `⊇ C`, `⊉ D` form a chain, by Lemma A with `D`. If there is one above `G`, take `j` in the next one, `G'`: `a ≠ 0` somewhere on `G' ∩ D` by the choice of `G`. Every member above `G` contains `D` or `G'`. If there is none, any `j ∈ D` with `a_j ≠ 0` will do.

(4) `j ∉ G`. If `G + j = [n]`, then `D ⊆ G + j` and `a(D) = a_j ≠ 0`, impossible. So `G + j` is not a member, since `a(G + j) = a_j`. Take `v`, `q`, `z` from Lemma B. By Lemma A, `q` does not contain `C` or `D`, since `A` would be below `q` and `G`. Also `q ⊄ C`, because `q ⊄ G`. By (2) `q` is comparable to `C` or `D`, so `q ⊆ D`. So `v ⊆ D ∩ (G + j)` and `a(v) = a_j ≠ 0`, a contradiction. ∎

**Consequence** (`memberless`). *Let `X ≠ [n]` be a set on which `a ≤ 0`. Then `X` contains no nonempty member*, because `a` would be zero on it. If `X ≠ ∅`, then `X` is not a member, and it is not the `p` of a copy: it is the `v` or the `z`. The same is true for `−a`. This is what makes the vector useful: it gives many sets with only two possible places.

**Remark** (`cover`). *If `M` is a set with `a(M) = 0`, `p` is a member with `a(p) = 0` that contains all points of `M` with `a ≤ 0`, and `a = 0` on `p ∖ M`, then `M ⊆ p`*: the sum of `a` over `M ∖ p` is zero and its terms are positive.

## 4. Frames

A **frame** is a nonempty member `T` such that `a = 0` outside `T` and the members incomparable to `T` form a chain `𝒦`. `[n]` is a frame. Let `T` be a minimal one. Every member is inside `T`, contains `T`, or belongs to `𝒦`. A *part* is a member strictly inside `T`.

**Step 1** (`lem10`). *No part contains all the parts.*
Let `T = [n]`. A nonempty part that contains all the others would separate `F`. If `∅` were the only part, then `F = {∅, [n]}`, and a one-point set could not complete a copy.
Let `T ≠ [n]`, and let the part `M` contain all the others. Let `x ∈ T ∖ M` and suppose `X = M + x ≠ T`. A member `∥ X` is `∥ T`, so it is in `𝒦`. As `z` or `p`, `X` would be incomparable to two incomparable members of the chain `𝒦`. As `v`: `z ∈ 𝒦`; `p` and `q` are not parts, and not in `𝒦`, because they are incomparable to `z`; so both contain `T`, against Lemma A.
So `T = M + x`. Then `a_x = a(T) − a(M) = 0`. If `M = ∅`, `a = 0` on `T`, against Lemma C. If not, `M` is a smaller frame.

**Step 2** (`lem11`). *Some nonempty member is below two incomparable parts.* Suppose not.

*Case `T = [n]`.* We may suppose `a([n]) ≤ 0`. Let `X = {a ≤ 0}`. There is a nonempty part by Step 1, `a` is not zero on it and its sum is zero. So `X ≠ ∅` and `X ≠ [n]`. If `X` is the `z`, two incomparable members (parts) have a common nonempty member below. If it is the `v`, let `p ⊇ X`. Outside `p` we have `a > 0`, and the sum there is `a([n]) − a(p) ≤ 0`. So `p = [n]`, impossible.

*Case `T ≠ [n]`.* First let `X = T ∩ {a ≤ 0}`. It is not the `v`: `p` and `q` would contain `T` by the Remark, against Lemma A. So it is the `z`, with `v ⊂ p, q`. They do not contain `T`, are not both parts, and not both in `𝒦`. So some `K ∈ 𝒦` has the property

(Φ) *there are a member `v ≠ ∅` and a part `q` with `v ⊆ K`, `v ⊆ q`, `q ⊄ K`.*

Let `K` be the smallest set in `𝒦` with (Φ), and let `R ⊇ q` be a maximal part. Every part is inside `R` or inside `K`; otherwise a part `S` would form a 3-antichain `K, R, S` with `v` below `K` and `R`. By Step 1 there is a part `M ⊄ R`, and so `M ⊆ K`.

Let `X = K ∩ T ∩ {a ≤ 0}`. It is not empty, because `a(K) = 0`, `a` is not zero on `K`, and `a = 0` outside `T`. As the `z`: as before, some `p ∈ 𝒦` has (Φ) and does not contain `X`. But `K ⊆ p` by the choice of `K`. So `X` is the `v`, with `X ⊂ p, q'`. We claim that `M ⊆ p` or `X ⊆ R`. If `p ⊇ T` or `p ⊇ K`, then `M ⊆ p`. If `p ⊆ K`, then `K ∩ T ⊆ p` by the Remark, and `M ⊆ p`. The other possibility is a part `p ⊆ R`, and `X ⊆ R`. The same holds for `q'`, and by Lemma A they cannot both contain `M`. So `X ⊆ R`.
With `−a` instead of `a` we get `K ∩ T ∩ {a ≥ 0} ⊆ R`. So `M ⊆ K ∩ T ⊆ R`, a contradiction.

**Step 3** (`lem12`). *There are two parts `P ∥ Q` such that every part is inside `P` or inside `Q`, `P ∪ Q = T`, some nonempty member is in both, and every set in `𝒦` contains `P`.*
Let `b ≠ ∅` be below the incomparable parts `x`, `y`. Let `P ⊇ x` be a maximal part. If `y ⊄ P`, let `Q ⊇ y` be a maximal part. If `y ⊆ P`, let `Q ⊄ P` be a maximal part, from Step 1; by Lemma A it is comparable to `x` or `y`, and it is not inside them, so `b ⊂ Q`. By Lemma A for `b ⊂ P, Q`, every part is inside `P` or `Q`, and every set in `𝒦` contains `P` or `Q`. If `X = P ∪ Q ≠ T`, then `X` is not a member; as in Step 1 it is not `z` or `p`, and it is not `v`, by Lemma A for `P`. So `P ∪ Q = T`, and no set in `𝒦` contains both `P` and `Q`. If one contained only `P` and another only `Q`, the larger would contain both. So we may suppose that all contain `P`.

**Step 4.** *The set `C`.* Let `C` be a smallest member with `C ⊆ P`, `C ⊄ Q` that contains a nonempty member `b ⊆ Q`; `P` is one. A member `S ⊆ P`, `S ⊄ Q` is `∥ Q`, so by Lemma A for `b ⊂ C, Q` it is comparable to `C`. Also:
(∗) *a member that is not inside `Q` contains `C` or is inside `C`.* (If it contains `T` or is in `𝒦`, it contains `C`. If it is a part, it is inside `P`.)

**Step 5.** *Every member strictly inside `C` is inside `Q`.* Suppose not, and let `u ⊊ C`, `u ⊄ Q` be a maximal member strictly inside `C`. By the choice of `C`, `u` contains no nonempty member that is inside `Q`. Let `x ∈ u ∖ Q`. We may suppose `a_x ≤ 0`. Let `X = (C ∩ {a < 0}) ∪ (u ∩ {a = 0})`. So `x ∈ X`, `X ⊆ C` and `X ⊄ Q`.
*As the `v`,* with `X ⊂ p, q`: by (∗) `p` contains `C` or is strictly inside `C`. In the second case, the sum of `a` over `C ∖ p` is zero and its terms are `≥ 0`, so `a = 0` on `C ∖ p`, and `u ⊆ p`, because `u ∩ {a = 0} ⊆ X`. So `p = u`. The same for `q`. By Lemma A they do not both contain `C`, and in the other cases `p` and `q` are comparable.
*As the `z`,* with `v ⊂ p, q`: no set in `𝒦` and no set that contains `T` is `∥ X`. So `p` and `q` are parts. Then `v ⊆ Q`: if not, `p, q ⊆ P`, and `p, q, Q` is a 3-antichain with `v` below `p` and `q`. So `v ⊄ u`, and `u ⊄ v`. If `u ⊆ p`, then `p ⊄ Q`, `p ⊆ P` and `p ⊇ v`, so `C ⊆ p` by the choice of `C`, and `X ⊆ p`, impossible. `p ⊆ u` would give `v ⊆ u`. So `u` is incomparable to `v`, `p` and, in the same way, `q`. That is a copy of `V̂`.

**Step 6.** *`C = Y + x` with `Y = C ∩ Q` a member.* Let `k ∈ C` with `C − k ⊄ Q`. By Step 5, `C − k` is not a member. By Lemma D some member `u ⊊ C` contains `k`, and then `k ∈ Q` by Step 5; or some member `w ⊇ C − k` misses `k`. In the second case `w` does not contain `C`, so by (∗) `w ⊆ C` and `w = C − k`, impossible. So `C − k ⊄ Q` implies `k ∈ Q`. For `x ∈ C ∖ Q` this says `C − x ⊆ Q`, so `Y = C − x`.
Suppose that `Y` is not a member. A member `w ∥ Y` is `∥ C`: if `w ⊊ C`, then `w ⊆ C ∩ Q = Y`. As the `v`, `Y` puts `b` below two members of a 3-antichain. As the `z`, with `v ⊂ p, q`: if `b ⊆ p`, then `b` is below `p` and `C` in the 3-antichain `p, q, C`; the same for `q`; and if neither, `b` can replace `Y`. As the `p`, with `v ⊂ Y, q` and `z`: `v` is below `q` and `C` in the 3-antichain `q, z, C`. All are impossible.

**Step 7.** *`a = 0` on `P ∖ Q`.* First, `a_x = a(C) − a(Y) = 0`. Let `j ∈ P ∖ Q`, `j ∉ C`. Let `S` be a largest member with `C ⊆ S ⊆ P` and `j ∉ S`. If `S + j` is a member, `a_j = 0`. If not, every member strictly above `S` contains `j`: the sets in `𝒦` and those that contain `T` do, and a part above `S` is not inside `Q`, so it is inside `P`, and `S` is the largest. Take `v`, `q`, `z` from Lemma B. As `j ∈ q`, `q ⊄ Q`. If `Q ⊆ q`, then `q` is not a part, so it contains `P ⊇ S`, impossible. So `S, Q, q` is a 3-antichain with `b` below `S` and `Q`, against Lemma A.

**Step 8** (`no_frame`). *`Q` is a smaller frame.* `a = 0` outside `T` and on `P ∖ Q = T ∖ Q`. Let `S ∥ Q`. If `S` is a part, it is inside `P`, and by Steps 4 and 5 it contains `C`. If not, `S ∈ 𝒦` and it contains `P`. Two members of the first kind are comparable, by Lemma A for `b` below `Q` and one of them. A member of the first kind is inside every one of the second. And `𝒦` is a chain. So the members incomparable to `Q` form a chain.

This contradicts the choice of `T`, and proves Theorem 2. ∎

## 5. Checks and limits

- Lean checks both theorems against the general definition of a `P`-saturated family (`PosetSaturation.Saturated`, with order embeddings), for a four-point poset defined in the file.
- Independent of the proof: the smallest size is `n + 2` for `n = 2, 3, 4` by exhaustive search from the definition (`scripts/diamond/vhat_exact.py`). All `V̂`-saturated families for `n = 3, …, 6` span `ℚⁿ` (SAT solver, session 265).
  In about 15 million random saturated families, `n = 2, …, 6` (0.28 million for `n = 6`), the smallest size was `n + 2` and Theorem 2 never failed (`scripts/diamond/vhat_random.c`).
- The smallest families are not classified here. For `n = 4` there are two up to permutation: the one in Section 1 and `∅, 1, 123, 124, 134, 1234`.
- Literature searched on 2026-12-26 (what was and was not reachable: `notes/poset-span.md`): no other proof of the value `n + 2` found. That does not show that none exists.

## References

[1] M.-R. Ivan and S. Jaffe, *The bounded-linear dichotomy holds for all 4 point posets*, arXiv:2610.06527 (5 October 2026). Read on 2026-12-26: Theorem 9 (the bounds) and Section 5 (the quotation).
