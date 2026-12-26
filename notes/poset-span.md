# Do saturated families span? A conjecture for every poset, and the poset "V and a point" (session 265)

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

## The poset `V̂` = "V and an isolated point" (`v < p, q`; `z` incomparable to the three)

arXiv:2610.06527 (October 2026) proves `n/2 + 2 ≤ sat*(n, V̂) ≤ n + 2` and conjectures `n + 2`. `∅` and `[n]` are in every saturated
family, so **if the members span, `sat*(n, V̂) ≥ n + 1`**. The paper has no linear algebra.

**Checked:** the members span for every saturated family with `n = 3, 4, 5, 6` (complete, 1 089 hyperplanes for `n = 6`), so
`sat*(n, V̂) ≥ n + 1` for those `n`. In about 65 000 random families (`n = 3..6`), rank `n` and at least `n + 2` members always.

**What is proved by hand** (session 265; not in Lean, not reviewed; each lemma checked on random families by
`scripts/diamond/vhat_structure.py`, 0 failures). `F` is `V̂`-saturated, "member" means member of `F`.

0. **Reduction.** If a set `T ≠ ∅, [n]` is comparable to every member, then `{S ⊆ T}` and `{S∖T : S ⊇ T}` are saturated on `T` and its
   complement (the incomparability graph of `V̂` is the path `v z p q`, connected, so a copy lies on one side of `T`). By induction assume
   there is no such `T` (`F` is *inseparable*). For `n ≤ 2` there is no copy at all and `F` is everything.
1. **Lemma A.** No nonempty member is below two members of a 3-antichain `x, y, z` of members. *Proof.* Below two means below the third
   (no copy of `V̂`). Let `T = x ∩ y ∩ z`, `𝒟` the members inside `T` and `W = ∪𝒟`. A member `S ⊄ T` contains one of the three, hence
   `W`; or it is below at most one, so incomparable to two of them, and then each `D ∈ 𝒟` is comparable to `S`, so `D ⊆ S`. So `W` is comparable to
   every member, against inseparability. ∎
2. **Lemma B.** Let `G ≠ ∅` be a member and `X = G ∪ {i}` not a member. Then some member `E ⊋ G` misses `i`, or some member `v` has
   `i ∈ v ⊆ G ∪ {i}`. *Proof.* `X` completes a copy. As `v`: `G` is below two of a 3-antichain, against A. As the isolated point: `G` is
   comparable to one of the other three, all incomparable to `X`, so one of them contains `G` and not `i`. As `p`, with `v ⊂ X`, `v ⊂ q`: if
   `i ∉ v` then `v ⊆ G`, so `z ∥ G`, and `q ⊋ G` because there is no copy with `G`. ∎
3. **Lemma C.** If `a(S) = 0` for all members and `a = 0` on some nonempty member, then `a = 0`. So **`ℚⁿ = span F + ℚ^M` for every nonempty
   member `M`**. *Proof.* Let `A` be a largest member inside `{a = 0}` and suppose `a ≠ 0`. For `a_i ≠ 0`, a `v` as in B would have `a(v) = a_i`; so
   some member above `A` misses `i`. By A the members above `A` have width ≤ 2. If there is one smallest, it misses every `i` with
   `a_i ≠ 0`, against the choice of `A`. So there are two, `C` and `D`, `a = 0` on `C ∩ D`, `a ≠ 0` somewhere on each, and every member is
   comparable to `C` or `D`. The members `⊇ C`, `⊉ D` form a chain. Let `G` be the largest of them with `a = 0` on `G ∩ D`. Choose `j ∈ D`, `a_j ≠ 0`, in the next set
   of the chain if there is one: every member above `G` contains `j`. So B gives `j ∈ v ⊆ G ∪ {j}`. In its proof `v ⊂ q` and `z`, `q`, `G` is a
   3-antichain (else `z ⊋ G` misses `j`). `q` is comparable to `C` or `D`. `q ⊂ C` gives `q ⊂ G`; `q ⊇ C` or `q ⊇ D` puts `A` below `q` and `G`, against A. So
   `v ⊂ q ⊂ D`, and `a(v) = a_j ≠ 0`. ∎
4. **No branching.** Call a nonempty member *branching* if it is below two incomparable members. If there is none, the members span:
   for a minimal member `M` with `a ≠ 0` on `M`, the set `X = {a < 0} ∪ (M ∩ {a = 0})` contains no nonempty member, so it is not `p`; as `v` it
   puts `M` below two members of a 3-antichain; as the isolated point it needs a branching member. So `a = 0` on `M`; use C.
5. **Structure with branching.** If there is a branching member, `F∖{[n]}` has exactly two maximal members `P`, `Q`; `P ∪ Q = [n]`; a nonempty member is
   branching if and only if it is inside `I = P ∩ Q`. For `j ∉ P`: `P = [n]∖{j}`, or some member `v` has `j ∈ v ⊆ Q`, `v∖{j} ⊆ I`. Hence it is
   enough to show `a = 0` on `I`, and `a(I) = a(P) + a(Q) − a([n]) = 0`.
   *Proof.* Let `T` be a largest branching member. Two members `C ∥ D` are smallest above it, not branching, so the members above `C` form a
   chain, and those above `D` too. Let `P` be the last one above `C` and not above `D`, and `Q` the same with `C`, `D` exchanged. Then `P ∥ Q`, and by A
   every member is comparable to `P` or `Q`; the members strictly above `P` or `Q` are above both and form a chain. The smallest of these is comparable to every member, so it
   is `[n]`. Let `b` be branching, below `x ∥ y`, and suppose `b ⊂ P`, `b ⊄ Q`. If `x` is not inside `P`, it is `[n]`, comparable to `y`. So `x, y ⊂ P`, and `x, y, Q`
   is a 3-antichain with `b` below two, against A. For `j ∉ P` use B with `G = P`: only `[n]` is above `P`, so `v` exists; `v ⊄ P` gives `v ⊆ Q`. ∎
6. **Lemma D** (every saturated `F`). If `i ∈ S ∈ F` and `X = S∖{i}` is nonempty and not a member, then a member `u ⊊ S` contains `i`, or a member `w`
   has `w ∩ S = X`. *Proof.* `X` completes a copy. As the isolated point: `S` is comparable to one of the other three, which is not above `S`, so it is `u`.
   As `p`: `S` cannot replace `X`, so `q ⊂ S` or `z ⊂ S`, and that one is `u`. As `v`: if `z ⊂ S`, `u = z`; if not, `p` and `q` cannot both contain `S`, and
   one that does not is `w`. ∎
7. **Lemma E.** Let `q ⊆ P`, `q ⊄ Q` be a member containing a branching member `b`. The members above `q` form a chain, and each `j ∈ P∖(Q ∪ q)` enters it
   alone (`S`, `S ∪ {j}` both members). So `a_j = 0` for those `j`. *Proof.* Let `S` be the largest member of the chain without `j`. If `S ∪ {j}` is not a
   member, B gives `j ∈ v ⊆ S ∪ {j}`, and in its proof `v ⊂ q'` with `q', z, S` a 3-antichain. As `b ⊂ S, Q`, A says that `q'` is comparable to `Q`, so `v ⊂ q' ⊆ Q`, but
   `j ∉ Q`. ∎

8. **One good side is enough.** Let there be a branching member. The members inside `P`, not inside `Q`, that contain a branching member form a chain (A); let `C` be the
   smallest and `b ⊂ C` branching. *If some largest member `u ⊊ C` is not branching, then `a = 0`.* The same for `D`, with `P` and `Q` exchanged.
   *Proof.* If `a = 0` on `u`, use C. If not, let `X = (C ∩ {a < 0}) ∪ (u ∩ {a = 0})`. Changing the sign of `a` if necessary, `X ⊄ Q`. By C we may assume that `X`
   contains no nonempty member, so `X` is not `p`. As `v`: the two members above `X` are not inside `Q`, so by A they are comparable to `C`, and both are strictly inside `C` (`b` is not below
   two of a 3-antichain). They contain `C ∩ {a < 0}` and `a(C) = 0`, so they contain `u`, against the choice of `u`. As the isolated point, with `v ⊂ p, q`: `v` is branching, so it is not inside `u`,
   and `u ⊄ v`; so `u ⊊ p`, say. The members above `u` form a chain, so `p ⊇ C ⊇ X`, a contradiction. ∎
9. **The other possibility.** *If all the largest members `⊊ C` are branching, then `C = b₀ ∪ {i}` with `b₀ = C ∩ Q` a member, every member strictly inside `C` is inside `b₀`, and every
   member `⊆ P`, `⊄ Q` contains `C`.* *Proof.* Let `Y = C ∩ Q`. For `k ∈ C` with `C∖{k} ⊄ Q`, D and the argument of 8 give a member `⊊ C` that contains `k`, so `k ∈ Y`. Hence `C∖Q` is one point and
   the largest members `⊊ C` cover `Y`. Suppose `Y` is not a member. As `v`: against A. As the isolated point: each of them is below `p` or `q`, not all below the same one; one is below `q` and `C`, so
   `p` is comparable to `q` or `C`, false. As `p`: `v` is inside one of them, `b₁`; then `b₁ ⊂ q`, and `z` is comparable to `q` or `C`, false. The last claim is A for `b₀ ⊂ C, Q`. ∎

**The gap.** What is left: 9 holds on both sides, `C = b₀ ∪ {i}` and `D = b₁ ∪ {j}`. Then `b₀ ≠ b₁` (if not, `b₀` is comparable to every member), `a = 0` outside `I` (Lemma E), and every member is inside `I`, or
contains `C`, or contains `D`. Two cases:
- `b₀` and `b₁` are incomparable and are both largest among the branching members (example, `n = 5`: `b₀ = 24`, `b₁ = 14`, `C = 245`, `D = 134`, `F = ∅, 1, 2, 4, 14, 24, 134, 245, 1234, 1245, 12345`); or
- there is a single largest branching member `T`, and it contains `b₀` and `b₁` (a branching member strictly above `b₀` is comparable to every branching member, by A for `b₀` below it and `C`).

To show in both: `a = 0` on some member. In all 266 random families of this kind (`n = 5, 6`) the members inside each largest branching member `T` do span `ℚ^T`, which would be enough by C.
FAILED: to get that by induction because `{S ∈ F : S ⊆ T}` is saturated on `T`. True in 169 of 198 families of the second case, false in 29 (`n = 6`, for example `T = 2456` in
`∅, 2, 4, 6, 26, 46, 126, 246, 1256, 2456, 12456, 23456, 123456`).

## Next steps

1. Close the gap: both cases are small and explicit. Someone should also reread steps 0–9, written in one session. Then write `V̂` in Lean; `ErdosResearch/PosetSaturationSpan.lean` has the general definitions.
2. Try to break the conjecture: 6 points with `n = 6`, 7 points with `n = 5`. A counterexample would also be worth writing down.
3. Look for the general argument: from a saturated family inside `{a = 0}` build one that does not separate two points.
