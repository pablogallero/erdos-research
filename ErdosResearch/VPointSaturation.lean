module
public import ErdosResearch.PosetSaturationSpan
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith

/-!
# The saturation number of "`V` and an isolated point" is `n + 2`

Let `V̂` be the poset with `v < p`, `v < q` and a point `z` incomparable to the other three. A family `F` of
subsets of `[n]` is *`V̂`-saturated* if it has no induced copy of `V̂`, but adding any other set creates
one. Ivan and Jaffe (arXiv:2610.06527, October 2026) prove that the smallest such families have between
`n / 2 + 2` and `n + 2` members for `n ≥ 2`, and write that they strongly believe in `n + 2`. This file
proves it:

* `isLeast_card_saturated`: for `n ≥ 2` the smallest size is exactly `n + 2`;
* `isLeast_card_saturated_dual`: the same for the dual poset;
* `Insep.eq_zero`, the main step: if no set but `∅` and `[n]` is comparable to every member, and the sum of
  `a : [n] → ℚ` is `0` over every member but `[n]`, then `a = 0`. So the members other than `∅` and `[n]`
  already span `ℚⁿ`, and there are at least `n` of them.

**The proof.** Suppose that no set separates `F` in this sense and that `a ≠ 0`.
Lemma A (`lemA`): no nonempty member is below two members of a 3-antichain.
Lemma C (`lemC`): `a` is not zero on any nonempty member.
A *frame* (`Frame`) is a nonempty member `T` such that `a = 0` outside `T` and the members incomparable to
`T` form a chain; `[n]` is one. Let `T` be a smallest frame. It has exactly two maximal members `P`, `Q`
strictly inside, `P ∪ Q = T`, and all the members incomparable to `T` contain the same one, say `P`
(`lem10`, `lem11`, `lem12`). Then `a = 0` on `P ∖ Q` and the members incomparable to `Q` form a chain, so
`Q` is a smaller frame (`no_frame`), a contradiction.

The steps come from adding one set `X` to `F` and looking at its place in the new copy, where `X` is made of
points with `a < 0` and points with `a = 0`: such a set contains no nonempty member. The reduction to
families that nothing separates, and the upper bound, are in the paper of Ivan and Jaffe; the rest of
their proof is not used. Álex Lidón Murcia published a proof of the same theorem, also in Lean, some days
before this one (github.com/73is37backwards/loose-ends, December 2026); the two are independent. The text version is `paper/vhat-saturation-draft.md`.
-/

@[expose] public section

namespace VPoint

open Finset

variable {α : Type*} [DecidableEq α] {E : Finset α} {F : Finset (Finset α)}

/-- Two sets are incomparable: neither contains the other. -/
def Inc (A B : Finset α) : Prop := ¬ A ⊆ B ∧ ¬ B ⊆ A

omit [DecidableEq α] in
theorem Inc.symm {A B : Finset α} (h : Inc A B) : Inc B A := ⟨h.2, h.1⟩

/-- `F` is a saturated family of subsets of `E` for the poset "`V` and an isolated point": it has no
members `v ⊂ p, q` and `z` with `p, q` incomparable and `z` incomparable to the three; and every other
subset `X` of `E` is one of the four sets of such a copy, with three members. -/
structure Sat (E : Finset α) (F : Finset (Finset α)) : Prop where
  sub : ∀ S ∈ F, S ⊆ E
  free : ∀ v ∈ F, ∀ p ∈ F, ∀ q ∈ F, ∀ z ∈ F,
    v ⊆ p → v ⊆ q → Inc p q → Inc z v → Inc z p → Inc z q → False
  comp : ∀ X ⊆ E, X ∉ F →
    (∃ p ∈ F, ∃ q ∈ F, ∃ z ∈ F, X ⊆ p ∧ X ⊆ q ∧ Inc p q ∧ Inc z X ∧ Inc z p ∧ Inc z q) ∨
    (∃ v ∈ F, ∃ p ∈ F, ∃ q ∈ F, v ⊆ p ∧ v ⊆ q ∧ Inc p q ∧ Inc X v ∧ Inc X p ∧ Inc X q) ∨
    (∃ v ∈ F, ∃ q ∈ F, ∃ z ∈ F, v ⊆ X ∧ v ⊆ q ∧ Inc X q ∧ Inc z v ∧ Inc z X ∧ Inc z q)

/-- No proper nonempty subset of `E` is comparable to every member. -/
def Insep (E : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ X ⊆ E, X ≠ ∅ → X ≠ E → ∃ S ∈ F, Inc X S

/-! ### Sums -/

theorem zero_of_sum {a : α → ℚ} {S M : Finset α} (hS : ∑ i ∈ S, a i = 0) (hM : ∑ i ∈ M, a i = 0)
    (h1 : ∀ x ∈ M, x ∉ S → 0 ≤ a x) (h2 : ∀ x ∈ S, x ∉ M → a x ≤ 0) :
    ∀ x ∈ M, x ∉ S → a x = 0 := by
  have e1 := sum_inter_add_sum_sdiff M S a
  have e2 := sum_inter_add_sum_sdiff S M a
  rw [inter_comm] at e2
  have p1 : ∀ x ∈ M \ S, 0 ≤ a x := fun x hx => h1 x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  have p2 : ∑ x ∈ S \ M, a x ≤ 0 :=
    sum_nonpos fun x hx => h2 x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  have p3 := sum_nonneg p1
  have p4 := (sum_eq_zero_iff_of_nonneg p1).1 (by linarith)
  exact fun x hx hxS => p4 x (mem_sdiff.2 ⟨hx, hxS⟩)

omit [DecidableEq α] in
theorem exists_neg {a : α → ℚ} {M : Finset α} (hM : ∑ i ∈ M, a i = 0) {x : α} (hx : x ∈ M)
    (hax : a x ≠ 0) : ∃ y ∈ M, a y < 0 := by
  by_contra hcon
  push Not at hcon
  exact hax ((sum_eq_zero_iff_of_nonneg hcon).1 hM x hx)

omit [DecidableEq α] in
theorem memberless {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0)
    (hne : ∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) {X : Finset α} (hXE : ¬ E ⊆ X)
    (hX : ∀ x ∈ X, a x ≤ 0) :
    ∀ S ∈ F, S ⊆ X → S = ∅ := by
  intro S hS hSX
  by_contra h0
  obtain ⟨x, hx, hax⟩ := hne S hS h0
  exact hax ((sum_eq_zero_iff_of_nonpos fun y hy => hX y (hSX hy)).1 (ha S hS fun h1 => hXE (h1 ▸ hSX)) x hx)

/-- If `i` is the only point of `v` outside `G`, and `a = 0` on `v ∩ G`, then `a i` is the sum over `v`. -/
theorem sum_eq_single' {a : α → ℚ} {v G : Finset α} {i : α} (hi : i ∈ v) (hv : v ⊆ insert i G)
    (h0 : ∀ x ∈ v, x ∈ G → a x = 0) : ∑ x ∈ v, a x = a i :=
  sum_eq_single_of_mem i hi fun x hx hxi => h0 x hx ((mem_insert.1 (hv hx)).resolve_left hxi)

/-! ### The lemmas on copies -/

/-- **Lemma A.** No nonempty member is below two members of a 3-antichain. -/
theorem lemA (h : Sat E F) (hi : Insep E F) {v x y z : Finset α} (hv : v ∈ F) (hx : x ∈ F)
    (hy : y ∈ F) (hz : z ∈ F) (hv0 : v ≠ ∅) (hxy : Inc x y) (hxz : Inc x z) (hyz : Inc y z)
    (hvx : v ⊆ x) (hvy : v ⊆ y) : False := by
  have third : ∀ {D x y z : Finset α}, D ∈ F → x ∈ F → y ∈ F → z ∈ F → Inc x y → Inc x z →
      Inc y z → D ⊆ x → D ⊆ y → D ⊆ z := by
    intro D x y z hD hx hy hz hxy hxz hyz hDx hDy
    by_contra hDz
    exact h.free D hD x hx y hy z hz hDx hDy hxy
      ⟨fun hzD => hxz.2 (hzD.trans hDx), hDz⟩ hxz.symm hyz.symm
  have hvz := third hv hx hy hz hxy hxz hyz hvx hvy
  let W := (F.filter (· ⊆ x ∩ y ∩ z)).sup id
  have hW : ∀ D ∈ F, D ⊆ x → D ⊆ y → D ⊆ z → D ⊆ W := fun D hD h1 h2 h3 =>
    le_sup (f := id) (mem_filter.2 ⟨hD, subset_inter (subset_inter h1 h2) h3⟩)
  have hWI : W ⊆ x ∩ y ∩ z := Finset.sup_le fun D hD => (mem_filter.1 hD).2
  have hWx : W ⊆ x := hWI.trans (inter_subset_left.trans inter_subset_left)
  have hWy : W ⊆ y := hWI.trans (inter_subset_left.trans inter_subset_right)
  have hWz : W ⊆ z := hWI.trans inter_subset_right
  have hW0 : W ≠ ∅ := fun h0 => hv0 (subset_empty.1 (h0 ▸ hW v hv hvx hvy hvz))
  have hWE : W ≠ E := fun h0 => hxy.2 ((h.sub y hy).trans (h0 ▸ hWx))
  obtain ⟨S, hS, hWS⟩ := hi W (hWx.trans (h.sub x hx)) hW0 hWE
  have key : ∀ {x y : Finset α}, x ∈ F → y ∈ F → Inc x y → Inc S x → Inc S y → W ⊆ x → W ⊆ y →
      False := by
    intro x' y' hx' hy' hxy' hSx hSy h1 h2
    refine hWS.1 (Finset.sup_le fun D hD => ?_)
    have hDW : D ⊆ W := le_sup (f := id) hD
    by_contra hDS
    exact h.free D (mem_filter.1 hD).1 x' hx' y' hy' S hS (hDW.trans h1) (hDW.trans h2) hxy'
      ⟨fun hSD => hWS.2 (hSD.trans hDW), hDS⟩ hSx hSy
  have up : ∀ {x : Finset α}, W ⊆ x → ¬ x ⊆ S := fun h1 h2 => hWS.1 (h1.trans h2)
  have hSxy : ¬ (S ⊆ x ∧ S ⊆ y) := fun ⟨h1, h2⟩ =>
    hWS.2 (hW S hS h1 h2 (third hS hx hy hz hxy hxz hyz h1 h2))
  have hSxz : ¬ (S ⊆ x ∧ S ⊆ z) := fun ⟨h1, h2⟩ =>
    hSxy ⟨h1, third hS hx hz hy hxz hxy hyz.symm h1 h2⟩
  have hSyz : ¬ (S ⊆ y ∧ S ⊆ z) := fun ⟨h1, h2⟩ =>
    hSxy ⟨third hS hy hz hx hyz hxy.symm hxz.symm h1 h2, h1⟩
  by_cases h1 : S ⊆ x
  · exact key hy hz hyz ⟨fun h2 => hSxy ⟨h1, h2⟩, up hWy⟩ ⟨fun h2 => hSxz ⟨h1, h2⟩, up hWz⟩ hWy hWz
  · by_cases h2 : S ⊆ y
    · exact key hx hz hxz ⟨h1, up hWx⟩ ⟨fun h3 => hSyz ⟨h2, h3⟩, up hWz⟩ hWx hWz
    · exact key hx hy hxy ⟨h1, up hWx⟩ ⟨h2, up hWy⟩ hWx hWy

/-- **Lemma B.** If every member above `G` contains `i`, and `G ∪ {i}` is not a member, it is the `p` of
a copy `v ⊂ p, q` and `z`, with `i ∈ v`, and `q, z, G` is an antichain. -/
theorem lemB (h : Sat E F) (hi : Insep E F) {G : Finset α} {i : α} (hG : G ∈ F) (hG0 : G ≠ ∅)
    (hiE : i ∈ E) (hX : insert i G ∉ F) (hE : ∀ S ∈ F, G ⊆ S → S = G ∨ i ∈ S) :
    ∃ v ∈ F, ∃ q ∈ F, ∃ z ∈ F,
      i ∈ v ∧ v ⊆ insert i G ∧ v ⊆ q ∧ Inc q z ∧ Inc q G ∧ Inc z G := by
  have hGX : G ⊆ insert i G := subset_insert _ _
  have cl : ∀ w ∈ F, Inc (insert i G) w → Inc w G := fun w hw hXw =>
    ⟨fun hwG => hXw.2 (hwG.trans hGX), fun hGw => by
      rcases hE w hw hGw with rfl | hiw
      · exact hXw.2 hGX
      · exact hXw.1 (insert_subset hiw hGw)⟩
  rcases h.comp _ (insert_subset hiE (h.sub G hG)) hX with
    ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
    ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
  · exact (lemA h hi hG hp hq hz hG0 h3 h5.symm h6.symm (hGX.trans h1) (hGX.trans h2)).elim
  · exact (h.free v hv p hp q hq G hG h1 h2 h3 (cl v hv h4).symm (cl p hp h5).symm
      (cl q hq h6).symm).elim
  · have hqG := cl q hq h3
    have hzG := cl z hz h5.symm
    refine ⟨v, hv, q, hq, z, hz, ?_, h1, h2, h6.symm, hqG, hzG⟩
    by_contra hiv
    exact h.free v hv G hG q hq z hz ((subset_insert_iff_of_notMem hiv).1 h1) h2 hqG.symm h4 hzG h6

/-- **Lemma D.** Let `S ∖ {i}` be not a member. Then a member strictly inside `S` contains `i`, or a
member meets `S` in `S ∖ {i}`. -/
theorem lemD (h : Sat E F) {S : Finset α} {i : α} (hS : S ∈ F) (hiS : i ∈ S)
    (hX : S.erase i ∉ F) :
    (∃ u ∈ F, u ⊆ S ∧ u ≠ S ∧ i ∈ u) ∨ ∃ w ∈ F, S.erase i ⊆ w ∧ i ∉ w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hw⟩ := hcon
  have hXS : S.erase i ⊆ S := erase_subset _ _
  -- a member not inside `X = S ∖ {i}` is not inside `S`, unless it is `S`
  have dn : ∀ w ∈ F, ¬ w ⊆ S.erase i → w ≠ S → ¬ w ⊆ S := fun w hw hwX hwS hwS' =>
    hwX fun x hx => mem_erase.2 ⟨fun hxi => hu w hw hwS' hwS (hxi ▸ hx), hwS' hx⟩
  have cl : ∀ w ∈ F, Inc (S.erase i) w → Inc S w := fun w hw hXw =>
    ⟨fun hSw => hXw.1 (hXS.trans hSw), dn w hw hXw.2 fun h0 => hXw.1 (h0 ▸ hXS)⟩
  rcases h.comp _ (hXS.trans (h.sub S hS)) hX with
    ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
    ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
  · have up : ∀ w ∈ F, S.erase i ⊆ w → S ⊆ w := fun w hw' h => by
      rw [← insert_erase hiS]
      exact insert_subset (hw w hw' h) h
    exact h.free S hS p hp q hq z hz (up p hp h1) (up q hq h2) h3 (cl z hz h4.symm).symm h5 h6
  · exact h.free v hv p hp q hq S hS h1 h2 h3 (cl v hv h4) (cl p hp h5) (cl q hq h6)
  · exact h.free v hv S hS q hq z hz (h1.trans hXS) h2 (cl q hq h3) h4 (cl z hz h5.symm).symm h6

omit [DecidableEq α] in
theorem exMax (F : Finset (Finset α)) (p : Finset α → Prop) {A : Finset α} (hA : A ∈ F) (hp : p A) :
    ∃ M ∈ F, p M ∧ A ⊆ M ∧ ∀ S ∈ F, p S → M ⊆ S → S = M := by
  classical
  obtain ⟨M, hAM, hM⟩ := (F.filter p).exists_le_maximal (mem_filter.2 ⟨hA, hp⟩)
  have hM' := mem_filter.1 hM.1
  exact ⟨M, hM'.1, hM'.2, hAM, fun S hS hpS hMS =>
    (hM.2 (mem_filter.2 ⟨hS, hpS⟩) hMS).antisymm hMS⟩

omit [DecidableEq α] in
theorem exMin (F : Finset (Finset α)) (p : Finset α → Prop) {A : Finset α} (hA : A ∈ F) (hp : p A) :
    ∃ M ∈ F, p M ∧ M ⊆ A ∧ ∀ S ∈ F, p S → S ⊆ M → S = M := by
  classical
  obtain ⟨M, hAM, hM⟩ := (F.filter p).exists_le_minimal (mem_filter.2 ⟨hA, hp⟩)
  have hM' := mem_filter.1 hM.1
  exact ⟨M, hM'.1, hM'.2, hAM, fun S hS hpS hMS =>
    hMS.antisymm (hM.2 (mem_filter.2 ⟨hS, hpS⟩) hMS)⟩

theorem Sat.top_mem (h : Sat E F) : E ∈ F := by
  by_contra hE
  rcases h.comp E subset_rfl hE with
    ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
    ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
  · exact h4.1 (h.sub z hz)
  · exact h4.2 (h.sub v hv)
  · exact h3.2 (h.sub q hq)

theorem Sat.empty_mem (h : Sat E F) : ∅ ∈ F := by
  by_contra hE
  rcases h.comp ∅ (empty_subset _) hE with
    ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
    ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
  · exact h4.2 (empty_subset _)
  · exact h4.1 (empty_subset _)
  · exact h3.1 (empty_subset _)

/-- **Lemma C.** If the sum of `a` is zero over every member and `a = 0` on one nonempty member, then
`a = 0`. -/
theorem lemC (h : Sat E F) (hi : Insep E F) {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0)
    {A₀ : Finset α} (hA₀ : A₀ ∈ F) (hA₀0 : A₀ ≠ ∅) (hA₀a : ∀ x ∈ A₀, a x = 0) :
    ∀ x ∈ E, a x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, hae⟩ := hcon
  obtain ⟨A, hA, hAa, hAA, hAmax⟩ := exMax F (fun S => ∀ x ∈ S, a x = 0) hA₀ hA₀a
  have hA0 : A ≠ ∅ := fun h0 => hA₀0 (subset_empty.1 (h0 ▸ hAA))
  have hAE : A ≠ E := fun h0 => hae (hAa e (h0 ▸ he))
  have ins : ∀ {G : Finset α} {i : α}, G ∈ F → G ≠ E → i ∉ G → a i ≠ 0 → insert i G ≠ E →
      insert i G ∉ F := by
    intro G i hG hGE hiG hai hE hmem
    have := ha _ hmem hE
    rw [sum_insert hiG, ha G hG hGE, add_zero] at this
    exact hai this
  have one : ∀ i ∈ E, a i ≠ 0 → ∃ S ∈ F, A ⊆ S ∧ S ≠ A ∧ i ∉ S := by
    intro i hiE hai
    by_contra hc
    push Not at hc
    have hXE : insert i A ≠ E := by
      -- otherwise every member but `E` is inside `A`, and `A` separates
      intro hXE
      obtain ⟨S, hS, hAS⟩ := hi A (h.sub A hA) hA0 hAE
      have hSE : S ≠ E := fun h0 => hAS.1 (h0 ▸ h.sub A hA)
      have hiS : i ∈ S := by
        by_contra hiS
        exact hAS.2 ((subset_insert_iff_of_notMem hiS).1 (hXE ▸ h.sub S hS))
      exact hai ((sum_eq_single' hiS (hXE ▸ h.sub S hS) fun x _ hx => hAa x hx).symm.trans
        (ha S hS hSE))
    have hXF := ins hA hAE (fun h0 => hai (hAa i h0)) hai hXE
    obtain ⟨v, hv, -, -, -, -, hiv, hvX, -⟩ := lemB h hi hA hA0 hiE hXF fun S hS hAS => by
        by_cases h0 : S = A
        · exact Or.inl h0
        · exact Or.inr (hc S hS hAS h0)
    exact hai ((sum_eq_single' hiv hvX fun x _ hx => hAa x hx).symm.trans (ha v hv fun h0 =>
      hXE ((insert_subset hiE (h.sub A hA)).antisymm (h0 ▸ hvX))))
  obtain ⟨C, hC, ⟨hAC, hCA⟩, -, hCmin⟩ := exMin F (fun S => A ⊆ S ∧ S ≠ A) h.top_mem
    ⟨h.sub A hA, fun h0 => hae (hAa e (h0 ▸ he))⟩
  have hD₀ : ∃ D ∈ F, (A ⊆ D ∧ D ≠ A) ∧ ¬ C ⊆ D := by
    by_contra hall
    push Not at hall
    refine hCA (hAmax C hC (fun x hx => ?_) hAC)
    by_contra hax
    obtain ⟨S, hS, h1, h2, h3⟩ := one x (h.sub C hC hx) hax
    exact h3 (hall S hS ⟨h1, h2⟩ hx)
  obtain ⟨D₀, hD₀, hD₀A, hCD₀⟩ := hD₀
  obtain ⟨D, hD, ⟨hAD, hDA⟩, hDD₀, hDmin⟩ := exMin F (fun S => A ⊆ S ∧ S ≠ A) hD₀ hD₀A
  have hCD : Inc C D := ⟨fun h0 => hCD₀ (h0.trans hDD₀), fun h0 => hCD₀
    (hCmin D hD ⟨hAD, hDA⟩ h0 ▸ hDD₀)⟩
  have cmp : ∀ S ∈ F, Inc C S → Inc D S → False := fun S hS h1 h2 =>
    lemA h hi hA hC hD hS hA0 hCD h1 h2 hAC hAD
  have hCDa : ∀ x ∈ C, x ∈ D → a x = 0 := by
    intro x hxC hxD
    by_contra hax
    obtain ⟨S, hS, h1, h2, h3⟩ := one x (h.sub C hC hxC) hax
    exact cmp S hS ⟨fun h0 => h3 (h0 hxC), fun h0 => h3 (hCmin S hS ⟨h1, h2⟩ h0 ▸ hxC)⟩
      ⟨fun h0 => h3 (h0 hxD), fun h0 => h3 (hDmin S hS ⟨h1, h2⟩ h0 ▸ hxD)⟩
  have hd : ∃ d ∈ D, a d ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hDA (hAmax D hD hc hAD)
  -- the largest member `G ⊇ C`, `⊉ D` with `a = 0` on `G ∩ D`
  obtain ⟨G, hG, ⟨hCG, hDG, hGa⟩, -, hGmax⟩ := exMax F
    (fun S => C ⊆ S ∧ ¬ D ⊆ S ∧ ∀ x ∈ S, x ∈ D → a x = 0) hC ⟨subset_rfl, hCD.2, hCDa⟩
  have hj : ∃ j ∈ D, a j ≠ 0 ∧ ∀ S ∈ F, G ⊆ S → S = G ∨ j ∈ S := by
    by_cases hex : ∃ S ∈ F, G ⊆ S ∧ S ≠ G ∧ ¬ D ⊆ S
    · obtain ⟨S₀, hS₀, hS₀'⟩ := hex
      obtain ⟨G', hG', ⟨hGG', hG'G, hDG'⟩, -, hmin⟩ := exMin F
        (fun S => G ⊆ S ∧ S ≠ G ∧ ¬ D ⊆ S) hS₀ hS₀'
      have hj : ∃ j ∈ G', j ∈ D ∧ a j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hG'G (hGmax G' hG' ⟨hCG.trans hGG', hDG', hc⟩ hGG')
      obtain ⟨j, hjG', hjD, haj⟩ := hj
      refine ⟨j, hjD, haj, fun S hS hGS => ?_⟩
      by_cases h1 : S = G
      · exact Or.inl h1
      by_cases h2 : D ⊆ S
      · exact Or.inr (h2 hjD)
      refine Or.inr (by_contra fun hjS => ?_)
      have i1 : ¬ G' ⊆ S := fun h0 => hjS (h0 hjG')
      have i2 : ¬ S ⊆ G' := fun h0 => hjS (hmin S hS ⟨hGS, h1, h2⟩ h0 ▸ hjG')
      exact lemA h hi hA hG' hS hD hA0 ⟨i1, i2⟩
        ⟨fun h0 => hCD.1 ((hCG.trans hGG').trans h0), hDG'⟩
        ⟨fun h0 => hCD.1 ((hCG.trans hGS).trans h0), h2⟩
        (hAC.trans (hCG.trans hGG')) (hAC.trans (hCG.trans hGS))
    · push Not at hex
      obtain ⟨d, hdD, had⟩ := hd
      refine ⟨d, hdD, had, fun S hS hGS => ?_⟩
      by_cases h1 : S = G
      · exact Or.inl h1
      · exact Or.inr (hex S hS hGS h1 hdD)
  obtain ⟨j, hjD, haj, hjS⟩ := hj
  have hAG : A ⊆ G := hAC.trans hCG
  have hjG : j ∉ G := fun h0 => haj (hGa j h0 hjD)
  have hGE : G ≠ E := fun h0 => hDG (h0 ▸ h.sub D hD)
  have hDE : D ≠ E := fun h0 => hCD.1 (h0 ▸ h.sub C hC)
  have hXE : insert j G ≠ E := fun h0 => haj ((sum_eq_single' hjD (h0 ▸ h.sub D hD)
    fun x hxD hxG => hGa x hxG hxD).symm.trans (ha D hD hDE))
  obtain ⟨v, hv, q, hq, z, hz, hjv, hvX, hvq, hqz, hqG, hzG⟩ := lemB h hi hG
    (fun h0 => hA0 (subset_empty.1 (h0 ▸ hAG))) (h.sub D hD hjD) (ins hG hGE hjG haj hXE) hjS
  have nq : ∀ {B : Finset α}, A ⊆ B → ¬ B ⊆ q := fun hAB h0 =>
    lemA h hi hA hq hG hz hA0 hqG hqz hzG.symm (hAB.trans h0) hAG
  have hqD : q ⊆ D := by
    by_contra h0
    exact cmp q hq ⟨nq hAC, fun h1 => hqG.1 (h1.trans hCG)⟩ ⟨nq hAD, h0⟩
  exact haj ((sum_eq_single' hjv hvX fun x hxv hxG => hGa x hxG (hqD (hvq hxv))).symm.trans
    (ha v hv fun h0 => hDE ((h.sub D hD).antisymm (h0 ▸ hvq.trans hqD))))

/-! ### Frames -/

/-- A *frame*: a nonempty member `T` such that `a = 0` outside `T`, and the members incomparable to `T`
form a chain. -/
structure Frame (E : Finset α) (F : Finset (Finset α)) (a : α → ℚ) (T : Finset α) : Prop where
  mem : T ∈ F
  ne : T ≠ ∅
  zero : ∀ i ∈ E, i ∉ T → a i = 0
  chain : ∀ S ∈ F, ∀ S' ∈ F, Inc S T → Inc S' T → S ⊆ S' ∨ S' ⊆ S

/-- **Step 10.** In a smallest frame no member strictly inside `T` contains all the others. -/
theorem lem10 (h : Sat E F) (hi : Insep E F) (h2 : 2 ≤ E.card) {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0)
    (hne : ∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) {T : Finset α} (hT : Frame E F a T)
    (hmin : ∀ M, Frame E F a M → M ⊆ T → M = T) {M : Finset α} (hM : M ∈ F) (hMT : M ⊆ T)
    (hMT' : M ≠ T) : ∃ S ∈ F, S ⊆ T ∧ S ≠ T ∧ ¬ S ⊆ M := by
  by_cases hTE : T = E
  · subst hTE
    have key : ∀ X S, S ∈ F → Inc X S → X ⊆ T → S ⊆ T ∧ S ≠ T := fun X S hS hXS hXT =>
      ⟨h.sub S hS, fun h0 => hXS.1 (h0 ▸ hXT)⟩
    by_cases hM0 : M = ∅
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
      have hXT : {x} ⊆ T := singleton_subset_iff.2 hx
      by_cases hX : {x} ∈ F
      · exact ⟨{x}, hX, hXT, fun h0 => hxy (mem_singleton.1 (h0 ▸ hy)).symm, by simp [hM0]⟩
      have fin : ∀ S ∈ F, Inc {x} S → ∃ S ∈ F, S ⊆ T ∧ S ≠ T ∧ ¬ S ⊆ M := fun S hS hXS =>
        ⟨S, hS, (key _ S hS hXS hXT).1, (key _ S hS hXS hXT).2, fun h0 =>
          hXS.2 ((subset_empty.1 (hM0 ▸ h0)) ▸ empty_subset _)⟩
      rcases h.comp _ hXT hX with ⟨p, hp, q, hq, z, hz, -, -, -, h4, -, -⟩ |
        ⟨v, hv, p, hp, q, hq, -, -, -, h4, -, -⟩ | ⟨v, hv, q, hq, z, hz, -, -, h4, -, -, -⟩
      · exact fin z hz h4.symm
      · exact fin v hv h4
      · exact fin q hq h4
    · obtain ⟨S, hS, hMS⟩ := hi M hMT hM0 hMT'
      exact ⟨S, hS, (key _ S hS hMS hMT).1, (key _ S hS hMS hMT).2, hMS.2⟩
  have hME : M ≠ E := fun h0 => hMT' (hMT.antisymm (h0 ▸ h.sub T hT.mem))
  by_contra hall
  push Not at hall
  obtain ⟨x, hxT, hxM⟩ := not_subset.1 fun h0 => hMT' (hMT.antisymm h0)
  by_cases hXT : insert x M = T
  · have hax : a x = 0 := by
      have := ha T hT.mem hTE
      rw [← hXT, sum_insert hxM, ha M hM hME, add_zero] at this
      exact this
    by_cases hM0 : M = ∅
    · obtain ⟨y, hy, hay⟩ := hne T hT.mem hT.ne
      rw [← hXT, hM0] at hy
      exact hay (by simpa [mem_singleton.1 (by simpa using hy)] using hax)
    · have up : ∀ S ∈ F, Inc S M → Inc S T := fun S hS hSM => ⟨fun hST => by
        by_cases h1 : S = T
        · exact hSM.2 (h1 ▸ hMT)
        · exact hSM.1 (hall S hS hST h1), fun hTS => hSM.2 (hMT.trans hTS)⟩
      refine hMT' (hmin M ⟨hM, hM0, fun i hiE hiM => ?_, fun S hS S' hS' h1 h2 =>
        hT.chain S hS S' hS' (up S hS h1) (up S' hS' h2)⟩ hMT)
      by_cases hiT : i ∈ T
      · rw [← hXT] at hiT
        rcases mem_insert.1 hiT with rfl | h0
        · exact hax
        · exact absurd h0 hiM
      · exact hT.zero i hiE hiT
  · have hXT' : insert x M ⊆ T := insert_subset hxT hMT
    have hX : insert x M ∉ F := fun h0 => hxM (hall _ h0 hXT' hXT (mem_insert_self _ _))
    have up : ∀ S ∈ F, Inc (insert x M) S → Inc S T := fun S hS hXS => ⟨fun hST => by
      by_cases h1 : S = T
      · exact hXS.1 (h1 ▸ hXT')
      · exact hXS.2 ((hall S hS hST h1).trans (subset_insert _ _)), fun hTS =>
        hXS.1 (hXT'.trans hTS)⟩
    rcases h.comp _ (hXT'.trans (h.sub T hT.mem)) hX with
      ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    · have hzT := up z hz h4.symm
      have top : ∀ p ∈ F, insert x M ⊆ p → Inc z p → T ⊆ p := by
        intro p hp hXp hzp
        by_contra hTp
        have hpT : ¬ p ⊆ T := fun h0 => by
          by_cases h1 : p = T
          · exact hTp (h1 ▸ subset_rfl)
          · exact hxM (hall p hp h0 h1 (hXp (mem_insert_self _ _)))
        rcases hT.chain p hp z hz ⟨hpT, hTp⟩ hzT with h0 | h0
        · exact hzp.2 h0
        · exact hzp.1 h0
      exact lemA h hi hT.mem hp hq hz hT.ne h3 h5.symm h6.symm (top p hp h1 h5) (top q hq h2 h6)
    · rcases hT.chain p hp q hq (up p hp h5) (up q hq h6) with h0 | h0
      · exact h3.1 h0
      · exact h3.2 h0
    · rcases hT.chain q hq z hz (up q hq h3) (up z hz h5.symm) with h0 | h0
      · exact h6.2 h0
      · exact h6.1 h0

/-- The sum over `K ∩ T` is zero. If a member `p` contains the points of `K ∩ T` with `a ≤ 0`, and
`p ∩ T ⊆ K`, then `p` contains `K ∩ T`. -/
theorem cover (h : Sat E F) {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0) {T : Finset α}
    (hT : ∀ i ∈ E, i ∉ T → a i = 0) {K p : Finset α} (hK : K ∈ F) (hKE : K ≠ E) (hp : p ∈ F)
    (hX : (K ∩ T).filter (a · ≤ 0) ⊆ p) (hpK : ∀ x ∈ p, x ∈ T → x ∈ K) : K ∩ T ⊆ p := by
  by_cases hpE : p = E
  · exact hpE ▸ inter_subset_left.trans (h.sub K hK)
  have hs : ∑ i ∈ K ∩ T, a i = 0 := by
    rw [← ha K hK hKE, ← sum_inter_add_sum_sdiff K T a, left_eq_add]
    exact sum_eq_zero fun x hx => hT x (h.sub K hK (mem_sdiff.1 hx).1) (mem_sdiff.1 hx).2
  intro x hx
  by_contra hxp
  have h0 := zero_of_sum (ha p hp hpE) hs (fun y hy hyp => by
    by_contra hneg
    exact hyp (hX (mem_filter.2 ⟨hy, (not_le.1 hneg).le⟩))) (fun y hy hyK => by
    refine (hT y (h.sub p hp hy) fun hyT => hyK (mem_inter.2 ⟨hpK y hy hyT, hyT⟩)).le) x hx hxp
  exact hxp (hX (mem_filter.2 ⟨hx, h0.le⟩))

/-- **Step 11.** In a smallest frame, some nonempty member is below two incomparable members that are
strictly inside `T`. -/
theorem lem11 (h : Sat E F) (hi : Insep E F) (h2 : 2 ≤ E.card) {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0)
    (hne : ∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) {T : Finset α} (hT : Frame E F a T)
    (hmin : ∀ M, Frame E F a M → M ⊆ T → M = T) :
    ∃ b ∈ F, ∃ x ∈ F, ∃ y ∈ F, b ≠ ∅ ∧ b ⊆ x ∧ b ⊆ y ∧ Inc x y ∧
      (x ⊆ T ∧ x ≠ T) ∧ (y ⊆ T ∧ y ≠ T) := by
  by_contra hNB
  let Φ : Finset α → Prop := fun K => Inc K T ∧ ∃ v ∈ F, ∃ q ∈ F, v ≠ ∅ ∧ v ⊆ K ∧ v ⊆ q ∧
    (q ⊆ T ∧ q ≠ T) ∧ ¬ q ⊆ K
  -- a set inside `T` that is the isolated point of a copy
  have tz : ∀ X ⊆ T, ∀ v ∈ F, ∀ p ∈ F, ∀ q ∈ F, v ⊆ p → v ⊆ q → Inc p q → Inc X v → Inc X p →
      Inc X q → ∃ K ∈ F, Φ K ∧ ¬ X ⊆ K := by
    intro X hXT v hv p hp q hq hvp hvq hpq hXv hXp hXq
    have hv0 : v ≠ ∅ := fun h0 => hXv.2 (h0 ▸ empty_subset _)
    have cs : ∀ S, Inc X S → (S ⊆ T ∧ S ≠ T) ∨ Inc S T := fun S hXS => by
      have h1 : ¬ T ⊆ S := fun h0 => hXS.1 (hXT.trans h0)
      by_cases h2 : S ⊆ T
      · exact Or.inl ⟨h2, fun h3 => h1 (h3 ▸ subset_rfl)⟩
      · exact Or.inr ⟨h2, h1⟩
    rcases cs p hXp with h1 | h1 <;> rcases cs q hXq with h2 | h2
    · exact absurd ⟨v, hv, p, hp, q, hq, hv0, hvp, hvq, hpq, h1, h2⟩ hNB
    · exact ⟨q, hq, ⟨h2, v, hv, p, hp, hv0, hvq, hvp, h1, hpq.1⟩, hXq.1⟩
    · exact ⟨p, hp, ⟨h1, v, hv, q, hq, hv0, hvp, hvq, h2, hpq.2⟩, hXp.1⟩
    · rcases hT.chain p hp q hq h1 h2 with h3 | h3
      · exact absurd h3 hpq.1
      · exact absurd h3 hpq.2
  -- a nonempty memberless set inside `T` is either the `v` or the isolated point of a copy
  have cp : ∀ X ⊆ T, X ≠ ∅ → (∀ S ∈ F, S ⊆ X → S = ∅) →
      (∃ p ∈ F, ∃ q ∈ F, ∃ z ∈ F, X ⊆ p ∧ X ⊆ q ∧ Inc p q ∧ Inc z X ∧ Inc z p ∧ Inc z q) ∨
        ∃ K ∈ F, Φ K ∧ ¬ X ⊆ K := by
    intro X hXT hX0 hXm
    rcases h.comp X (hXT.trans (h.sub T hT.mem)) fun h0 => hX0 (hXm X h0 subset_rfl) with
      h1 | ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl h1
    · exact Or.inr (tz X hXT v hv p hp q hq h1 h2 h3 h4 h5 h6)
    · exact absurd (hXm v hv h1 ▸ empty_subset z) h4.2
  have mless : ∀ {a : α → ℚ}, (∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0) →
      (∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) → ∀ M : Finset α, ¬ E ⊆ M.filter (a · ≤ 0) →
      ∀ S ∈ F, S ⊆ M.filter (a · ≤ 0) → S = ∅ := fun ha hne M hM =>
    memberless ha hne hM fun x hx => (mem_filter.1 hx).2
  -- the case `T = E`
  have hTE : T ≠ E := by
    intro hTE
    obtain ⟨S₀, hS₀, -, hS₀T, hS₀0⟩ := lem10 h hi h2 ha hne hT hmin h.empty_mem (empty_subset _)
      hT.ne.symm
    have hS₀E : S₀ ≠ E := hTE ▸ hS₀T
    have hS₀' : S₀ ≠ ∅ := fun h0 => hS₀0 h0.subset
    have main : ∀ a : α → ℚ, (∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0) →
        (∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) → ∑ i ∈ E, a i ≤ 0 → False := by
      intro a ha hne hσ
      obtain ⟨y₀, hy₀, hay₀⟩ := hne S₀ hS₀ hS₀'
      obtain ⟨y, hy, hay⟩ := exists_neg (ha S₀ hS₀ hS₀E) hy₀ hay₀
      have hEX : ¬ E ⊆ E.filter (a · ≤ 0) := fun h0 => hay₀
        ((sum_eq_zero_iff_of_nonpos fun z hz =>
          (mem_filter.1 (h0 (h.sub S₀ hS₀ hz))).2).1 (ha S₀ hS₀ hS₀E) y₀ hy₀)
      rcases cp (E.filter (a · ≤ 0)) (hTE ▸ filter_subset _ _)
        (ne_empty_of_mem (mem_filter.2 ⟨h.sub S₀ hS₀ hy, hay.le⟩)) (mless ha hne E hEX) with
        ⟨p, hp, q, hq, z, hz, h1, h3, h4, -⟩ | ⟨K, hK, hΦ, -⟩
      · have hpE : p ≠ E := fun h0 => h4.2 (h0 ▸ h.sub q hq)
        refine hpE ((h.sub p hp).antisymm fun x hx => ?_)
        by_contra hxp
        have hpos : ∀ y ∈ E \ p, 0 < a y := fun y hy => by
          by_contra h0
          exact (mem_sdiff.1 hy).2 (h1 (mem_filter.2 ⟨(mem_sdiff.1 hy).1, not_lt.1 h0⟩))
        have := sum_pos hpos ⟨x, mem_sdiff.2 ⟨hx, hxp⟩⟩
        have h5 := sum_sdiff (f := a) (h.sub p hp)
        rw [ha p hp hpE] at h5
        linarith
      · exact hΦ.1.1 (hTE ▸ h.sub K hK)
    rcases le_total (∑ i ∈ E, a i) 0 with h0 | h0
    · exact main a ha hne h0
    · refine main (fun i => - a i) (fun S hS hSE => by simp [ha S hS hSE]) (fun S hS hS0 => ?_)
        (by simpa using h0)
      obtain ⟨y, hy, hay⟩ := hne S hS hS0
      exact ⟨y, hy, neg_ne_zero.2 hay⟩
  have hET : ¬ E ⊆ T := fun h0 => hTE ((h.sub T hT.mem).antisymm h0)
  -- some `K` has the property `Φ`
  have hK₀ : ∃ K ∈ F, Φ K := by
    obtain ⟨y, hy, hay⟩ := hne T hT.mem hT.ne
    obtain ⟨y, hy, hay⟩ := exists_neg (ha T hT.mem hTE) hy hay
    rcases cp (T.filter (a · ≤ 0)) (filter_subset _ _)
      (ne_empty_of_mem (mem_filter.2 ⟨hy, hay.le⟩)) (mless ha hne T fun h0 => hET (h0.trans (filter_subset _ _))) with
      ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨K, hK, hΦ, -⟩
    · have cv : ∀ p ∈ F, T.filter (a · ≤ 0) ⊆ p → T ⊆ p := fun p hp h0 => by
        have := cover h ha hT.zero hT.mem hTE hp (by rwa [inter_self]) fun x _ hx => hx
        rwa [inter_self] at this
      exact (lemA h hi hT.mem hp hq hz hT.ne h3 h5.symm h6.symm (cv p hp h1) (cv q hq h2)).elim
    · exact ⟨K, hK, hΦ⟩
  obtain ⟨K₀, hK₀, hΦ₀⟩ := hK₀
  obtain ⟨K, hK, ⟨hKT, v, hv, q, hq, hv0, hvK, hvq, hqT, hqK⟩, -, hKmin⟩ := exMin F Φ hK₀ hΦ₀
  obtain ⟨R, hR, ⟨hRT, hRT'⟩, hqR, hRmax⟩ := exMax F (fun S => S ⊆ T ∧ S ≠ T) hq hqT
  have two : ∀ S ∈ F, S ⊆ T → S ≠ T → S ⊆ R ∨ S ⊆ K := by
    intro S hS h1 h2
    by_contra hc
    push Not at hc
    exact lemA h hi hv hK hR hS hv0 ⟨fun h0 => hKT.1 (h0.trans hRT), fun h0 => hqK (hqR.trans h0)⟩
      ⟨fun h0 => hKT.1 (h0.trans h1), hc.2⟩
      ⟨fun h0 => hc.1 (hRmax S hS ⟨h1, h2⟩ h0 ▸ subset_rfl), hc.1⟩ hvK (hvq.trans hqR)
  obtain ⟨M, hM, hMT, hMT', hMR⟩ := lem10 h hi h2 ha hne hT hmin hR hRT hRT'
  have hMK : M ⊆ K := (two M hM hMT hMT').resolve_left hMR
  have hMKT : M ⊆ K ∩ T := subset_inter hMK hMT
  have hM0 : M ≠ ∅ := fun h0 => hMR (h0 ▸ empty_subset _)
  have hK0 : K ≠ ∅ := fun h0 => hKT.1 (h0 ▸ empty_subset _)
  have hKE : K ≠ E := fun h0 => hKT.2 (h0 ▸ h.sub T hT.mem)
  have cl : ∀ a : α → ℚ, (∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0) → (∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) →
      (∀ i ∈ E, i ∉ T → a i = 0) → (K ∩ T).filter (a · ≤ 0) ⊆ R := by
    intro a ha hne hz0
    obtain ⟨y, hy, hay⟩ := hne K hK hK0
    obtain ⟨y, hy, hay⟩ := exists_neg (ha K hK hKE) hy hay
    have hyT : y ∈ T := by
      by_contra h0
      exact hay.ne (hz0 y (h.sub K hK hy) h0)
    have dich : ∀ p ∈ F, (K ∩ T).filter (a · ≤ 0) ⊆ p → M ⊆ p ∨ (K ∩ T).filter (a · ≤ 0) ⊆ R := by
      intro p hp hXp
      by_cases h1 : T ⊆ p
      · exact Or.inl (hMT.trans h1)
      by_cases h2 : p ⊆ T
      · rcases two p hp h2 fun h3 => h1 (h3 ▸ subset_rfl) with h3 | h3
        · exact Or.inr (hXp.trans h3)
        · exact Or.inl (hMKT.trans (cover h ha hz0 hK hKE hp hXp fun x hx _ => h3 hx))
      · rcases hT.chain p hp K hK ⟨h2, h1⟩ hKT with h3 | h3
        · exact Or.inl (hMKT.trans (cover h ha hz0 hK hKE hp hXp fun x hx _ => h3 hx))
        · exact Or.inl (hMK.trans h3)
    rcases cp ((K ∩ T).filter (a · ≤ 0)) ((filter_subset _ _).trans inter_subset_right)
      (ne_empty_of_mem (mem_filter.2 ⟨mem_inter.2 ⟨hy, hyT⟩, hay.le⟩))
      (mless ha hne _ fun h0 => hET ((h0.trans (filter_subset _ _)).trans inter_subset_right)) with ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨p, hp, hΦ, hXp⟩
    · rcases dich p hp h1 with h7 | h7
      · rcases dich q hq h2 with h8 | h8
        · exact (lemA h hi hM hp hq hz hM0 h3 h5.symm h6.symm h7 h8).elim
        · exact h8
      · exact h7
    · refine absurd ?_ hXp
      have hKp : K ⊆ p := by
        rcases hT.chain p hp K hK hΦ.1 hKT with h0 | h0
        · exact (hKmin p hp hΦ h0).symm ▸ subset_rfl
        · exact h0
      exact ((filter_subset _ _).trans inter_subset_left).trans hKp
  refine hMR fun x hx => ?_
  rcases le_total (a x) 0 with h0 | h0
  · exact cl a ha hne hT.zero (mem_filter.2 ⟨hMKT hx, h0⟩)
  · refine cl (fun i => - a i) (fun S hS hSE => by simp [ha S hS hSE]) (fun S hS hS0 => ?_)
      (fun i hiE hiT => by simp [hT.zero i hiE hiT]) (mem_filter.2 ⟨hMKT hx, by simpa using h0⟩)
    obtain ⟨y, hy, hay⟩ := hne S hS hS0
    exact ⟨y, hy, neg_ne_zero.2 hay⟩

/-- **Step 12.** The shape of a smallest frame `T`: two members `P`, `Q` strictly inside `T` contain all
the others, `P ∪ Q = T`, a nonempty member lies in both, and every member incomparable to `T` contains
`P`. -/
structure Shape (F : Finset (Finset α)) (T P Q b : Finset α) : Prop where
  hP : P ∈ F
  hQ : Q ∈ F
  hb : b ∈ F
  b0 : b ≠ ∅
  bP : b ⊆ P
  bQ : b ⊆ Q
  PT : P ⊆ T
  QT : Q ⊆ T
  inc : Inc P Q
  two : ∀ S ∈ F, S ⊆ T → S ≠ T → S ⊆ P ∨ S ⊆ Q
  cup : T ⊆ P ∪ Q
  out : ∀ K ∈ F, Inc K T → P ⊆ K

theorem lem12 (h : Sat E F) (hi : Insep E F) (h2 : 2 ≤ E.card) {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0)
    (hne : ∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) {T : Finset α} (hT : Frame E F a T)
    (hmin : ∀ M, Frame E F a M → M ⊆ T → M = T) : ∃ P Q b, Shape F T P Q b := by
  obtain ⟨b, hb, x, hx, y, hy, hb0, hbx, hby, hxy, hxT, hyT⟩ := lem11 h hi h2 ha hne hT hmin
  obtain ⟨P, hP, hPT, hxP, hPmax⟩ := exMax F (fun S => S ⊆ T ∧ S ≠ T) hx hxT
  have hQ : ∃ Q ∈ F, (Q ⊆ T ∧ Q ≠ T) ∧ (∀ S ∈ F, S ⊆ T ∧ S ≠ T → Q ⊆ S → S = Q) ∧ b ⊆ Q ∧
      ¬ Q ⊆ P := by
    by_cases hyP : y ⊆ P
    · obtain ⟨S, hS, hST, hST', hSP⟩ := lem10 h hi h2 ha hne hT hmin hP hPT.1 hPT.2
      obtain ⟨Q, hQ, hQT, hSQ, hQmax⟩ := exMax F (fun S => S ⊆ T ∧ S ≠ T) hS ⟨hST, hST'⟩
      have hQP : ¬ Q ⊆ P := fun h0 => hSP (hSQ.trans h0)
      refine ⟨Q, hQ, hQT, hQmax, ?_, hQP⟩
      by_contra hbQ
      exact lemA h hi hb hx hy hQ hb0 hxy ⟨fun h0 => hbQ (hbx.trans h0), fun h0 => hQP (h0.trans hxP)⟩
        ⟨fun h0 => hbQ (hby.trans h0), fun h0 => hQP (h0.trans hyP)⟩ hbx hby
    · obtain ⟨Q, hQ, hQT, hyQ, hQmax⟩ := exMax F (fun S => S ⊆ T ∧ S ≠ T) hy hyT
      exact ⟨Q, hQ, hQT, hQmax, hby.trans hyQ, fun h0 => hyP (hyQ.trans h0)⟩
  obtain ⟨Q, hQ, hQT, hQmax, hbQ, hQP⟩ := hQ
  have hbP : b ⊆ P := hbx.trans hxP
  have hPQ : Inc P Q := ⟨fun h0 => hQP (hPmax Q hQ hQT h0 ▸ subset_rfl), hQP⟩
  have two : ∀ S ∈ F, S ⊆ T → S ≠ T → S ⊆ P ∨ S ⊆ Q := by
    intro S hS h1 h2
    by_contra hc
    push Not at hc
    exact lemA h hi hb hP hQ hS hb0 hPQ
      ⟨fun h0 => hc.1 (hPmax S hS ⟨h1, h2⟩ h0 ▸ subset_rfl), hc.1⟩
      ⟨fun h0 => hc.2 (hQmax S hS ⟨h1, h2⟩ h0 ▸ subset_rfl), hc.2⟩ hbP hbQ
  have hP0 : P ≠ ∅ := fun h0 => hb0 (subset_empty.1 (h0 ▸ hbP))
  have cup : T ⊆ P ∪ Q := by
    by_contra hTX
    have hXT : P ∪ Q ⊆ T := union_subset hPT.1 hQT.1
    have hX : P ∪ Q ∉ F := fun h0 => hQP <| by
      have := hPmax _ h0 ⟨hXT, fun h1 => hTX (h1 ▸ subset_rfl)⟩ subset_union_left
      exact subset_union_right.trans this.subset
    have up : ∀ S ∈ F, Inc (P ∪ Q) S → Inc S T := fun S hS hXS => ⟨fun hST => by
      by_cases h1 : S = T
      · exact hXS.1 (h1 ▸ hXT)
      · rcases two S hS hST h1 with h2 | h2
        · exact hXS.2 (h2.trans subset_union_left)
        · exact hXS.2 (h2.trans subset_union_right), fun hTS => hXS.1 (hXT.trans hTS)⟩
    rcases h.comp _ (hXT.trans (h.sub T hT.mem)) hX with
      ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    · exact lemA h hi hP hp hq hz hP0 h3 h5.symm h6.symm (subset_union_left.trans h1)
        (subset_union_left.trans h2)
    · rcases hT.chain p hp q hq (up p hp h5) (up q hq h6) with h0 | h0
      · exact h3.1 h0
      · exact h3.2 h0
    · rcases hT.chain q hq z hz (up q hq h3) (up z hz h5.symm) with h0 | h0
      · exact h6.2 h0
      · exact h6.1 h0
  have out : ∀ K ∈ F, Inc K T → P ⊆ K ∨ Q ⊆ K := by
    intro K hK hKT
    by_contra hc
    push Not at hc
    exact lemA h hi hb hP hQ hK hb0 hPQ ⟨hc.1, fun h0 => hKT.1 (h0.trans hPT.1)⟩
      ⟨hc.2, fun h0 => hKT.1 (h0.trans hQT.1)⟩ hbP hbQ
  by_cases hall : ∀ K ∈ F, Inc K T → P ⊆ K
  · exact ⟨P, Q, b, hP, hQ, hb, hb0, hbP, hbQ, hPT.1, hQT.1, hPQ, two, cup, hall⟩
  · push Not at hall
    obtain ⟨K, hK, hKT, hPK⟩ := hall
    have hQK := (out K hK hKT).resolve_left hPK
    refine ⟨Q, P, b, hQ, hP, hb, hb0, hbQ, hbP, hQT.1, hPT.1, hPQ.symm,
      fun S hS h1 h2 => (two S hS h1 h2).symm, by rwa [union_comm], fun K' hK' hKT' => ?_⟩
    rcases out K' hK' hKT' with h1 | h1
    · rcases hT.chain K hK K' hK' hKT hKT' with h2 | h2
      · exact absurd (cup.trans (union_subset h1 (hQK.trans h2))) hKT'.2
      · exact absurd (h1.trans h2) hPK
    · exact h1

/-- **Steps 13 and 14.** There is no smallest frame: `Q` is a smaller one. -/
theorem no_frame (h : Sat E F) (hi : Insep E F) (h2 : 2 ≤ E.card) {a : α → ℚ} (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0)
    (hne : ∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) {T : Finset α} (hT : Frame E F a T)
    (hmin : ∀ M, Frame E F a M → M ⊆ T → M = T) : False := by
  obtain ⟨P, Q, b₀, hs⟩ := lem12 h hi h2 ha hne hT hmin
  have hQT' : Q ≠ T := fun h0 => hs.inc.1 (h0 ▸ hs.PT)
  have incQ : ∀ S, S ⊆ P → ¬ S ⊆ Q → Inc S Q := fun S h1 h2 =>
    ⟨h2, fun h0 => hs.inc.2 (h0.trans h1)⟩
  -- the smallest member `C ⊆ P`, `⊄ Q` above a nonempty member of `P ∩ Q`
  obtain ⟨C, hC, ⟨hCP, hCQ, b, hb, hb0, hbC, hbQ⟩, -, hCmin⟩ := exMin F
    (fun S => S ⊆ P ∧ ¬ S ⊆ Q ∧ ∃ b ∈ F, b ≠ ∅ ∧ b ⊆ S ∧ b ⊆ Q) hs.hP
    ⟨subset_rfl, hs.inc.1, b₀, hs.hb, hs.b0, hs.bP, hs.bQ⟩
  have hCT : C ⊆ T := hCP.trans hs.PT
  have hPE : ¬ E ⊆ P := fun h0 => hs.inc.2 ((h.sub Q hs.hQ).trans h0)
  have hCE : C ≠ E := fun h0 => hPE (h0 ▸ hCP)
  have hC0 : C ≠ ∅ := fun h0 => hCQ (h0 ▸ empty_subset _)
  have chainC : ∀ S ∈ F, S ⊆ P → ¬ S ⊆ Q → S ⊆ C ∨ C ⊆ S := by
    intro S hS h1 h2
    by_contra hc
    push Not at hc
    exact lemA h hi hb hC hs.hQ hS hb0 (incQ C hCP hCQ) ⟨hc.2, hc.1⟩ (incQ S h1 h2).symm hbC hbQ
  have loc : ∀ p ∈ F, ¬ p ⊆ Q → ¬ C ⊆ p → p ⊆ P ∧ p ⊆ C := by
    intro p hp hpQ h1
    have h2 : ¬ T ⊆ p := fun h0 => h1 (hCT.trans h0)
    have h3 : p ⊆ T := by_contra fun h0 => h1 (hCP.trans (hs.out p hp ⟨h0, h2⟩))
    have h4 : p ⊆ P := (hs.two p hp h3 fun h0 => h2 (h0 ▸ subset_rfl)).resolve_right hpQ
    exact ⟨h4, (chainC p hp h4 hpQ).resolve_right h1⟩
  -- step 8: every member strictly inside `C` is inside `Q`
  have step8 : ∀ S ∈ F, S ⊆ C → S ≠ C → S ⊆ Q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u₀, hu₀, hu₀C, hu₀C', hu₀Q⟩ := hcon
    obtain ⟨u, hu, ⟨huC, huC'⟩, hu₀u, humax⟩ := exMax F (fun S => S ⊆ C ∧ S ≠ C) hu₀ ⟨hu₀C, hu₀C'⟩
    have huQ : ¬ u ⊆ Q := fun h0 => hu₀Q (hu₀u.trans h0)
    obtain ⟨x, hxu, hxQ⟩ := not_subset.1 huQ
    have hum : ∀ m ∈ F, m ≠ ∅ → m ⊆ u → ¬ m ⊆ Q := fun m hm hm0 h1 h2 =>
      huC' (hCmin u hu ⟨huC.trans hCP, huQ, m, hm, hm0, h1, h2⟩ huC)
    have main : ∀ a : α → ℚ, (∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0) →
        (∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0) → a x ≤ 0 → False := by
      intro a ha hne hax
      have hXm := memberless ha hne (X := C.filter (a · < 0) ∪ u.filter (a · = 0)) (fun h0 =>
        hPE ((h0.trans (union_subset (filter_subset _ _) ((filter_subset _ _).trans huC))).trans
          hCP)) fun y hy => by
        rcases mem_union.1 hy with h0 | h0
        · exact (mem_filter.1 h0).2.le
        · exact (mem_filter.1 h0).2.le
      have hxX : x ∈ C.filter (a · < 0) ∪ u.filter (a · = 0) := by
        rcases hax.lt_or_eq with h0 | h0
        · exact mem_union_left _ (mem_filter.2 ⟨huC hxu, h0⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hxu, h0⟩)
      have hXC : C.filter (a · < 0) ∪ u.filter (a · = 0) ⊆ C :=
        union_subset (filter_subset _ _) ((filter_subset _ _).trans huC)
      have hXneg : ∀ y ∈ C, a y < 0 → y ∈ C.filter (a · < 0) ∪ u.filter (a · = 0) := fun y hy h0 =>
        mem_union_left _ (mem_filter.2 ⟨hy, h0⟩)
      have hXu : ∀ y ∈ u, a y = 0 → y ∈ C.filter (a · < 0) ∪ u.filter (a · = 0) := fun y hy h0 =>
        mem_union_right _ (mem_filter.2 ⟨hy, h0⟩)
      generalize C.filter (a · < 0) ∪ u.filter (a · = 0) = X at hXm hxX hXC hXneg hXu
      have hXQ : ¬ X ⊆ Q := fun h0 => hxQ (h0 hxX)
      have hX : X ∉ F := fun h0 => ne_empty_of_mem hxX (hXm X h0 subset_rfl)
      have cl : ∀ p ∈ F, X ⊆ p → C ⊆ p ∨ p = u := by
        intro p hp hXp
        by_cases h1 : C ⊆ p
        · exact Or.inl h1
        have hpC : p ⊆ C := (loc p hp (fun h0 => hXQ (hXp.trans h0)) h1).2
        refine Or.inr (humax p hp ⟨hpC, fun h0 => h1 (h0 ▸ subset_rfl)⟩ fun y hy => ?_)
        by_contra hyp
        exact hyp (hXp (hXu y hy (zero_of_sum (ha p hp fun h0 =>
          hPE ((h0 ▸ hpC).trans hCP)) (ha C hC hCE) (fun z hz hzp => by
          by_contra hneg
          exact hzp (hXp (hXneg z hz (not_le.1 hneg)))) (fun z hz hzC => absurd (hpC hz) hzC)
          y (huC hy) hyp)))
      rcases h.comp X (hXC.trans (h.sub C hC)) hX with
        ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
        ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
        ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
      · rcases cl p hp h1 with h7 | h7 <;> rcases cl q hq h2 with h8 | h8
        · exact lemA h hi hC hp hq hz hC0 h3 h5.symm h6.symm h7 h8
        · exact h3.2 (h8 ▸ huC.trans h7)
        · exact h3.1 (h7 ▸ huC.trans h8)
        · exact h3.1 (h7.trans h8.symm).subset
      · have hv0 : v ≠ ∅ := fun h0 => h4.2 (h0 ▸ empty_subset _)
        have ins : ∀ S ∈ F, Inc X S → S ⊆ P ∨ S ⊆ Q := fun S hS hXS => by
          have h1 : ¬ T ⊆ S := fun h0 => hXS.1 ((hXC.trans hCT).trans h0)
          have h2 : S ⊆ T := by_contra fun h0 =>
            hXS.1 ((hXC.trans hCP).trans (hs.out S hS ⟨h0, h1⟩))
          exact hs.two S hS h2 fun h0 => h1 (h0 ▸ subset_rfl)
        have hvQ : v ⊆ Q := by
          by_contra hvQ
          have hpQ : ¬ p ⊆ Q := fun h0 => hvQ (h1.trans h0)
          have hqQ : ¬ q ⊆ Q := fun h0 => hvQ (h2.trans h0)
          exact lemA h hi hv hp hq hs.hQ hv0 h3 (incQ p ((ins p hp h5).resolve_right hpQ) hpQ)
            (incQ q ((ins q hq h6).resolve_right hqQ) hqQ) h1 h2
        have hvu : ¬ v ⊆ u := fun h0 => hum v hv hv0 h0 hvQ
        have up : ∀ p ∈ F, Inc X p → v ⊆ p → Inc u p := fun p hp hXp hvp => ⟨fun hup => by
          have hpQ : ¬ p ⊆ Q := fun h0 => huQ (hup.trans h0)
          have hpP := (ins p hp hXp).resolve_right hpQ
          rcases chainC p hp hpP hpQ with h0 | h0
          · exact hXp.1 (hCmin p hp ⟨hpP, hpQ, v, hv, hv0, hvp, hvQ⟩ h0 ▸ hXC)
          · exact hXp.1 (hXC.trans h0), fun hpu => hvu (hvp.trans hpu)⟩
        exact h.free v hv p hp q hq u hu h1 h2 h3 ⟨fun h0 => huQ (h0.trans hvQ), hvu⟩
          (up p hp h5 h1) (up q hq h6 h2)
      · exact h4.2 (hXm v hv h1 ▸ empty_subset z)
    rcases le_total (a x) 0 with h0 | h0
    · exact main a ha hne h0
    · refine main (fun i => - a i) (fun S hS hSE => by simp [ha S hS hSE]) (fun S hS hS0 => ?_)
        (by simpa using h0)
      obtain ⟨y, hy, hay⟩ := hne S hS hS0
      exact ⟨y, hy, neg_ne_zero.2 hay⟩
  -- step 9: `C = Y ∪ {x}` with `Y = C ∩ Q` a member
  have er : ∀ k ∈ C, ¬ C.erase k ⊆ Q → k ∈ Q := by
    intro k hk hXQ
    have hX : C.erase k ∉ F := fun h0 =>
      hXQ (step8 _ h0 (erase_subset _ _) (erase_ssubset hk).ne)
    rcases lemD h hC hk hX with ⟨u, hu, huC, huC', hku⟩ | ⟨w, hw, hXw, hkw⟩
    · exact step8 u hu huC huC' hku
    · have hwC := (loc w hw (fun h0 => hXQ (hXw.trans h0)) fun h0 => hkw (h0 hk)).2
      exact absurd (((subset_erase.2 ⟨hwC, hkw⟩).antisymm hXw) ▸ hw) hX
  obtain ⟨x, hxC, hxQ⟩ := not_subset.1 hCQ
  have hYQ : C.erase x ⊆ Q := by_contra fun h0 => hxQ (er x hxC h0)
  have hYF : C.erase x ∈ F := by
    by_contra hX
    have cl : ∀ w ∈ F, Inc (C.erase x) w → Inc w C := fun w hw hXw => ⟨fun h0 => by
      by_cases h1 : w = C
      · exact hXw.1 (h1 ▸ erase_subset _ _)
      · exact hXw.2 (subset_erase.2 ⟨h0, fun hxw => hxQ (step8 w hw h0 h1 hxw)⟩),
      fun h0 => hXw.1 ((erase_subset _ _).trans h0)⟩
    have hbY : b ⊆ C.erase x := subset_erase.2 ⟨hbC, fun h0 => hxQ (hbQ h0)⟩
    rcases h.comp _ ((erase_subset _ _).trans (h.sub C hC)) hX with
      ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    · exact lemA h hi hb hp hq hz hb0 h3 h5.symm h6.symm (hbY.trans h1) (hbY.trans h2)
    · by_cases h7 : b ⊆ p
      · exact lemA h hi hb hp hC hq hb0 (cl p hp h5) h3 (cl q hq h6).symm h7 hbC
      by_cases h8 : b ⊆ q
      · exact lemA h hi hb hq hC hp hb0 (cl q hq h6) h3.symm (cl p hp h5).symm h8 hbC
      · exact h.free v hv p hp q hq b hb h1 h2 h3
          ⟨fun h0 => h7 (h0.trans h1), fun h0 => h4.2 (h0.trans hbY)⟩
          ⟨h7, fun h0 => h5.2 (h0.trans hbY)⟩ ⟨h8, fun h0 => h6.2 (h0.trans hbY)⟩
    · have hv0 : v ≠ ∅ := fun h0 => h4.2 (h0 ▸ empty_subset _)
      exact lemA h hi hv hq hC hz hv0 (cl q hq h3) h6.symm (cl z hz h5.symm).symm h2
        (h1.trans (erase_subset _ _))
  have hax : a x = 0 := by
    have := add_sum_erase C a hxC
    rwa [ha _ hYF fun h0 => hPE ((h0 ▸ erase_subset x C).trans hCP), ha C hC hCE, add_zero] at this
  have nine : ∀ S ∈ F, S ⊆ P → ¬ S ⊆ Q → C ⊆ S := by
    intro S hS h1 h2
    rcases chainC S hS h1 h2 with h3 | h3
    · by_contra h4
      exact h2 (step8 S hS h3 fun h0 => h4 (h0 ▸ subset_rfl))
    · exact h3
  -- `a = 0` on `P ∖ Q`
  have zeroPQ : ∀ j ∈ P, j ∉ Q → a j = 0 := by
    intro j hjP hjQ
    by_cases hjC : j ∈ C
    · have : j = x := by_contra fun h0 => hjQ (hYQ (mem_erase.2 ⟨h0, hjC⟩))
      exact this ▸ hax
    obtain ⟨S, hS, ⟨hCS, hSP, hjS⟩, -, hSmax⟩ := exMax F (fun S => C ⊆ S ∧ S ⊆ P ∧ j ∉ S) hC
      ⟨subset_rfl, hCP, hjC⟩
    have hSQ : ¬ S ⊆ Q := fun h0 => hCQ (hCS.trans h0)
    by_cases hX : insert j S ∈ F
    · have := ha _ hX fun h0 => hPE (h0 ▸ insert_subset hjP hSP)
      rwa [sum_insert hjS, ha S hS fun h0 => hPE (h0 ▸ hSP), add_zero] at this
    exfalso
    obtain ⟨v, hv, q, hq, z, hz, hjv, hvX, hvq, hqz, hqS, hzS⟩ := lemB h hi hS
      (fun h0 => hSQ (h0 ▸ empty_subset _)) (h.sub P hs.hP hjP) hX fun S' hS' hSS' => by
        by_cases hj' : j ∈ S'
        · exact Or.inr hj'
        have h1 : ¬ T ⊆ S' := fun h0 => hj' (h0 (hs.PT hjP))
        have h2 : S' ⊆ T := by_contra fun h0 => hj' (hs.out S' hS' ⟨h0, h1⟩ hjP)
        have h3 : S' ⊆ P := (hs.two S' hS' h2 fun h0 => h1 (h0 ▸ subset_rfl)).resolve_right
          fun h0 => hSQ (hSS'.trans h0)
        exact Or.inl (hSmax S' hS' ⟨hCS.trans hSS', h3, hj'⟩ hSS')
    have hqQ : ¬ q ⊆ Q := fun h0 => hjQ (h0 (hvq hjv))
    have hQq : ¬ Q ⊆ q := by
      intro h0
      have h1 : ¬ T ⊆ q := fun h1 => hqS.2 ((hSP.trans hs.PT).trans h1)
      have h2 : q ⊆ T := by_contra fun h2 => hqS.2 (hSP.trans (hs.out q hq ⟨h2, h1⟩))
      rcases hs.two q hq h2 fun h3 => h1 (h3 ▸ subset_rfl) with h3 | h3
      · exact hs.inc.2 (h0.trans h3)
      · exact hqQ h3
    exact lemA h hi hb hS hs.hQ hq hb0 (incQ S hSP hSQ) hqS.symm ⟨hQq, hqQ⟩ (hbC.trans hCS) hbQ
  -- step 14: `Q` is a smaller frame
  have cls : ∀ S ∈ F, Inc S Q → (S ⊆ P ∧ C ⊆ S) ∨ Inc S T := by
    intro S hS hSQ
    have h1 : ¬ T ⊆ S := fun h0 => hSQ.2 (hs.QT.trans h0)
    by_cases h2 : S ⊆ T
    · have h3 := (hs.two S hS h2 fun h0 => h1 (h0 ▸ subset_rfl)).resolve_right hSQ.1
      exact Or.inl ⟨h3, nine S hS h3 hSQ.1⟩
    · exact Or.inr ⟨h2, h1⟩
  refine hQT' (hmin Q ⟨hs.hQ, fun h0 => hs.inc.2 (h0 ▸ empty_subset _), fun i hiE hiQ => ?_,
    fun S hS S' hS' h1 h2 => ?_⟩ hs.QT)
  · by_cases hiT : i ∈ T
    · exact zeroPQ i ((mem_union.1 (hs.cup hiT)).resolve_right hiQ) hiQ
    · exact hT.zero i hiE hiT
  · rcases cls S hS h1 with h3 | h3 <;> rcases cls S' hS' h2 with h4 | h4
    · by_contra hc
      push Not at hc
      exact lemA h hi hb hS hs.hQ hS' hb0 h1 hc h2.symm (hbC.trans h3.2) hbQ
    · exact Or.inl (h3.1.trans (hs.out S' hS' h4))
    · exact Or.inr (h4.1.trans (hs.out S hS h3))
    · exact hT.chain S hS S' hS' h3 h4

/-! ### The theorem -/

theorem Sat.lower (h : Sat E F) {X : Finset α} (hXE : X ⊆ E) (hX : ∀ S ∈ F, X ⊆ S ∨ S ⊆ X) :
    Sat X (F.filter (· ⊆ X)) := by
  have dn : ∀ {A B : Finset α}, B ∈ F → Inc A B → A ⊆ X → B ⊆ X := fun hB hAB hA =>
    (hX _ hB).resolve_left fun h0 => hAB.1 (hA.trans h0)
  refine ⟨fun S hS => (mem_filter.1 hS).2, fun v hv p hp q hq z hz => h.free v (mem_filter.1 hv).1 p
    (mem_filter.1 hp).1 q (mem_filter.1 hq).1 z (mem_filter.1 hz).1, fun Y hYX hY => ?_⟩
  rcases h.comp Y (hYX.trans hXE) fun h0 => hY (mem_filter.2 ⟨h0, hYX⟩) with
    ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ | ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
    ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
  · have z' := dn hz h4.symm hYX
    exact Or.inl ⟨p, mem_filter.2 ⟨hp, dn hp h5 z'⟩, q, mem_filter.2 ⟨hq, dn hq h6 z'⟩, z,
      mem_filter.2 ⟨hz, z'⟩, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inr (Or.inl ⟨v, mem_filter.2 ⟨hv, dn hv h4 hYX⟩, p, mem_filter.2 ⟨hp, dn hp h5 hYX⟩, q,
      mem_filter.2 ⟨hq, dn hq h6 hYX⟩, h1, h2, h3, h4, h5, h6⟩)
  · exact Or.inr (Or.inr ⟨v, mem_filter.2 ⟨hv, h1.trans hYX⟩, q, mem_filter.2 ⟨hq, dn hq h3 hYX⟩, z,
      mem_filter.2 ⟨hz, dn hz h5.symm hYX⟩, h1, h2, h3, h4, h5, h6⟩)

theorem Sat.upper (h : Sat E F) {X : Finset α} (hXE : X ⊆ E) (hX : ∀ S ∈ F, X ⊆ S ∨ S ⊆ X) :
    Sat (E \ X) ((F.filter (X ⊆ ·)).image (· \ X)) := by
  have dn : ∀ {A B : Finset α}, B ∈ F → Inc A B → X ⊆ A → X ⊆ B := fun hB hAB hA =>
    (hX _ hB).resolve_right fun h0 => hAB.2 (h0.trans hA)
  have le : ∀ {A B : Finset α}, X ⊆ B → (A \ X ⊆ B \ X ↔ A ⊆ B) := fun hB =>
    ⟨fun h0 x hx => by
      by_cases hxX : x ∈ X
      · exact hB hxX
      · exact (mem_sdiff.1 (h0 (mem_sdiff.2 ⟨hx, hxX⟩))).1,
      fun h0 => sdiff_subset_sdiff h0 subset_rfl⟩
  have inc : ∀ {A B : Finset α}, X ⊆ A → X ⊆ B → (Inc (A \ X) (B \ X) ↔ Inc A B) := fun hA hB =>
    and_congr (not_congr (le hB)) (not_congr (le hA))
  have mem : ∀ {S : Finset α}, S ∈ F → X ⊆ S → S \ X ∈ (F.filter (X ⊆ ·)).image (· \ X) :=
    fun hS hXS => mem_image_of_mem _ (mem_filter.2 ⟨hS, hXS⟩)
  refine ⟨fun S hS => ?_, fun v hv p hp q hq z hz => ?_, fun Y hYE hY => ?_⟩
  · obtain ⟨S, hS', rfl⟩ := mem_image.1 hS
    exact sdiff_subset_sdiff (h.sub S (mem_filter.1 hS').1) subset_rfl
  · obtain ⟨v, hv', rfl⟩ := mem_image.1 hv
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    obtain ⟨z, hz', rfl⟩ := mem_image.1 hz
    rw [mem_filter] at hv' hp' hq' hz'
    rw [le hp'.2, le hq'.2, inc hp'.2 hq'.2, inc hz'.2 hv'.2, inc hz'.2 hp'.2, inc hz'.2 hq'.2]
    exact h.free v hv'.1 p hp'.1 q hq'.1 z hz'.1
  · have hXY : X ⊆ Y ∪ X := subset_union_right
    have hd : (Y ∪ X) \ X = Y := by
      rw [union_sdiff_right]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hYE sdiff_disjoint)
    have hYF : Y ∪ X ∉ F := fun h0 => hY (hd ▸ mem h0 hXY)
    rw [← hd]
    rcases h.comp (Y ∪ X) (union_subset (hYE.trans sdiff_subset) hXE) hYF with
      ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    · have z' := dn hz h4.symm hXY
      have p' := hXY.trans h1
      have q' := hXY.trans h2
      exact Or.inl ⟨_, mem hp p', _, mem hq q', _, mem hz z', (le p').2 h1, (le q').2 h2,
        (inc p' q').2 h3, (inc z' hXY).2 h4, (inc z' p').2 h5, (inc z' q').2 h6⟩
    · have v' := dn hv h4 hXY
      have p' := dn hp h5 hXY
      have q' := dn hq h6 hXY
      exact Or.inr (Or.inl ⟨_, mem hv v', _, mem hp p', _, mem hq q', (le p').2 h1, (le q').2 h2,
        (inc p' q').2 h3, (inc hXY v').2 h4, (inc hXY p').2 h5, (inc hXY q').2 h6⟩)
    · have q' := dn hq h3 hXY
      have z' := dn hz h5.symm hXY
      have v' := dn hv h4 z'
      exact Or.inr (Or.inr ⟨_, mem hv v', _, mem hq q', _, mem hz z', (le hXY).2 h1, (le q').2 h2,
        (inc hXY q').2 h3, (inc z' v').2 h4, (inc z' hXY).2 h5, (inc z' q').2 h6⟩)

/-- **The main step.** Let no proper nonempty subset of `E` be comparable to all members, and `|E| ≥ 2`.
If the sum of `a` is zero over every member but `E`, then `a = 0` on `E`. -/
theorem Insep.eq_zero (hi : Insep E F) (h : Sat E F) (h2 : 2 ≤ E.card) {a : α → ℚ}
    (ha : ∀ S ∈ F, S ≠ E → ∑ i ∈ S, a i = 0) : ∀ x ∈ E, a x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, hae⟩ := hcon
  have hne : ∀ S ∈ F, S ≠ ∅ → ∃ x ∈ S, a x ≠ 0 := by
    intro S hS hS0
    by_contra hc
    push Not at hc
    exact hae (lemC h hi ha hS hS0 hc e he)
  obtain ⟨T, hT, hTf, -, hmin⟩ := exMin F (Frame E F a) h.top_mem
    ⟨h.top_mem, ne_empty_of_mem he, fun i h1 h2 => absurd h1 h2,
      fun S hS _ _ h1 _ => absurd (h.sub S hS) h1.1⟩
  exact no_frame h hi h2 ha hne hTf fun M hM hMT => hmin M hM.mem hM hMT

/-! ### The size -/

/-- If the sums over the members of `G` determine `a` on `E`, then `|E| ≤ |G|`. -/
theorem card_le_card_of_eq_zero {G : Finset (Finset α)} (hG : ∀ S ∈ G, S ⊆ E)
    (H : ∀ a : α → ℚ, (∀ S ∈ G, ∑ i ∈ S, a i = 0) → ∀ x ∈ E, a x = 0) : E.card ≤ G.card := by
  let f : (E → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun b S => ∑ i ∈ E.attach.filter (·.1 ∈ S.1), b i
      map_add' := fun b c => funext fun S => sum_add_distrib
      map_smul' := fun r b => funext fun S => by simp [mul_sum] }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h1 := H (fun i => if h : i ∈ E then b ⟨i, h⟩ else 0) fun S hS => by
      have h2 : ∑ i ∈ E.attach.filter (·.1 ∈ S), b i = 0 := congrFun hb ⟨S, hS⟩
      rw [← h2]
      refine (sum_bij (fun i _ => i.1) (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ => Subtype.ext)
        (fun i hi => ⟨⟨i, hG S hS hi⟩, mem_filter.2 ⟨mem_attach _ _, hi⟩, rfl⟩) fun i _ => ?_).symm
      simp
    exact funext fun i => by simpa using h1 i.1 i.2
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- A saturated family of subsets of `E` has at least `|E| + 1` members, and at least `|E| + 2` if
`|E| ≥ 2`. -/
theorem Sat.card_le (h : Sat E F) :
    E.card + 1 ≤ F.card ∧ (2 ≤ E.card → E.card + 2 ≤ F.card) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E F with
  | _ n ih =>
  subst hn
  have h0F := h.empty_mem
  have hEF := h.top_mem
  by_cases hi : Insep E F
  · by_cases h2 : 2 ≤ E.card
    · have hE0 : ∅ ≠ E := fun h0 => by simp [← h0] at h2
      have h1 : E.card ≤ ((F.erase E).erase ∅).card := by
        refine card_le_card_of_eq_zero (fun S hS => h.sub S (mem_of_mem_erase (mem_of_mem_erase hS)))
          fun a ha => hi.eq_zero h h2 fun S hS hSE => ?_
        by_cases hS0 : S = ∅
        · simp [hS0]
        · exact ha S (mem_erase.2 ⟨hS0, mem_erase.2 ⟨hSE, hS⟩⟩)
      have h3 := card_erase_add_one hEF
      have h4 := card_erase_add_one (mem_erase.2 ⟨hE0, h0F⟩)
      omega
    · refine ⟨?_, fun h0 => absurd h0 h2⟩
      rcases (by omega : E.card = 0 ∨ E.card = 1) with h1 | h1
      · have := card_pos.2 ⟨∅, h0F⟩
        omega
      · have hE0 : ∅ ≠ E := fun h0 => by simp [← h0] at h1
        have := card_le_card (insert_subset h0F (singleton_subset_iff.2 hEF))
        rw [card_pair hE0] at this
        omega
  · unfold Insep at hi
    push Not at hi
    obtain ⟨X, hXE, hX0, hXE', hX⟩ := hi
    have hX' : ∀ S ∈ F, X ⊆ S ∨ S ⊆ X := fun S hS => by
      by_contra hc
      push Not at hc
      exact hX S hS hc
    have hXF : X ∈ F := by
      by_contra h0
      rcases h.comp X hXE h0 with
        ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
        ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
        ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
      · exact hX z hz h4.symm
      · exact hX v hv h4
      · exact hX q hq h3
    have hl := ih _ (card_lt_card (hXE.ssubset_of_ne hXE')) (h.lower hXE hX') rfl
    have hu := ih _ (card_lt_card (sdiff_ssubset hXE hX0)) (h.upper hXE hX') rfl
    have hinj : ((F.filter (X ⊆ ·)).image (· \ X)).card = (F.filter (X ⊆ ·)).card :=
      card_image_of_injOn fun A hA B hB hAB => by
        have hA' := (mem_filter.1 hA).2
        have hB' := (mem_filter.1 hB).2
        have hAB' : A \ X = B \ X := hAB
        rw [← sdiff_union_of_subset hA', ← sdiff_union_of_subset hB', hAB']
    rw [hinj] at hu
    have hun : F.filter (· ⊆ X) ∪ F.filter (X ⊆ ·) = F := by
      ext S
      simp only [mem_union, mem_filter]
      exact ⟨fun h0 => h0.elim (·.1) (·.1), fun h0 => (hX' S h0).symm.imp (⟨h0, ·⟩) (⟨h0, ·⟩)⟩
    have hin : F.filter (· ⊆ X) ∩ F.filter (X ⊆ ·) = {X} := by
      ext S
      simp only [mem_inter, mem_filter, mem_singleton]
      exact ⟨fun h0 => h0.1.2.antisymm h0.2.2, by
        rintro rfl
        exact ⟨⟨hXF, subset_rfl⟩, hXF, subset_rfl⟩⟩
    have hc := card_union_add_card_inter (F.filter (· ⊆ X)) (F.filter (X ⊆ ·))
    rw [hun, hin, card_singleton] at hc
    have hs := card_sdiff_add_card_eq_card hXE
    have hX1 := card_pos.2 hX0
    have hX2 := card_pos.2 (sdiff_nonempty.2 fun h0 => hXE' (hXE.antisymm h0))
    refine ⟨by omega, fun h2 => ?_⟩
    by_cases hb : 2 ≤ X.card ∨ 2 ≤ (E \ X).card
    · rcases hb with hb | hb
      · have := hl.2 hb
        omega
      · have := hu.2 hb
        omega
    exfalso
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : X.card = 1)
    obtain ⟨y, hy⟩ := card_eq_one.1 (by omega : (E \ {x}).card = 1)
    -- `E` has two points and `F` is a chain, so there is no copy at all
    have hchain : ∀ p ∈ F, ∀ q ∈ F, ¬ Inc p q := by
      have hall : ∀ S ∈ F, S = ∅ ∨ S = {x} ∨ S = E := fun S hS => by
        rcases hX' S hS with h1 | h1
        · right
          have h3 : S \ {x} ⊆ {y} := hy ▸ sdiff_subset_sdiff (h.sub S hS) subset_rfl
          rcases subset_singleton_iff.1 h3 with h4 | h4
          · exact Or.inl ((sdiff_eq_empty_iff_subset.1 h4).antisymm h1)
          · right
            rw [← sdiff_union_of_subset h1, h4, ← hy, sdiff_union_of_subset hXE]
        · exact (subset_singleton_iff.1 h1).imp_right Or.inl
      intro p hp q hq hpq
      rcases hall p hp with rfl | rfl | rfl
      · exact hpq.1 (empty_subset _)
      · exact (hX' q hq).elim hpq.1 hpq.2
      · exact hpq.2 (h.sub q hq)
    have hyE : y ∈ E ∧ y ≠ x := by
      have : y ∈ E \ {x} := hy ▸ mem_singleton_self y
      simpa using this
    have hyF : {y} ∉ F := fun h0 => by
      rcases hX' _ h0 with h1 | h1
      · exact hyE.2 (mem_singleton.1 (singleton_subset_iff.1 h1)).symm
      · exact hyE.2 (mem_singleton.1 (singleton_subset_iff.1 h1))
    rcases h.comp {y} (singleton_subset_iff.2 hyE.1) hyF with
      ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    · exact hchain p hp q hq h3
    · exact hchain p hp q hq h3
    · exact hchain z hz q hq h6

/-- `∅`, `E` and the complements of the points form a saturated family. -/
theorem sat_copoints (E : Finset α) : Sat E (insert ∅ (insert E (E.image E.erase))) := by
  have mem : ∀ S, S ∈ insert ∅ (insert E (E.image E.erase)) ↔
      S = ∅ ∨ S = E ∨ ∃ i ∈ E, E.erase i = S := fun S => by simp
  have sub : ∀ S ∈ insert ∅ (insert E (E.image E.erase)), S ⊆ E := fun S hS => by
    rcases (mem S).1 hS with rfl | rfl | ⟨i, -, rfl⟩
    · exact empty_subset _
    · exact subset_rfl
    · exact erase_subset _ _
  have mid : ∀ S ∈ insert ∅ (insert E (E.image E.erase)),
      ∀ S' ∈ insert ∅ (insert E (E.image E.erase)), Inc S S' → ∃ i ∈ E, E.erase i = S := by
    intro S hS S' hS' hi
    rcases (mem S).1 hS with rfl | rfl | h0
    · exact absurd (empty_subset _) hi.1
    · exact absurd (sub S' hS') hi.2
    · exact h0
  refine ⟨sub, fun v hv p hp q hq z hz hvp hvq hpq hzv hzp hzq => ?_, fun X hXE hX => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mid v hv z hz hzv.symm
    obtain ⟨j, hj, rfl⟩ := mid p hp q hq hpq
    have hij : i = j := by
      by_contra h0
      exact (mem_erase.1 (hvp (mem_erase.2 ⟨fun h1 => h0 h1.symm, hj⟩))).1 rfl
    exact hpq.1 (hij ▸ hvq)
  · rw [mem] at hX
    push Not at hX
    obtain ⟨hX0, hXE', hXi⟩ := hX
    obtain ⟨k, hk⟩ := hX0
    obtain ⟨i, hiE, hiX⟩ := not_subset.1 fun h0 => hXE' (hXE.antisymm h0)
    obtain ⟨j, hj, hjX⟩ := not_subset.1 fun h0 : E.erase i ⊆ X =>
      hXi i hiE (h0.antisymm (subset_erase.2 ⟨hXE, hiX⟩))
    obtain ⟨hji, hjE⟩ := mem_erase.1 hj
    have hm : ∀ i ∈ E, E.erase i ∈ insert ∅ (insert E (E.image E.erase)) := fun i hi =>
      (mem _).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩))
    have hinc : ∀ {i j : α}, i ∈ E → j ∈ E → i ≠ j → Inc (E.erase i) (E.erase j) :=
      fun hi hj hij => ⟨fun h0 => (mem_erase.1 (h0 (mem_erase.2 ⟨hij.symm, hj⟩))).1 rfl,
        fun h0 => (mem_erase.1 (h0 (mem_erase.2 ⟨hij, hi⟩))).1 rfl⟩
    have hki : k ≠ i := fun h0 => hiX (h0 ▸ hk)
    have hkj : k ≠ j := fun h0 => hjX (h0 ▸ hk)
    exact Or.inl ⟨_, hm i hiE, _, hm j hjE, _, hm k (hXE hk), subset_erase.2 ⟨hXE, hiX⟩,
      subset_erase.2 ⟨hXE, hjX⟩, hinc hiE hjE hji.symm,
      ⟨fun h0 => hiX (h0 (mem_erase.2 ⟨hki.symm, hiE⟩)), fun h0 => (mem_erase.1 (h0 hk)).1 rfl⟩,
      hinc (hXE hk) hiE hki, hinc (hXE hk) hjE hkj⟩

theorem card_copoints_le (E : Finset α) :
    (insert ∅ (insert E (E.image E.erase))).card ≤ E.card + 2 := by
  have h1 := card_insert_le ∅ (insert E (E.image E.erase))
  have h2 := card_insert_le E (E.image E.erase)
  have h3 := card_image_le (s := E) (f := E.erase)
  omega

/-! ### The statement for the poset -/

open PosetSaturation

/-- The poset `V̂`: `v < p`, `v < q`, and `z` incomparable to the other three. -/
inductive VHat
  | v | p | q | z

instance : PartialOrder VHat where
  le x y := x = y ∨ x = .v ∧ (y = .p ∨ y = .q)
  le_refl _ := Or.inl rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_antisymm x y := by cases x <;> cases y <;> simp

theorem VHat.le_def (x y : VHat) : x ≤ y ↔ x = y ∨ x = .v ∧ (y = .p ∨ y = .q) := Iff.rfl

variable {n : ℕ}

theorem hasCopy_iff (F : Finset (Finset (Fin n))) : HasCopy VHat F ↔
    ∃ v ∈ F, ∃ p ∈ F, ∃ q ∈ F, ∃ z ∈ F,
      v ⊆ p ∧ v ⊆ q ∧ Inc p q ∧ Inc z v ∧ Inc z p ∧ Inc z q := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h : ∀ x y : VHat, φ x ⊆ φ y ↔ x ≤ y := fun x y => φ.le_iff_le
    refine ⟨_, hφ .v, _, hφ .p, _, hφ .q, _, hφ .z, ?_⟩
    simp [Inc, h, VHat.le_def]
  · rintro ⟨v, hv, p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
    let f : VHat → Finset (Fin n) := fun x => match x with
      | .v => v | .p => p | .q => q | .z => z
    have hpv : ¬ p ⊆ v := fun h0 => h3.1 (h0.trans h2)
    have hqv : ¬ q ⊆ v := fun h0 => h3.2 (h0.trans h1)
    refine ⟨OrderEmbedding.ofMapLEIff f fun x y => ?_, fun x => ?_⟩
    · cases x <;> cases y <;>
        simp [f, VHat.le_def, h1, h2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hpv, hqv]
    · cases x <;> simp [f, hv, hp, hq, hz]

/-- The definition of this file is the general one of `PosetSaturation`, for the poset `V̂`. -/
theorem saturated_iff (F : Finset (Finset (Fin n))) : Saturated VHat F ↔ Sat univ F := by
  constructor
  · rintro ⟨hfree, hsat⟩
    rw [hasCopy_iff] at hfree
    refine ⟨fun S _ => subset_univ S, fun v hv p hp q hq z hz h1 h2 h3 h4 h5 h6 =>
      hfree ⟨v, hv, p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩, fun X _ hX => ?_⟩
    obtain ⟨v, hv, p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ := (hasCopy_iff _).1 (hsat X hX)
    have irr : ∀ S : Finset (Fin n), ¬ Inc S S := fun S h0 => h0.1 subset_rfl
    rcases mem_insert.1 hz with rfl | hz'
    · refine Or.inr (Or.inl ⟨v, ?_, p, ?_, q, ?_, h1, h2, h3, h4, h5, h6⟩)
      · exact (mem_insert.1 hv).resolve_left fun h0 => irr _ (h0 ▸ h4)
      · exact (mem_insert.1 hp).resolve_left fun h0 => irr _ (h0 ▸ h5)
      · exact (mem_insert.1 hq).resolve_left fun h0 => irr _ (h0 ▸ h6)
    rcases mem_insert.1 hv with rfl | hv'
    · refine Or.inl ⟨p, ?_, q, ?_, z, hz', h1, h2, h3, h4, h5, h6⟩
      · exact (mem_insert.1 hp).resolve_left fun h0 => h3.1 (h0 ▸ h2)
      · exact (mem_insert.1 hq).resolve_left fun h0 => h3.2 (h0 ▸ h1)
    rcases mem_insert.1 hp with rfl | hp'
    · refine Or.inr (Or.inr ⟨v, hv', q, ?_, z, hz', h1, h2, h3, h4, h5, h6⟩)
      exact (mem_insert.1 hq).resolve_left fun h0 => irr _ (h0 ▸ h3)
    rcases mem_insert.1 hq with rfl | hq'
    · exact Or.inr (Or.inr ⟨v, hv', p, hp', z, hz', h2, h1, h3.symm, h4, h6, h5⟩)
    · exact absurd ⟨v, hv', p, hp', q, hq', z, hz', h1, h2, h3, h4, h5, h6⟩ hfree
  · intro h
    refine ⟨fun h0 => ?_, fun X hX => (hasCopy_iff _).2 ?_⟩
    · obtain ⟨v, hv, p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ := (hasCopy_iff _).1 h0
      exact h.free v hv p hp q hq z hz h1 h2 h3 h4 h5 h6
    · have hm : ∀ {S}, S ∈ F → S ∈ insert X F := fun hS => mem_insert_of_mem hS
      have hXm := mem_insert_self X F
      rcases h.comp X (subset_univ X) hX with
        ⟨p, hp, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩ |
        ⟨v, hv, p, hp, q, hq, h1, h2, h3, h4, h5, h6⟩ |
        ⟨v, hv, q, hq, z, hz, h1, h2, h3, h4, h5, h6⟩
      · exact ⟨X, hXm, p, hm hp, q, hm hq, z, hm hz, h1, h2, h3, h4, h5, h6⟩
      · exact ⟨v, hm hv, p, hm hp, q, hm hq, X, hXm, h1, h2, h3, h4, h5, h6⟩
      · exact ⟨v, hm hv, X, hXm, q, hm hq, z, hm hz, h1, h2, h3, h4, h5, h6⟩

/-- **The saturation number of `V̂`.** For `n ≥ 2` the smallest `V̂`-saturated families of subsets of
`[n]` have exactly `n + 2` members. -/
theorem isLeast_card_saturated (hn : 2 ≤ n) :
    IsLeast {k | ∃ F : Finset (Finset (Fin n)), Saturated VHat F ∧ F.card = k} (n + 2) := by
  have low : ∀ F : Finset (Finset (Fin n)), Saturated VHat F → n + 2 ≤ F.card := fun F hF => by
    simpa [hn] using ((saturated_iff F).1 hF).card_le.2
  refine ⟨⟨_, (saturated_iff _).2 (sat_copoints univ), ?_⟩, ?_⟩
  · exact le_antisymm (by simpa using card_copoints_le (univ : Finset (Fin n)))
      (low _ ((saturated_iff _).2 (sat_copoints univ)))
  · rintro k ⟨F, hF, rfl⟩
    exact low F hF

/-- **The dual poset.** The same number for the poset `p, q < v` and an isolated point. -/
theorem isLeast_card_saturated_dual (hn : 2 ≤ n) :
    IsLeast {k | ∃ F : Finset (Finset (Fin n)), Saturated VHatᵒᵈ F ∧ F.card = k} (n + 2) := by
  have hc : ∀ F : Finset (Finset (Fin n)), (F.image (·ᶜ)).card = F.card := fun F =>
    card_image_of_injective _ compl_injective
  obtain ⟨⟨F, hF, hFc⟩, hlow⟩ := isLeast_card_saturated hn
  refine ⟨⟨_, hF.compl, (hc F).trans hFc⟩, ?_⟩
  rintro k ⟨G, hG, rfl⟩
  exact hlow ⟨_, hG.compl, hc G⟩

end VPoint
