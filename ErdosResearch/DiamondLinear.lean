module
public import ErdosResearch.DiamondInterior
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs

/-!
# A short proof of the bound of Ivan and Jaffe, by linear algebra

A set `S ⊆ [n]` gives the linear form `a ↦ ∑ i ∈ S, a i` on `ℚⁿ`. The main step of the lower bound
for diamond-saturated families is that these forms are independent enough:

* `eq_zero_of_inA_of_nonneg`: if the sum of `a` is `≥ 0` over every minimal member and every member
  of `ℳ` (middle sets over maximal bottoms, `InM`), and `≤ 0` over `[n]`, then `a` is zero at all
  points of the minimal members. So `𝒜 ∪ ℳ` is a *balanced* collection on these points;
* `eq_zero_of_inA`: the same if all these sums are `0`, with no condition on the sum over `[n]`;
* `DiamondSaturated.eq_zero`: the members of a diamond-saturated family span `ℚⁿ`;
* `exists_erase_eq_zero`: if `∅` is not a member, they still span without one maximal member;
* `DiamondSaturated.add_one_le_card`: `|F| ≥ n + 1` (Ivan and Jaffe);
* `card_lower_linear`: `|𝒜 ∪ ℳ| ≥ n + 1 - max 1 w`, where `w` points are in no minimal member.

The proof of `eq_zero_of_inA_of_nonneg`: let `A` be a minimal member with `a ≠ 0` at some point. Let
`X` be the points where `a < 0`, with the points of `A` where `a = 0`. A minimal member inside `X`
would have `a = 0` everywhere, so it would be a proper part of `A`. So `X` contains no member and
lies in a maximal bottom `B = P ∩ Q` with `P, Q ∈ ℳ`. Outside `P` we have `a ≥ 0`, and the sum there
is at most `0`. So `a = 0` outside `P`, and outside `Q`, hence outside `B`. Then `A ⊆ B`, which is
impossible.

This replaces the nested sequence `𝒜₁ ⊋ 𝒜₂ ⊋ …` of the paper (`Peel` and `hasPair_of_small` in
`ErdosResearch/DiamondSaturation.lean`) and its double induction. The bounds are not new. What is
used from the older files: the definitions, `exists_maxBot`, `MaxBot.exists_pair` and `exists_edge`.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- **The main step.** Let the sum of `a` be `≥ 0` over every minimal member and every member of `ℳ`,
and `≤ 0` over `[n]`. Then `a` is zero at every point of every minimal member. -/
theorem eq_zero_of_inA_of_nonneg (hF : DiamondSaturated F) {a : Fin n → ℚ}
    (hA : ∀ A, InA F A → 0 ≤ ∑ i ∈ A, a i) (hM : ∀ P, InM F P → 0 ≤ ∑ i ∈ P, a i)
    (hσ : ∑ i, a i ≤ 0) {A : Finset (Fin n)} (h : InA F A) {x : Fin n} (hx : x ∈ A) :
    a x = 0 := by
  classical
  by_contra hne
  obtain ⟨B, hB, hXB⟩ := exists_maxBot hF
    (X := Finset.univ.filter fun i => a i < 0 ∨ (i ∈ A ∧ a i = 0)) fun C hC hCX => by
      have h0 : ∀ i ∈ C, a i ≤ 0 := fun i hi => by
        rcases (Finset.mem_filter.1 (hCX hi)).2 with h | h
        · exact h.le
        · exact h.2.le
      have h1 : ∀ i ∈ C, a i = 0 := (Finset.sum_eq_zero_iff_of_nonpos h0).1
        (le_antisymm (Finset.sum_nonpos h0) (hA C hC))
      have h2 : C ⊆ A := fun i hi => by
        rcases (Finset.mem_filter.1 (hCX hi)).2 with h | h
        · exact absurd (h1 i hi) h.ne
        · exact h.1
      exact hne (h1 x (h.2 C hC.1 h2 ▸ hx))
  obtain ⟨P, Q, hP, hQ, -, hBP, hBQ, hPQ⟩ := hB.exists_pair
  have key : ∀ P, InM F P → B ⊆ P → ∀ i, i ∉ P → a i = 0 := by
    intro P hP hBP i hi
    have h1 : ∀ j ∈ Pᶜ, 0 ≤ a j := fun j hj => by
      by_contra hcon
      exact Finset.mem_compl.1 hj (hBP (hXB (Finset.mem_filter.2
        ⟨Finset.mem_univ _, Or.inl (not_le.1 hcon)⟩)))
    have h2 := Finset.sum_add_sum_compl P a
    have h3 := hM P hP
    have h4 := Finset.sum_nonneg h1
    exact (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith) i (Finset.mem_compl.2 hi)
  refine not_subset_of_isBot hF hB.1 h.1 fun y hy => ?_
  by_contra hyB
  refine hyB (hXB (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨hy, ?_⟩⟩))
  by_cases hyP : y ∈ P
  · exact key Q hQ hBQ y fun hyQ => hyB (hPQ ▸ Finset.mem_inter.2 ⟨hyP, hyQ⟩)
  · exact key P hP hBP y hyP

/-- If the sum of `a` is `0` over every minimal member and every member of `ℳ`, then `a` is zero at
every point of every minimal member. -/
theorem eq_zero_of_inA (hF : DiamondSaturated F) {a : Fin n → ℚ}
    (hA : ∀ A, InA F A → ∑ i ∈ A, a i = 0) (hM : ∀ P, InM F P → ∑ i ∈ P, a i = 0)
    {A : Finset (Fin n)} (h : InA F A) {x : Fin n} (hx : x ∈ A) : a x = 0 := by
  rcases le_total (∑ i, a i) 0 with hσ | hσ
  · exact eq_zero_of_inA_of_nonneg hF (fun A h => (hA A h).ge) (fun P h => (hM P h).ge) hσ h hx
  · refine neg_eq_zero.1 (eq_zero_of_inA_of_nonneg hF (a := fun i => -a i) ?_ ?_ ?_ h hx)
    · intro A hA'; simp [hA A hA']
    · intro P hP; simp [hM P hP]
    · simpa using hσ

/-- If only the zero vector sums to `0` over every set of `𝒢`, then `𝒢` has at least `n` members. -/
theorem card_ge_of_forall_eq_zero (𝒢 : Finset (Finset (Fin n)))
    (h : ∀ a : Fin n → ℚ, (∀ S ∈ 𝒢, ∑ i ∈ S, a i = 0) → a = 0) : n ≤ 𝒢.card := by
  classical
  let φ : (Fin n → ℚ) →ₗ[ℚ] (𝒢 → ℚ) :=
    { toFun := fun a S => ∑ i ∈ S.1, a i
      map_add' := fun a b => by ext S; simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by ext S; simp [Finset.mul_sum] }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha =>
    h a fun S hS => congrFun ha ⟨S, hS⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- A diamond-saturated family is not empty. -/
theorem DiamondSaturated.nonempty (hF : DiamondSaturated F) : F.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  rcases hF.cases (S := ∅) (by simp) with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp at h

/-- A vector that sums to `0` over every member is zero: the members span `ℚⁿ`. -/
theorem DiamondSaturated.eq_zero (hF : DiamondSaturated F) {a : Fin n → ℚ}
    (h : ∀ S ∈ F, ∑ i ∈ S, a i = 0) : a = 0 := by
  classical
  obtain ⟨X, hX⟩ := hF.nonempty
  obtain ⟨A₀, hA₀, -⟩ := exists_inA hX
  funext x
  by_cases hx : ∃ A, InA F A ∧ x ∈ A
  · obtain ⟨A, hA, hxA⟩ := hx
    exact eq_zero_of_inA hF (fun A hA => h A hA.1) (fun P hP => h P hP.1) hA hxA
  · push Not at hx
    obtain ⟨S, hS, -, hxS, hS'⟩ := exists_edge hF hx hA₀
    have := h _ hS'
    rwa [Finset.sum_insert hxS, h S hS, add_zero] at this

/-- **The lower half** (`card_lower'` of `DiamondInteriorTree.lean`), by linear algebra. -/
theorem card_lower_linear (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    n + 1 ≤ (famA F ∪ famM F).card + max 1 (unc F).card := by
  classical
  have hcov : ∀ a : Fin n → ℚ, (∀ S ∈ famA F ∪ famM F, ∑ i ∈ S, a i = 0) →
      ∀ i, i ∉ unc F → a i = 0 := by
    intro a ha i hi
    obtain ⟨A, hA, hiA⟩ : Cov (famA F) i := by simpa [unc] using hi
    exact eq_zero_of_inA hF (fun C hC => ha C (Finset.mem_union_left _ (mem_famA.2 hC)))
      (fun Q hQ => ha Q (Finset.mem_union_right _ (mem_famM.2 hQ))) (mem_famA.1 hA) hiA
  rcases (unc F).eq_empty_or_nonempty with hW | ⟨w, hw⟩
  · have := card_ge_of_forall_eq_zero (famA F ∪ famM F) fun a ha =>
      funext fun i => hcov a ha i (hW ▸ Finset.notMem_empty i)
    have := le_max_left 1 (unc F).card
    omega
  · obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h =>
      h0 (Finset.subset_empty.1 h ▸ hA.1)
    obtain ⟨P, -, hP, -, -, hBP, -, -⟩ := hB.exists_pair
    have h1 := card_ge_of_forall_eq_zero
      ((famA F ∪ famM F) ∪ ((unc F).erase w).image fun i => {i}) fun a ha => by
        have hne : ∀ i, i ≠ w → a i = 0 := fun i hi => by
          by_cases hiW : i ∈ unc F
          · simpa using ha {i} (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_erase.2 ⟨hi, hiW⟩)))
          · exact hcov a (fun S hS => ha S (Finset.mem_union_left _ hS)) i hiW
        have h2 := ha P (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_famM.2 hP)))
        rw [Finset.sum_eq_single_of_mem w (hBP (hB.unc_subset hF hw)) fun i _ hi => hne i hi] at h2
        exact funext fun i => (eq_or_ne i w).elim (fun e => e ▸ h2) (hne i)
    have h2 := Finset.card_union_le (famA F ∪ famM F) (((unc F).erase w).image fun i => {i})
    have h3 := Finset.card_image_le (s := (unc F).erase w) (f := fun i => ({i} : Finset (Fin n)))
    rw [Finset.card_erase_of_mem hw] at h3
    have h4 := Finset.card_pos.2 ⟨w, hw⟩
    have h5 := le_max_right 1 (unc F).card
    omega

/-- One maximal member can be left out: the others still span `ℚⁿ`. -/
theorem exists_erase_eq_zero (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    ∃ Z ∈ F, ∀ a : Fin n → ℚ, (∀ S ∈ F.erase Z, ∑ i ∈ S, a i = 0) → a = 0 := by
  classical
  obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h =>
    h0 (Finset.subset_empty.1 h ▸ hA.1)
  obtain ⟨P, -, hP, -, -, hBP, -, -⟩ := hB.exists_pair
  have hP' := hP
  obtain ⟨-, B', -, q, -, r, hr, hd⟩ := hP'
  obtain ⟨Z', hZ', hZr⟩ := exists_inA (F := dual F) (X := rᶜ) (compl_mem_dual.2 hr)
  obtain ⟨Z, rfl⟩ : ∃ Z, Z' = Zᶜ := ⟨Z'ᶜ, (compl_compl _).symm⟩
  have hrZ : r ⊆ Z := compl_le_compl_iff_le.1 hZr
  have hZF : Z ∈ F := compl_mem_dual.1 hZ'.1
  have hmax : ∀ X ∈ F, Z ⊆ X → X = Z := fun X hX hZX =>
    compl_injective (hZ'.2 Xᶜ (compl_mem_dual.2 hX) (compl_le_compl hZX))
  have hPZ : P ⊂ Z := hd.2.2.1.trans_subset hrZ
  obtain ⟨A₀, hA₀, -⟩ := exists_inA hP.1
  refine ⟨Z, hZF, fun a ha => ?_⟩
  have hcov : ∀ A, InA F A → ∀ x ∈ A, a x = 0 := fun A hA x hx =>
    eq_zero_of_inA hF
      (fun C hC => ha C (Finset.mem_erase.2 ⟨fun e => hPZ.ne
        ((hC.2 P hP.1 (e ▸ hPZ.subset)).trans e), hC.1⟩))
      (fun Q hQ => ha Q (Finset.mem_erase.2 ⟨fun e => not_inA_dual_of_inM hQ (e ▸ hZ'), hQ.1⟩))
      hA hx
  funext x
  by_cases hx : ∃ A, InA F A ∧ x ∈ A
  · obtain ⟨A, hA, hxA⟩ := hx
    exact hcov A hA x hxA
  push Not at hx
  obtain ⟨S, hS, -, hxS, hS'⟩ := exists_edge hF hx hA₀
  have hSZ : S ≠ Z := fun e =>
    hxS (e ▸ (hmax _ hS' (e ▸ Finset.subset_insert x S)) ▸ Finset.mem_insert_self x S)
  have h1 := ha S (Finset.mem_erase.2 ⟨hSZ, hS⟩)
  by_cases hZ : insert x S = Z
  · -- the points where `a` is not zero lie in `P` and in `Z`
    have hsum : ∀ Y : Finset (Fin n), unc F ⊆ Y → ∑ i ∈ Y, a i = ∑ i, a i := fun Y hY =>
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        by_contra hne
        refine hi (hY (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
        rintro ⟨A, hA, hiA⟩
        exact hne (hcov A (mem_famA.1 hA) i hiA)
    have hUP : unc F ⊆ P := (hB.unc_subset hF).trans hBP
    have h2 := ha P (Finset.mem_erase.2 ⟨hPZ.ne, hP.1⟩)
    rw [hsum P hUP, ← hsum Z (hUP.trans hPZ.subset), ← hZ, Finset.sum_insert hxS, h1,
      add_zero] at h2
    exact h2
  · have h2 := ha _ (Finset.mem_erase.2 ⟨hZ, hS'⟩)
    rwa [Finset.sum_insert hxS, h1, add_zero] at h2

/-- **Ivan–Jaffe**, `|F| ≥ n + 1`, with the short proof. The long one is `DiamondSaturated.card_ge`. -/
theorem DiamondSaturated.add_one_le_card (hF : DiamondSaturated F) : n + 1 ≤ F.card := by
  classical
  by_cases h0 : ∅ ∈ F
  · have := card_ge_of_forall_eq_zero (F.erase ∅) fun a ha => hF.eq_zero fun S hS => by
      rcases eq_or_ne S ∅ with rfl | hne
      · simp
      · exact ha S (Finset.mem_erase.2 ⟨hne, hS⟩)
    have h1 := Finset.card_erase_of_mem h0
    have h2 := Finset.card_pos.2 ⟨_, h0⟩
    omega
  · obtain ⟨Z, hZ, h⟩ := exists_erase_eq_zero hF h0
    have := card_ge_of_forall_eq_zero _ h
    have h1 := Finset.card_erase_of_mem hZ
    have h2 := Finset.card_pos.2 ⟨_, hZ⟩
    omega

end DiamondSaturation
