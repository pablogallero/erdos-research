module
public import ErdosResearch.PosetSaturationSpan
public import Mathlib.Tactic.Linarith

/-!
# Saturated families for forks have at least `n + 1` members

The fork `V_k` has one bottom point and `k` pairwise incomparable points above it. This file proves that,
for `k ≥ 2`, every `V_k`-saturated family of subsets of `[n]` has at least `n + 1` members
(`fork_add_one_le_card`), and the same for the dual poset (`fork_dual_add_one_le_card`).

For `k = 2` the bound is known and best possible (Ferrara et al. 2017). For `k = 3` the published lower bound
is `n / 2` (arXiv:2507.08353), and for `k ≥ 4` it is `(n + 1) / 9`, from a theorem on more general posets
(arXiv:2509.10294). It is not claimed that `n + 1` is best possible for `k ≥ 3`: for `k = 3` and `n = 3, 4, 5`
the exact value is `2 n`.

**The proof.** Let the sum of `a : [n] → ℚ` be `0` over every member. Then `a = 0` on the minimal members
(`PosetSaturationSpan`). Let `i` be in no minimal member, and let `S` be a smallest member that contains `i`.
Then `S ∖ {i}` is a member (`erase_mem`): if not, adding it creates a copy of the fork. It is not the bottom
of the copy, because it contains a minimal member; and if it is a tooth, `S` can take its place. So `a i = 0`.
-/

@[expose] public section

namespace PosetSaturation

open Finset

variable {n : ℕ} {P : Type*} [PartialOrder P] {F : Finset (Finset (Fin n))}

/-- If `S` is a smallest member that contains `i`, and `S ∖ {i}` contains a member, then `S ∖ {i}` is a
member. Here every point of `P` but the bottom is maximal. -/
theorem Saturated.erase_mem [OrderBot P] (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥)
    (hmax : ∀ p q : P, p ≠ ⊥ → p ≤ q → p = q) (hF : Saturated P F) {S M : Finset (Fin n)} {i : Fin n}
    (hS : S ∈ F) (hSmin : ∀ C ∈ F, i ∈ C → C ⊆ S → C = S) (hM : M ∈ F)
    (hMS : M ⊆ S.erase i) : S.erase i ∈ F := by
  classical
  by_contra hX
  obtain ⟨φ, hφ⟩ := hF.2 _ hX
  have hρ : ∃ ρ, φ ρ = S.erase i := by
    by_contra hcon
    push Not at hcon
    exact hF.1 ⟨φ, fun p => (mem_insert.1 (hφ p)).resolve_left (hcon p)⟩
  obtain ⟨ρ, hρ⟩ := hρ
  have hφ' : ∀ p, p ≠ ρ → φ p ∈ F := fun p hp =>
    (mem_insert.1 (hφ p)).resolve_left fun h0 => hp (φ.injective (h0.trans hρ.symm))
  by_cases hρ0 : ρ = ⊥
  · subst hρ0
    exact hF.not_forall_subset hP hφ' hM fun p _ => hMS.trans (hρ ▸ φ.monotone bot_le)
  · have h1 : ∀ q, q ≠ ρ → ¬ S ⊆ φ q := fun q hq h0 =>
      hq (hmax ρ q hρ0 (φ.le_iff_le.1 (hρ ▸ (erase_subset _ _).trans h0))).symm
    have h2 : ∀ p, p ≠ ρ → (φ p ⊆ S ↔ p ≤ ρ) := fun p hp => by
      refine ⟨fun h0 => ?_, fun h0 => (hρ ▸ φ.monotone h0 : φ p ⊆ S.erase i).trans
        (erase_subset _ _)⟩
      have hip : i ∉ φ p := fun hip => h1 p hp (hSmin _ (hφ' p hp) hip h0).ge
      exact φ.le_iff_le.1 (hρ ▸ subset_erase.2 ⟨h0, hip⟩)
    refine hF.1 ⟨OrderEmbedding.ofMapLEIff (fun p => if p = ρ then S else φ p) fun p q => ?_,
      fun p => ?_⟩
    · by_cases hp : p = ρ <;> by_cases hq : q = ρ
      · simp [hp, hq]
      · simpa [hp, hq] using iff_of_false (h1 q hq) fun h0 => hq (hmax ρ q hρ0 h0).symm
      · simpa [hp, hq] using h2 p hp
      · simp [hp, hq]
    · by_cases hp : p = ρ
      · simpa [hp] using hS
      · simpa [hp] using hφ' p hp

/-- **The bound for posets of height two with a bottom.** Let `⊥` be the only point of `P` below all the
others, and every other point maximal. Then a `P`-saturated family has at least `n + 1` members. -/
theorem Saturated.add_one_le_card [OrderBot P] [Nontrivial P]
    (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥)
    (hmax : ∀ p q : P, p ≠ ⊥ → p ≤ q → p = q) (hF : Saturated P F) : n + 1 ≤ F.card := by
  classical
  -- `[n]` is not a tooth of a copy
  have htop : ∀ (φ : P ↪o Finset (Fin n)) (p : P), p ≠ ⊥ → φ p ≠ univ := fun φ p hp h0 => by
    have hall : ∀ q, q ≤ p := fun q => φ.le_iff_le.1 (h0 ▸ subset_univ _)
    exact hp (hP p fun q hq => (hmax q p hq (hall q)).ge)
  obtain ⟨p₀, hp₀⟩ := exists_ne (⊥ : P)
  have hU : univ ∈ F := by
    by_contra h0
    obtain ⟨φ, hφ⟩ := hF.2 _ h0
    refine hF.1 ⟨φ, fun p => (mem_insert.1 (hφ p)).resolve_left fun h1 => ?_⟩
    by_cases hp : p = ⊥
    · refine hp₀ (le_bot_iff.1 (φ.le_iff_le.1 ?_))
      rw [← hp, h1]
      exact subset_univ _
    · exact htop φ p hp h1
  have hsmall : ∀ i, ∃ S ∈ F, i ∈ S ∧ ∀ C ∈ F, i ∈ C → C ⊆ S → C = S := fun i => by
    obtain ⟨S, -, hS⟩ := (F.filter (i ∈ ·)).exists_le_minimal (mem_filter.2 ⟨hU, mem_univ i⟩)
    have h1 := mem_filter.1 hS.1
    exact ⟨S, h1.1, h1.2, fun C hC hiC hCS => hCS.antisymm (hS.2 (mem_filter.2 ⟨hC, hiC⟩) hCS)⟩
  have hdiff : ∀ {a : Fin n → ℚ} {S : Finset (Fin n)} {i : Fin n}, i ∈ S → ∑ j ∈ S, a j = 0 →
      ∑ j ∈ S.erase i, a j = 0 → a i = 0 := fun {a S i} hi h1 h2 => by
    have := add_sum_erase S a hi
    rwa [h1, h2, add_zero] at this
  by_cases h0 : ∅ ∈ F
  · -- `∅` is a member: the others determine `a`
    have h1 := le_card_add_card_of_forall (F.erase ∅) ∅ fun a ha _ => funext fun i => by
      have ha' : ∀ S ∈ F, ∑ j ∈ S, a j = 0 := fun S hS => by
        by_cases hS0 : S = ∅
        · simp [hS0]
        · exact ha S (mem_erase.2 ⟨hS0, hS⟩)
      obtain ⟨S, hS, hiS, hSmin⟩ := hsmall i
      exact hdiff hiS (ha' S hS) (ha' _ (hF.erase_mem hP hmax hS hSmin h0 (empty_subset _)))
    have h2 := card_erase_add_one h0
    simp only [card_empty, add_zero] at h1
    omega
  -- `∅` is not a member: the members other than `[n]` determine `a`
  obtain ⟨φ₀, -, hφ₀⟩ := hF.exists_copy (X := ∅) fun C hC hC0 => h0 (subset_empty.1 hC0 ▸ hC)
  have hmin0 : ∀ a : Fin n → ℚ, (∀ S ∈ F, S ≠ univ → ∑ j ∈ S, a j = 0) → ∑ j, a j ≤ 0 →
      ∀ A ∈ F, A ≠ univ → (∀ C ∈ F, C ⊆ A → C = A) → ∀ x ∈ A, a x = 0 := by
    intro a ha hσ A hA hAU hAmin x hx
    by_contra hne
    obtain ⟨φ, hbot, hφ⟩ := hF.exists_copy
      (X := univ.filter fun i => a i < 0 ∨ (i ∈ A ∧ a i = 0)) fun C hC hCX => by
        have h1 : ∀ i ∈ C, a i ≤ 0 := fun i hi => by
          rcases (mem_filter.1 (hCX hi)).2 with h | h
          · exact h.le
          · exact h.2.le
        by_cases hCU : C = univ
        · exact hne ((sum_eq_zero_iff_of_nonpos fun i _ => h1 i (hCU ▸ mem_univ i)).1
            (ha A hA hAU) x hx)
        have h2 : ∀ i ∈ C, a i = 0 := (sum_eq_zero_iff_of_nonpos h1).1 (ha C hC hCU)
        have h3 : C ⊆ A := fun i hi => by
          rcases (mem_filter.1 (hCX hi)).2 with h | h
          · exact absurd (h2 i hi) h.ne
          · exact h.1
        exact hne (h2 x (hAmin C hC h3 ▸ hx))
    refine hF.not_forall_subset hP hφ hA fun p hp y hy => ?_
    have hXp := hbot ▸ φ.monotone (bot_le (a := p))
    by_contra hyp
    have h1 : ∀ j ∈ (φ p)ᶜ, 0 ≤ a j := fun j hj => by
      by_contra hcon
      exact mem_compl.1 hj (hXp (mem_filter.2 ⟨mem_univ _, Or.inl (not_le.1 hcon)⟩))
    have h2 := sum_add_sum_compl (φ p) a
    have h3 := ha _ (hφ p hp) (htop φ p hp)
    have h4 := sum_nonneg h1
    have h5 := (sum_eq_zero_iff_of_nonneg h1).1 (by linarith) y (mem_compl.2 hyp)
    exact hyp (hXp (mem_filter.2 ⟨mem_univ _, Or.inr ⟨hy, h5⟩⟩))
  have h1 := le_card_add_card_of_forall (F.erase univ) ∅ fun a ha _ => funext fun i => by
    have ha' : ∀ S ∈ F, S ≠ univ → ∑ j ∈ S, a j = 0 := fun S hS hSU =>
      ha S (mem_erase.2 ⟨hSU, hS⟩)
    by_cases hi : ∃ A ∈ F, A ≠ univ ∧ (∀ C ∈ F, C ⊆ A → C = A) ∧ i ∈ A
    · obtain ⟨A, hA, hAU, hAmin, hiA⟩ := hi
      rcases le_total (∑ j, a j) 0 with hσ | hσ
      · exact hmin0 a ha' hσ A hA hAU hAmin i hiA
      · exact neg_eq_zero.1 (hmin0 (fun j => - a j) (fun S hS hSU => by simp [ha' S hS hSU])
          (by simpa using hσ) A hA hAU hAmin i hiA)
    obtain ⟨S, hS, hiS, hSmin⟩ := hsmall i
    obtain ⟨M, hMS, hM⟩ := F.exists_le_minimal hS
    have hMmin : ∀ C ∈ F, C ⊆ M → C = M := fun C hC hCM => hCM.antisymm (hM.2 hC hCM)
    have hMU : M ≠ univ := fun h2 => htop φ₀ p₀ hp₀
      ((hMmin _ (hφ₀ p₀ hp₀) (h2 ▸ subset_univ _)).trans h2)
    have hiM : i ∉ M := fun h2 => hi ⟨M, hM.1, hMU, hMmin, h2⟩
    have hSi := hF.erase_mem hP hmax hS hSmin hM.1 (subset_erase.2 ⟨hMS, hiM⟩)
    have hSiU : S.erase i ≠ univ := fun h2 => notMem_erase i S (h2 ▸ mem_univ i)
    by_cases hSU : S = univ
    · -- `[n]` is the only member that contains `i`; then `{i}` has no place in a copy
      exfalso
      by_cases hiF : {i} ∈ F
      · have h2 := hSmin _ hiF (mem_singleton_self i) (singleton_subset_iff.2 hiS)
        have h3 : M ⊆ ({i} : Finset (Fin n)).erase i := h2 ▸ subset_erase.2 ⟨hMS, hiM⟩
        rw [erase_singleton] at h3
        exact h0 (subset_empty.1 h3 ▸ hM.1)
      obtain ⟨ψ, hψ⟩ := hF.2 _ hiF
      by_cases h2 : ψ ⊥ = {i}
      · have h3 : ψ p₀ ∈ F := (mem_insert.1 (hψ p₀)).resolve_left fun h3 =>
          hp₀ (ψ.injective (h3.trans h2.symm))
        have h4 : i ∈ ψ p₀ := (h2 ▸ ψ.monotone bot_le : {i} ⊆ ψ p₀) (mem_singleton_self i)
        exact htop ψ p₀ hp₀ ((hSmin _ h3 h4 (hSU ▸ subset_univ _)).trans hSU)
      · have h3 : ψ ⊥ ∈ F := (mem_insert.1 (hψ ⊥)).resolve_left h2
        have h4 : ∃ ρ, ψ ρ = {i} := by
          by_contra hcon
          push Not at hcon
          exact hF.1 ⟨ψ, fun p => (mem_insert.1 (hψ p)).resolve_left (hcon p)⟩
        obtain ⟨ρ, hρ⟩ := h4
        rcases subset_singleton_iff.1 (hρ ▸ ψ.monotone bot_le : ψ ⊥ ⊆ {i}) with h5 | h5
        · exact h0 (h5 ▸ h3)
        · exact h2 h5
    · exact hdiff hiS (ha' S hS hSU) (ha' _ hSi hSiU)
  have h2 := card_erase_add_one hU
  simp only [card_empty, add_zero] at h1
  omega

/-- The fork with `k` teeth: a bottom point, and `k` pairwise incomparable points above it. -/
inductive Fork (k : ℕ)
  | root
  | tooth (j : Fin k)

instance (k : ℕ) : PartialOrder (Fork k) where
  le x y := x = y ∨ x = .root
  le_refl _ := Or.inl rfl
  le_trans x y z h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · exact Or.inr rfl
  le_antisymm x y h1 h2 := by
    rcases h1 with rfl | rfl
    · rfl
    · exact h2.elim Eq.symm Eq.symm

theorem Fork.le_def {k : ℕ} (x y : Fork k) : x ≤ y ↔ x = y ∨ x = .root := Iff.rfl

instance (k : ℕ) : OrderBot (Fork k) where
  bot := .root
  bot_le _ := Or.inr rfl

/-- **Forks.** For `k ≥ 2`, a family of subsets of `[n]` that is saturated for the fork with `k` teeth has at
least `n + 1` members. -/
theorem fork_add_one_le_card {k : ℕ} (hk : 2 ≤ k) (hF : Saturated (Fork k) F) : n + 1 ≤ F.card := by
  have h01 : (Fork.tooth ⟨0, by omega⟩ : Fork k) ≠ Fork.tooth ⟨1, by omega⟩ := by simp
  have : Nontrivial (Fork k) := ⟨_, _, h01⟩
  have hbot : (⊥ : Fork k) = .root := rfl
  refine hF.add_one_le_card (fun q hq => ?_) fun p q hp hpq =>
    ((Fork.le_def p q).1 hpq).resolve_right hp
  rcases hq (.tooth ⟨0, by omega⟩) (by simp [hbot]) with h1 | h1
  · rcases hq (.tooth ⟨1, by omega⟩) (by simp [hbot]) with h2 | h2
    · exact absurd (h1.symm.trans h2) h01
    · exact h2
  · exact h1

/-- The same bound for the dual poset: `k` pairwise incomparable points below one. -/
theorem fork_dual_add_one_le_card {k : ℕ} (hk : 2 ≤ k) (hF : Saturated (Fork k)ᵒᵈ F) :
    n + 1 ≤ F.card :=
  (fork_add_one_le_card hk hF.compl).trans card_image_le

end PosetSaturation
