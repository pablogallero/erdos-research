module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# Saturated families for a poset with a least element: the members span

Let `P` be a finite poset with a least element `⊥`, such that `⊥` is the only element below all the
others (for example, `P` has at least two atoms). A family `F` of subsets of `[n]` is *`P`-saturated*
if it contains no induced copy of `P`, but adding any other set creates one.

* `Saturated.eq_zero_of_mem_minimal`: if the sum of `a : [n] → ℚ` is `0` over every member of `F`,
  then `a` is zero at every point of every minimal member. So the members span the space of these
  points;
* `Saturated.le_card_add_card`: `n ≤ |F| + w`, where `w` points are in no minimal member;
* `Saturated.le_card_add_card_of_bounded`: if `P` has also a greatest element, with the dual
  condition, and neither `∅` nor `[n]` is a member, then `n ≤ |F| + w₀`, where `w₀` points are in no
  minimal member and in all maximal members;
* `cube_le_card_add_card`: the last statement for the cube `Q_k`, `k ≥ 2`.

For the diamond this is the main step of `ErdosResearch/DiamondLinear.lean`, with the same proof. It
also applies to the cubes `Q_k`, `k ≥ 2`, about which Ivan and Jaffe ask in arXiv:2604.06521.
It is **not** a linear lower bound for the saturation number of `Q_k`: it says nothing when `∅` is a
member (then `w = n`), or when `w₀` is close to `n`.
-/

@[expose] public section

namespace PosetSaturation

variable {n : ℕ} {P : Type*} [PartialOrder P] {F : Finset (Finset (Fin n))}

/-- `F` contains an induced copy of the poset `P`. -/
def HasCopy (P : Type*) [PartialOrder P] (F : Finset (Finset (Fin n))) : Prop :=
  ∃ φ : P ↪o Finset (Fin n), ∀ p, φ p ∈ F

/-- `F` is `P`-saturated: it has no induced copy of `P`, but adding any other set creates one. -/
def Saturated (P : Type*) [PartialOrder P] (F : Finset (Finset (Fin n))) : Prop :=
  ¬ HasCopy P F ∧ ∀ S ∉ F, HasCopy P (insert S F)

/-- A set that contains no member is the bottom of a copy of `P` whose other sets are members. -/
theorem Saturated.exists_copy [OrderBot P] (hF : Saturated P F) {X : Finset (Fin n)}
    (hX : ∀ C ∈ F, ¬ C ⊆ X) : ∃ φ : P ↪o Finset (Fin n), φ ⊥ = X ∧ ∀ p, p ≠ ⊥ → φ p ∈ F := by
  obtain ⟨φ, hφ⟩ := hF.2 X fun h => hX X h subset_rfl
  have hp : ∃ p, φ p = X := by
    by_contra hcon
    push Not at hcon
    exact hF.1 ⟨φ, fun p => (Finset.mem_insert.1 (hφ p)).resolve_left (hcon p)⟩
  obtain ⟨p, hp⟩ := hp
  have hbot : φ ⊥ = X := by
    rcases Finset.mem_insert.1 (hφ ⊥) with h | h
    · exact h
    · exact absurd (hp ▸ φ.monotone bot_le) (hX _ h)
  exact ⟨φ, hbot, fun q hq => (Finset.mem_insert.1 (hφ q)).resolve_left fun h =>
    hq (φ.injective (h.trans hbot.symm))⟩

/-- No member lies in all the sets of such a copy, apart from its bottom. -/
theorem Saturated.not_forall_subset [OrderBot P] (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥)
    (hF : Saturated P F) {φ : P ↪o Finset (Fin n)} (hφ : ∀ p, p ≠ ⊥ → φ p ∈ F)
    {A : Finset (Fin n)} (hA : A ∈ F) : ¬ ∀ p, p ≠ ⊥ → A ⊆ φ p := by
  classical
  intro h
  have hlt : ∀ p, p ≠ ⊥ → ¬ φ p ⊆ A := fun p hp hpA =>
    hp (hP p fun q hq => φ.le_iff_le.1 (hpA.trans (h q hq)))
  refine hF.1 ⟨OrderEmbedding.ofMapLEIff (fun p => if p = ⊥ then A else φ p) fun p q => ?_,
    fun p => ?_⟩
  · by_cases hp : p = ⊥ <;> by_cases hq : q = ⊥
    · simp [hp, hq]
    · simpa [hp, hq] using h q hq
    · simpa [hp, hq] using hlt p hp
    · simp [hp, hq]
  · by_cases hp : p = ⊥
    · simpa [hp] using hA
    · simpa [hp] using hφ p hp

/-- If the sum of `a` is `≥ 0` over every member and `≤ 0` over `[n]`, then `a` is zero at every point
of every minimal member. -/
theorem Saturated.eq_zero_of_nonneg [OrderBot P] (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥)
    (hF : Saturated P F) {a : Fin n → ℚ} (ha : ∀ S ∈ F, 0 ≤ ∑ i ∈ S, a i) (hσ : ∑ i, a i ≤ 0)
    {A : Finset (Fin n)} (hA : A ∈ F) (hmin : ∀ C ∈ F, C ⊆ A → C = A) {x : Fin n} (hx : x ∈ A) :
    a x = 0 := by
  classical
  by_contra hne
  obtain ⟨φ, hbot, hφ⟩ := hF.exists_copy
    (X := Finset.univ.filter fun i => a i < 0 ∨ (i ∈ A ∧ a i = 0)) fun C hC hCX => by
      have h0 : ∀ i ∈ C, a i ≤ 0 := fun i hi => by
        rcases (Finset.mem_filter.1 (hCX hi)).2 with h | h
        · exact h.le
        · exact h.2.le
      have h1 : ∀ i ∈ C, a i = 0 := (Finset.sum_eq_zero_iff_of_nonpos h0).1
        (le_antisymm (Finset.sum_nonpos h0) (ha C hC))
      have h2 : C ⊆ A := fun i hi => by
        rcases (Finset.mem_filter.1 (hCX hi)).2 with h | h
        · exact absurd (h1 i hi) h.ne
        · exact h.1
      exact hne (h1 x (hmin C hC h2 ▸ hx))
  refine hF.not_forall_subset hP hφ hA fun p hp y hy => ?_
  have hXp := hbot ▸ φ.monotone (bot_le (a := p))
  by_contra hyp
  have h1 : ∀ j ∈ (φ p)ᶜ, 0 ≤ a j := fun j hj => by
    by_contra hcon
    exact Finset.mem_compl.1 hj (hXp (Finset.mem_filter.2
      ⟨Finset.mem_univ _, Or.inl (not_le.1 hcon)⟩))
  have h2 := Finset.sum_add_sum_compl (φ p) a
  have h3 := ha _ (hφ p hp)
  have h4 := Finset.sum_nonneg h1
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith) y (Finset.mem_compl.2 hyp)
  exact hyp (hXp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨hy, h5⟩⟩))

/-- **The members span the points of the minimal members.** If the sum of `a` is `0` over every member,
then `a` is zero at every point of every minimal member. -/
theorem Saturated.eq_zero_of_mem_minimal [OrderBot P]
    (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥)
    (hF : Saturated P F) {a : Fin n → ℚ} (ha : ∀ S ∈ F, ∑ i ∈ S, a i = 0)
    {A : Finset (Fin n)} (hA : A ∈ F) (hmin : ∀ C ∈ F, C ⊆ A → C = A) {x : Fin n} (hx : x ∈ A) :
    a x = 0 := by
  rcases le_total (∑ i, a i) 0 with hσ | hσ
  · exact hF.eq_zero_of_nonneg hP (fun S hS => (ha S hS).ge) hσ hA hmin hx
  · refine neg_eq_zero.1 (hF.eq_zero_of_nonneg hP (a := fun i => -a i) (fun S hS => ?_) ?_
      hA hmin hx)
    · simp [ha S hS]
    · simpa using hσ

/-- If the sums over the members of `F` and the values on `W` determine `a`, then `n ≤ |F| + |W|`. -/
theorem le_card_add_card_of_forall (F : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (h : ∀ a : Fin n → ℚ, (∀ S ∈ F, ∑ i ∈ S, a i = 0) → (∀ i ∈ W, a i = 0) → a = 0) :
    n ≤ F.card + W.card := by
  classical
  let φ : (Fin n → ℚ) →ₗ[ℚ] (F → ℚ) × (W → ℚ) :=
    { toFun := fun a => (fun S => ∑ i ∈ S.1, a i, fun i => a i)
      map_add' := fun a b => by ext <;> simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by ext <;> simp [Finset.mul_sum] }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha =>
    h a (fun S hS => congrFun (congrArg Prod.fst ha) ⟨S, hS⟩)
      fun i hi => congrFun (congrArg Prod.snd ha) ⟨i, hi⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- `A` is a minimal member of `F`. -/
def IsMin (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∧ ∀ C ∈ F, C ⊆ A → C = A

/-- `n ≤ |F| + |W|` if every point outside `W` is in a minimal member. -/
theorem Saturated.le_card_add_card [OrderBot P] (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥)
    (hF : Saturated P F) (W : Finset (Fin n)) (hW : ∀ i ∉ W, ∃ A, IsMin F A ∧ i ∈ A) :
    n ≤ F.card + W.card := by
  refine le_card_add_card_of_forall F W fun a ha hWa => funext fun i => ?_
  by_cases hi : i ∈ W
  · exact hWa i hi
  · obtain ⟨A, hA, hiA⟩ := hW i hi
    exact hF.eq_zero_of_mem_minimal hP ha hA.1 hA.2 hiA

/-- The complements of the members of a `P`-saturated family are saturated for the dual poset. -/
theorem Saturated.compl (hF : Saturated P F) : Saturated Pᵒᵈ (F.image (·ᶜ)) := by
  classical
  have key : ∀ (Q : Type _) [PartialOrder Q] (G : Finset (Finset (Fin n))), HasCopy Q G →
      HasCopy Qᵒᵈ (G.image (·ᶜ)) := by
    rintro Q _ G ⟨φ, hφ⟩
    exact ⟨OrderEmbedding.ofMapLEIff (fun q => (φ (OrderDual.ofDual q))ᶜ) fun p q => by
      rw [compl_le_compl_iff_le, φ.le_iff_le]; rfl,
      fun q => Finset.mem_image_of_mem _ (hφ _)⟩
  have himg : ∀ G : Finset (Finset (Fin n)), (G.image (·ᶜ)).image (·ᶜ) = G := fun G => by
    rw [Finset.image_image]; simp
  refine ⟨fun h => hF.1 ?_, fun S hS => ?_⟩
  · have := key _ _ h
    rw [himg] at this
    exact this
  · have h := key _ _ (hF.2 Sᶜ fun h => hS (by simpa using Finset.mem_image_of_mem (·ᶜ) h))
    simpa using h

/-- **Posets with a least and a greatest element.** If neither `∅` nor `[n]` is a member, then
`n ≤ |F| + |W|` as soon as every point outside `W` is in a minimal member, or outside a maximal
member (a member whose complement is minimal among the complements). -/
theorem Saturated.le_card_add_card_of_bounded [OrderBot P] [OrderTop P]
    (hP : ∀ q : P, (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥) (hP' : ∀ q : P, (∀ p, p ≠ ⊤ → p ≤ q) → q = ⊤)
    (hF : Saturated P F) (h0 : ∅ ∉ F) (hbt : (⊥ : P) ≠ ⊤) (W : Finset (Fin n))
    (hW : ∀ i ∉ W, (∃ A, IsMin F A ∧ i ∈ A) ∨ ∃ A, IsMin (F.image (·ᶜ)) A ∧ i ∈ A) :
    n ≤ F.card + W.card := by
  classical
  refine le_card_add_card_of_forall F W fun a ha hWa => funext fun i => ?_
  have hcov : ∀ A, IsMin F A → ∀ x ∈ A, a x = 0 := fun A hA x hx =>
    hF.eq_zero_of_mem_minimal hP ha hA.1 hA.2 hx
  -- the points in no minimal member lie in one member, so the sum of `a` over `[n]` is zero
  have hσ : ∑ i, a i = 0 := by
    obtain ⟨φ, hbot, hφ⟩ := hF.exists_copy
      (X := Finset.univ.filter fun i => ∀ A, IsMin F A → i ∉ A) fun C hC hCX => by
        obtain ⟨A, hAC, hA⟩ := F.exists_le_minimal hC
        have hA' : IsMin F A := ⟨hA.1, fun D hD hDA => le_antisymm hDA (hA.2 hD hDA)⟩
        refine h0 ?_
        have : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
          (Finset.mem_filter.1 (hCX (hAC hx))).2 A hA' hx
        exact this ▸ hA.1
    have h1 := ha _ (hφ ⊤ hbt.symm)
    rw [← h1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    by_contra hne
    refine hx (φ.monotone (bot_le (a := (⊤ : P))) (hbot ▸ Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun A hA hxA => hne (hcov A hA x hxA)⟩))
  by_cases hi : i ∈ W
  · exact hWa i hi
  rcases hW i hi with ⟨A, hA, hiA⟩ | ⟨A, hA, hiA⟩
  · exact hcov A hA i hiA
  · refine hF.compl.eq_zero_of_mem_minimal (P := Pᵒᵈ) (fun q hq => ?_) (fun S hS => ?_)
      hA.1 hA.2 hiA
    · exact hP' (OrderDual.ofDual q) fun p hp => hq (OrderDual.toDual p) hp
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS
      have := Finset.sum_add_sum_compl T a
      rw [ha T hT, hσ, zero_add] at this
      exact this

/-- **Cubes.** Let `k ≥ 2` and let `F` be a `Q_k`-saturated family without `∅` and `[n]`. If every point
outside `W` is in a minimal member or outside a maximal member, then `n ≤ |F| + |W|`. -/
theorem cube_le_card_add_card {k : ℕ} (hk : 2 ≤ k) (hF : Saturated (Finset (Fin k)) F)
    (h0 : ∅ ∉ F) (W : Finset (Fin n))
    (hW : ∀ i ∉ W, (∃ A, IsMin F A ∧ i ∈ A) ∨ ∃ A, IsMin (F.image (·ᶜ)) A ∧ i ∈ A) :
    n ≤ F.card + W.card := by
  classical
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  have hbot : ∀ q : Finset (Fin k), (∀ p, p ≠ ⊥ → q ≤ p) → q = ⊥ := fun q hq => by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := Finset.mem_singleton.1 (hq {⟨0, by omega⟩} (by simp) hx)
    have h2 := Finset.mem_singleton.1 (hq {⟨1, by omega⟩} (by simp) hx)
    exact h01 (h1.symm.trans h2)
  refine hF.le_card_add_card_of_bounded hbot (fun q hq => ?_) h0 ?_ W hW
  · refine compl_injective ?_
    rw [compl_top]
    exact hbot _ fun p hp => by
      have := hq pᶜ (by simpa using hp)
      simpa using compl_le_compl this
  · intro h
    have : (⟨0, by omega⟩ : Fin k) ∈ (⊥ : Finset (Fin k)) := h ▸ Finset.mem_univ _
    simp at this

end PosetSaturation
