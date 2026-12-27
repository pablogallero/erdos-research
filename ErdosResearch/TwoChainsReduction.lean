module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Zorn

/-!
# Saturated families for `2C₂` (two disjoint chains of two points): a chain through every inclusion

A family `F` of finite sets is *`2C₂`-saturated* if it has no induced copy of `2C₂` (`S ⊂ X`,
`T ⊂ W`, and no other inclusion between the four), but adding any other set creates one.

* `free_of_chain`: if some chain `C` of sets passes through every inclusion of `F` (whenever `T ⊂ W`
  in `F`, there is `Z ∈ C` with `T ⊆ Z ⊆ W`), then `F` has no induced `2C₂`;
* `Saturated.exists_maxChain`: a `2C₂`-saturated family contains a *maximal* chain that passes
  through every inclusion, and no set can be added to the family without losing this.

That a saturated family contains a maximal chain is a theorem of Keszegh, Lemons, Martin, Pálvölgyi
and Patkós. With `M = {∅, {1}, {1, 2}, …, [n]}` the second statement says that `F` is a maximal
family with `T ⊂ W → max T < min ([n] \ W)`. This turns lower bounds for `sat*(n, 2C₂)` into a
question about such families (`notes/poset-span.md`).
-/

@[expose] public section

namespace TwoChains

variable {α : Type*} {F : Finset (Finset α)}

/-- `S ⊂ X` and `T ⊂ W` form an induced `2C₂`: no other inclusion between the four sets. -/
def Copy (S X T W : Finset α) : Prop :=
  S ⊂ X ∧ T ⊂ W ∧ ¬ S ⊆ W ∧ ¬ T ⊆ X ∧ ¬ W ⊆ S ∧ ¬ X ⊆ T

/-- `F` has no induced copy of `2C₂`. -/
def Free (F : Finset (Finset α)) : Prop :=
  ∀ S ∈ F, ∀ X ∈ F, ∀ T ∈ F, ∀ W ∈ F, ¬ Copy S X T W

/-- `F` is `2C₂`-saturated. -/
def Saturated [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  Free F ∧ ∀ X ∉ F, ¬ Free (insert X F)

/-- The sets of `C` pass through every inclusion of `F`. -/
def Through (C : Set (Finset α)) (F : Finset (Finset α)) : Prop :=
  ∀ T ∈ F, ∀ W ∈ F, T ⊂ W → ∃ Z ∈ C, T ⊆ Z ∧ Z ⊆ W

/-- A chain through every inclusion excludes an induced `2C₂`. -/
theorem free_of_chain {C : Set (Finset α)} (hC : IsChain (· ⊆ ·) C) (h : Through C F) : Free F := by
  rintro S hS X hX T hT W hW ⟨hSX, hTW, h1, h2, -, -⟩
  obtain ⟨Y, hY, hSY, hYX⟩ := h S hS X hX hSX
  obtain ⟨Z, hZ, hTZ, hZW⟩ := h T hT W hW hTW
  rcases hC.total hY hZ with hYZ | hZY
  · exact h1 (hSY.trans (hYZ.trans hZW))
  · exact h2 (hTZ.trans (hZY.trans hYX))

variable [DecidableEq α]

/-- If a chain passes through every inclusion of a saturated family, every set comparable to the
whole chain is a member. -/
theorem Saturated.mem_of_comparable (hF : Saturated F) {C : Set (Finset α)}
    (hC : IsChain (· ⊆ ·) C) (h : Through C F) {X : Finset α} (hX : ∀ Z ∈ C, X ⊆ Z ∨ Z ⊆ X) :
    X ∈ F := by
  by_contra hXF
  refine hF.2 X hXF (free_of_chain (hC.insert fun Z hZ _ => hX Z hZ) fun T hT W hW hTW => ?_)
  rcases Finset.mem_insert.1 hT with rfl | hT
  · exact ⟨T, Set.mem_insert _ _, subset_rfl, hTW.subset⟩
  rcases Finset.mem_insert.1 hW with rfl | hW
  · exact ⟨W, Set.mem_insert _ _, hTW.subset, subset_rfl⟩
  obtain ⟨Z, hZ, h1, h2⟩ := h T hT W hW hTW
  exact ⟨Z, Set.mem_insert_of_mem _ hZ, h1, h2⟩

/-- The union of the members strictly inside `W`. -/
def below (F : Finset (Finset α)) (W : Finset α) : Finset α :=
  (F.filter (· ⊂ W)).sup id

theorem subset_below {T W : Finset α} (hT : T ∈ F) (h : T ⊂ W) : T ⊆ below F W :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hT, h⟩)

theorem below_subset (F : Finset (Finset α)) (W : Finset α) : below F W ⊆ W :=
  Finset.sup_le fun _ hT => (Finset.mem_filter.1 hT).2.subset

/-- In a family without `2C₂`, the sets of members below two members are nested. -/
theorem Free.nested (hF : Free F) {X W : Finset α} (hX : X ∈ F) (hW : W ∈ F) :
    (∀ S ∈ F, S ⊂ X → S ⊂ W) ∨ (∀ T ∈ F, T ⊂ W → T ⊂ X) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨S, hS, hSX, hSW⟩, T, hT, hTW, hTX⟩ := hcon
  refine hF S hS X hX T hT W hW ⟨hSX, hTW, fun hs => ?_, fun ht => ?_, fun hs => ?_, fun ht => ?_⟩
  · rcases hs.eq_or_ssubset with rfl | hs
    · exact hTX (hTW.trans hSX)
    · exact hSW hs
  · rcases ht.eq_or_ssubset with rfl | ht
    · exact hSW (hSX.trans hTW)
    · exact hTX ht
  · exact hTX (hTW.trans_subset (hs.trans hSX.subset))
  · exact hSW (hSX.trans_subset (ht.trans hTW.subset))

/-- The sets `below F W`, for the members `W`, form a chain. -/
theorem Free.isChain_below (hF : Free F) : IsChain (· ⊆ ·) (below F '' (F : Set (Finset α))) := by
  have mono : ∀ {U V : Finset α}, (∀ S ∈ F, S ⊂ U → S ⊂ V) → below F U ⊆ below F V := fun h =>
    Finset.sup_le fun S hS =>
      subset_below (Finset.mem_filter.1 hS).1 (h S (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS).2)
  rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ -
  exact (hF.nested hU hV).imp mono mono

/-- **A `2C₂`-saturated family contains a maximal chain `M` that passes through every inclusion**,
and it is maximal among the families with this property: a set that can be added without losing it
is already a member. -/
theorem Saturated.exists_maxChain (hF : Saturated F) : ∃ M : Set (Finset α),
    IsMaxChain (· ⊆ ·) M ∧ (∀ X ∈ M, X ∈ F) ∧ Through M F ∧
      ∀ X, Through M (insert X F) → X ∈ F := by
  have h0 : Through (below F '' (F : Set (Finset α))) F := fun T hT W hW h =>
    ⟨below F W, ⟨W, hW, rfl⟩, subset_below hT h, below_subset F W⟩
  obtain ⟨M, hM, hsub⟩ := hF.1.isChain_below.exists_maxChain
  refine ⟨M, hM, fun X hX => hF.mem_of_comparable hF.1.isChain_below h0 fun Z hZ =>
    hM.isChain.total hX (hsub hZ), fun T hT W hW h => ?_, fun X hX => ?_⟩
  · obtain ⟨Z, hZ, hT, hW⟩ := h0 T hT W hW h
    exact ⟨Z, hsub hZ, hT, hW⟩
  · by_contra hXF
    exact hF.2 X hXF (free_of_chain hM.isChain hX)

end TwoChains
