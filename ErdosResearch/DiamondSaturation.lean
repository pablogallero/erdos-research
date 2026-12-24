module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Preorder.Finite

/-!
# The induced saturation number of the diamond is `n + 1`

A family `F` of subsets of `[n]` is *diamond-saturated* if it has no induced copy of the diamond
`D₂` (a bottom, a top and two incomparable middle sets), but adding any new set creates one.
Ivan and Jaffe proved that the smallest such family has exactly `n + 1` members. This file proves:

* `ivan_jaffe_diamond_saturation`: the minimum size is `n + 1`;
* `DiamondSaturated.card_ge_add_two`: if neither `∅` nor `[n]` is in `F`, then `|F| ≥ n + 2`;
* `saturated_card_eq_iff`: the saturated families with `n + 1` members are exactly the chains of
  that size, the star `{∅} ∪ {{i}}`, and the family of complements of that star.

The definitions `IsDiamond`, `HasDiamond`, `DiamondSaturated`, `saturatedSizes`, `satDiam` and the
statement of `ivan_jaffe_diamond_saturation` are copied from the problem of that name in
`leanprover/lean-eval` (Apache-2.0).

## Sources

The lower bound follows M.-R. Ivan and S. Jaffe, *The Exact Saturation Number for the Diamond*,
arXiv:2604.06521 (2026), who also conjectured the classification. The classification and the bound
`n + 2` were claimed first by L. Eriksson, *Exact Extremal Rigidity and a Dimensional Phase
Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids*, Zenodo,
doi:10.5281/zenodo.24658509 (2026). The proofs of both here were found without that text.

## Changes with respect to Ivan and Jaffe

* The nested sequence `𝒜₁ ⊋ 𝒜₂ ⊋ …` is encoded by a level and a representative of each point
  (`Peel`).
* The acyclic-graph count is replaced by an induction that contracts one direction of the cube
  at a time (`cube_forest`, `cube_trace`), which also gives the case `∅ ∈ F`.
* That `G(ℬ)` and `H(𝒴)` are disjoint comes from one injection of `[n]` into `F`, without the case
  analysis of the paper (`card_of_inG_inG`).
* A set that is both minimal and maximal in `F` already forces `n + 2` members
  (`card_of_isolated`), where the paper uses `|F| < 3n/2`.
* The case "all `A_i` are singletons and `ℬ` is empty" of the first corollary needs no argument:
  then `|𝒜| ≥ n` and the largest member of `𝒜` is not empty (`corollary_covered`).
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- `a b c d` form an induced copy of the diamond inside `𝒫([n])`: `a` is the bottom, `d` the top,
and `b`, `c` are incomparable middles. -/
def IsDiamond (a b c d : Finset (Fin n)) : Prop :=
  a ⊂ b ∧ a ⊂ c ∧ b ⊂ d ∧ c ⊂ d ∧ ¬ b ⊆ c ∧ ¬ c ⊆ b

/-- The family `F` contains an induced diamond among its members. -/
def HasDiamond (F : Finset (Finset (Fin n))) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, IsDiamond a b c d

/-- `F` is diamond-saturated: it has no induced diamond, but adding any set `S ∉ F` creates one. -/
def DiamondSaturated (F : Finset (Finset (Fin n))) : Prop :=
  ¬ HasDiamond F ∧ ∀ S : Finset (Fin n), S ∉ F → HasDiamond (insert S F)

theorem IsDiamond.swap {a b c d : Finset (Fin n)} (h : IsDiamond a b c d) : IsDiamond a c b d :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- A set outside a saturated family is the bottom, a middle or the top of a diamond. -/
theorem DiamondSaturated.cases (hF : DiamondSaturated F)
    {S : Finset (Fin n)} (hS : S ∉ F) :
    (∃ p ∈ F, ∃ q ∈ F, ∃ r ∈ F, IsDiamond S p q r) ∨
    (∃ a ∈ F, ∃ c ∈ F, ∃ d ∈ F, IsDiamond a S c d) ∨
    (∃ a ∈ F, ∃ p ∈ F, ∃ q ∈ F, IsDiamond a p q S) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := hF.2 S hS
  have hab := h.1.ne
  have hac := h.2.1.ne
  have hbd := h.2.2.1.ne
  have hcd := h.2.2.2.1.ne
  have had := (h.1.trans h.2.2.1).ne
  have hbc : b ≠ c := fun e => h.2.2.2.2.1 (e ▸ subset_rfl)
  rw [Finset.mem_insert] at ha hb hc hd
  rcases ha with rfl | ha
  · exact Or.inl ⟨b, hb.resolve_left (Ne.symm hab), c, hc.resolve_left (Ne.symm hac), d,
      hd.resolve_left (Ne.symm had), h⟩
  rcases hb with rfl | hb
  · exact Or.inr (Or.inl ⟨a, ha, c, hc.resolve_left (Ne.symm hbc), d,
      hd.resolve_left (Ne.symm hbd), h⟩)
  rcases hc with rfl | hc
  · exact Or.inr (Or.inl ⟨a, ha, b, hb, d, hd.resolve_left (Ne.symm hcd), h.swap⟩)
  rcases hd with rfl | hd
  · exact Or.inr (Or.inr ⟨a, ha, b, hb, c, hc, h⟩)
  · exact absurd ⟨a, ha, b, hb, c, hc, d, hd, h⟩ hF.1

/-- `A` is an inclusion-minimal member of `F`. -/
def InA (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∧ ∀ X ∈ F, X ⊆ A → X = A

theorem exists_inA {X : Finset (Fin n)} (hX : X ∈ F) :
    ∃ A, InA F A ∧ A ⊆ X := by
  obtain ⟨A, hAX, hA⟩ := F.exists_le_minimal hX
  exact ⟨A, ⟨hA.prop, fun Y hY hYA => le_antisymm hYA (hA.le_of_le hY hYA)⟩, hAX⟩

/-- `X` is the bottom of a diamond whose other three sets are in `F`. -/
def IsBot (F : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Prop :=
  ∃ p ∈ F, ∃ q ∈ F, ∃ r ∈ F, IsDiamond X p q r

/-- The family `ℬ` of the paper. -/
def InB (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  IsBot F B ∧ (∀ X, IsBot F X → B ⊆ X → X = B) ∧ ∀ A, InA F A → ¬ B ⊆ A

/-- The family `G(ℬ)` of the paper. -/
def InG (F : Finset (Finset (Fin n))) (P : Finset (Fin n)) : Prop :=
  P ∈ F ∧ ∃ B, InB F B ∧ ∃ q ∈ F, ∃ r ∈ F, IsDiamond B P q r

theorem not_subset_of_isBot (hF : DiamondSaturated F)
    {B X : Finset (Fin n)} (hB : IsBot F B) (hX : X ∈ F) : ¬ X ⊆ B := by
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := hB
  intro hXB
  exact hF.1 ⟨X, hX, p, hp, q, hq, r, hr, lt_of_le_of_lt hXB h.1, lt_of_le_of_lt hXB h.2.1, h.2.2⟩

theorem not_inA_of_inG {P : Finset (Fin n)} (hP : InG F P) :
    ¬ InA F P := by
  obtain ⟨-, B, hB, q, -, r, -, h⟩ := hP
  exact fun hmin => hB.2.2 P hmin h.1.subset

/-- `𝒜 ∪ ℬ` is `C₂`-saturated, in the form in which it is used. -/
theorem trichotomy (hF : DiamondSaturated F) (X : Finset (Fin n)) :
    (∃ A, InA F A ∧ A ⊆ X) ∨ (∃ A, InA F A ∧ X ⊂ A) ∨ ∃ B, InB F B ∧ X ⊆ B := by
  classical
  by_cases hX : X ∈ F
  · exact Or.inl (exists_inA hX)
  rcases hF.cases hX with h | ⟨a, ha, c, -, d, -, h⟩ | ⟨a, ha, p, -, q, -, h⟩
  · obtain ⟨B, hXB, hB⟩ := (Finset.univ.filter (IsBot F)).exists_le_maximal
      (Finset.mem_filter.2 ⟨Finset.mem_univ X, h⟩)
    have hBb : IsBot F B := (Finset.mem_filter.1 hB.prop).2
    by_cases hA : ∃ A, InA F A ∧ B ⊆ A
    · obtain ⟨A, hA, hBA⟩ := hA
      refine Or.inr (Or.inl ⟨A, hA, lt_of_le_of_ne (le_trans hXB hBA) ?_⟩)
      rintro rfl
      exact hX hA.1
    · refine Or.inr (Or.inr
        ⟨B, ⟨hBb, fun Y hY hBY => ?_, fun A _ hBA => hA ⟨A, ‹InA F A›, hBA⟩⟩, hXB⟩)
      · exact le_antisymm (hB.le_of_ge (Finset.mem_filter.2 ⟨Finset.mem_univ Y, hY⟩) hBY) hBY
  · obtain ⟨A, hA, hAa⟩ := exists_inA ha
    exact Or.inl ⟨A, hA, hAa.trans h.1.subset⟩
  · obtain ⟨A, hA, hAa⟩ := exists_inA ha
    exact Or.inl ⟨A, hA, hAa.trans (h.1.trans h.2.2.1).subset⟩

/-- A member of `ℬ` is the intersection of the two middles of any of its diamonds. -/
theorem InB.exists_pair {B : Finset (Fin n)} (hB : InB F B) :
    ∃ P Q, InG F P ∧ InG F Q ∧ P ≠ Q ∧ B ⊆ P ∧ B ⊆ Q ∧ P ∩ Q = B := by
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := hB.1
  refine ⟨p, q, ⟨hp, B, hB, q, hq, r, hr, h⟩, ⟨hq, B, hB, p, hp, r, hr, h.swap⟩,
    fun e => h.2.2.2.2.1 (e ▸ subset_rfl), h.1.subset, h.2.1.subset, ?_⟩
  refine hB.2.1 _ ⟨p, hp, q, hq, r, hr, ?_, ?_, h.2.2⟩ (Finset.subset_inter h.1.subset h.2.1.subset)
  · exact lt_of_le_of_ne Finset.inter_subset_left
      fun e => h.2.2.2.2.1 (Finset.inter_eq_left.1 e)
  · exact lt_of_le_of_ne Finset.inter_subset_right
      fun e => h.2.2.2.2.2 (Finset.inter_eq_right.1 e)

/-- Contracting directions of the cube: a family with an edge in every direction of `W` and a
subfamily `V₁` that is constant on `W` has at least `|W| + |V₁|` members. -/
theorem cube_forest (W : Finset (Fin n)) : ∀ V V₁ : Finset (Finset (Fin n)), V₁ ⊆ V →
    (∀ X ∈ V₁, ∀ Y ∈ V₁, ∀ i ∈ W, i ∈ X → i ∈ Y) →
    (∀ i ∈ W, ∃ S ∈ V, i ∉ S ∧ insert i S ∈ V) → W.card + V₁.card ≤ V.card := by
  classical
  induction W using Finset.induction_on with
  | empty => intro V V₁ h _ _; simpa using Finset.card_le_card h
  | insert i W hi ih =>
    intro V V₁ h hc hV
    have key := ih (V.image (·.erase i)) (V₁.image (·.erase i)) (Finset.image_subset_image h) ?_ ?_
    · have h1 : (V₁.image (·.erase i)).card = V₁.card := by
        refine Finset.card_image_of_injOn fun X hX Y hY e => ?_
        have h1 := hc X hX Y hY i (Finset.mem_insert_self _ _)
        have h2 := hc Y hY X hX i (Finset.mem_insert_self _ _)
        by_cases hiX : i ∈ X
        · rw [← Finset.insert_erase hiX, ← Finset.insert_erase (h1 hiX)]
          exact congrArg _ e
        · have hiY : i ∉ Y := fun hiY => hiX (h2 hiY)
          simpa [Finset.erase_eq_of_notMem hiX, Finset.erase_eq_of_notMem hiY] using e
      have h2 : (V.image (·.erase i)).card < V.card := by
        refine lt_of_le_of_ne Finset.card_image_le fun e => ?_
        obtain ⟨S, hS, hiS, hS'⟩ := hV i (Finset.mem_insert_self _ _)
        have := Finset.card_image_iff.1 e hS hS'
          (by simp [Finset.erase_eq_of_notMem hiS, Finset.erase_insert hiS])
        exact hiS (this ▸ Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem hi]
      omega
    · intro X' hX' Y' hY' j hj
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hX'
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
      intro hjX
      have := Finset.mem_erase.1 hjX
      exact Finset.mem_erase.2 ⟨this.1, hc X hX Y hY j (Finset.mem_insert_of_mem hj) this.2⟩
    · intro j hj
      obtain ⟨S, hS, hjS, hS'⟩ := hV j (Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      refine ⟨S.erase i, Finset.mem_image_of_mem _ hS, fun h => hjS (Finset.mem_erase.1 h).2, ?_⟩
      rw [← Finset.erase_insert_of_ne hji]
      exact Finset.mem_image_of_mem _ hS'

/-- A transversal bound: if every `h`-subset of `U` contains a member of `K` and all members are
nonempty, then `|K| ≥ |U| - h + 1`. -/
theorem card_cover (U : Finset (Fin n)) (h : ℕ) (K : Finset (Finset (Fin n)))
    (hne : ∀ A ∈ K, A.Nonempty) (hK : ∀ Y ⊆ U, Y.card = h → ∃ A ∈ K, A ⊆ Y) :
    U.card + 1 ≤ K.card + h := by
  classical
  choose f hf using hne
  by_contra hlt
  set T := K.attach.image fun A => f A.1 A.2 with hT
  have h1 : T.card ≤ K.card := by simpa using (Finset.card_image_le (s := K.attach)
    (f := fun A => f A.1 A.2))
  have h2 := Finset.le_card_sdiff T U
  obtain ⟨Y, hY, hYh⟩ := Finset.exists_subset_card_eq (s := U \ T) (n := h) (by omega)
  obtain ⟨A, hA, hAY⟩ := hK Y (hY.trans Finset.sdiff_subset) hYh
  exact (Finset.mem_sdiff.1 (hY (hAY (hf A hA)))).2
    (Finset.mem_image.2 ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩)

/-- If `i` lies in no minimal member, every minimal member `A` is below an edge of `F` in
direction `i`. -/
theorem exists_edge (hF : DiamondSaturated F) {i : Fin n} (hi : ∀ A, InA F A → i ∉ A)
    {A : Finset (Fin n)} (hA : InA F A) :
    ∃ S ∈ F, A ⊆ S ∧ i ∉ S ∧ insert i S ∈ F := by
  classical
  by_contra hcon
  push Not at hcon
  -- a minimal member inside `insert i S` is inside `S`
  have hdown : ∀ {D S : Finset (Fin n)}, D ∈ F → D ⊆ insert i S →
      ∃ D', InA F D' ∧ D' ⊆ D ∧ D' ⊆ S := by
    intro D S hD hDS
    obtain ⟨D', hD', hD'D⟩ := exists_inA hD
    exact ⟨D', hD', hD'D, fun x hx => (Finset.mem_insert.1 (hDS (hD'D hx))).resolve_left
      fun e => hi D' hD' (e ▸ hx)⟩
  have hiA := hi A hA
  have hAi : insert i A ∉ F := hcon A hA.1 subset_rfl hiA
  have hex : ∃ B ∈ F, A ⊂ B ∧ i ∉ B ∧ ∃ C ∈ F, B ⊂ C ∧ i ∈ C := by
    rcases hF.cases hAi with h | ⟨a, ha, b, hb, c, hc, h⟩ | ⟨a, ha, p, hp, q, -, h⟩
    · exact absurd (Finset.subset_insert i A) (not_subset_of_isBot hF h hA.1)
    · obtain ⟨D, hD, hDa, hDA⟩ := hdown ha h.1.subset
      have hDA' : D = A := hA.2 D hD.1 hDA
      subst hDA'
      have hDb : D ⊂ b := lt_of_le_of_lt hDa h.2.1
      exact ⟨b, hb, hDb, fun hib => h.2.2.2.2.1 (Finset.insert_subset hib hDb.subset), c, hc,
        h.2.2.2.1, h.2.2.1.subset (Finset.mem_insert_self _ _)⟩
    · exfalso
      obtain ⟨D, hD, hDa, hDA⟩ := hdown ha (h.1.trans h.2.2.1).subset
      have hDA' : D = A := hA.2 D hD.1 hDA
      subst hDA'
      have h1 := Finset.card_lt_card (lt_of_le_of_lt hDa h.1)
      have h2 := Finset.card_lt_card h.2.2.1
      rw [Finset.card_insert_of_notMem hiA] at h2
      omega
  obtain ⟨B₀, hB₀, hB₀'⟩ := hex
  obtain ⟨B, hBmax⟩ := (F.filter fun B => A ⊂ B ∧ i ∉ B ∧ ∃ C ∈ F, B ⊂ C ∧ i ∈ C).exists_maximal
    ⟨B₀, Finset.mem_filter.2 ⟨hB₀, hB₀'⟩⟩
  obtain ⟨hB, hAB, hiB, C, hC, hBC, hiC⟩ := Finset.mem_filter.1 hBmax.prop
  have hBi : insert i B ∉ F := hcon B hB hAB.subset hiB
  have hBiC : insert i B ⊆ C := Finset.insert_subset hiC hBC.subset
  rcases hF.cases hBi with h | ⟨z, hz, y, hy, x, hx, h⟩ | ⟨z, hz, p, hp, q, hq, h⟩
  · exact absurd (Finset.subset_insert i B) (not_subset_of_isBot hF h hB)
  · obtain ⟨Z, hZ, hZz, hZB⟩ := hdown hz h.1.subset
    have hZB' : Z ⊂ B := lt_of_le_of_ne hZB fun e => by
      subst e
      exact hAB.ne (hZ.2 A hA.1 hAB.subset)
    have hyB : ¬ y ⊆ B := fun hyB => h.2.2.2.2.2 (hyB.trans (Finset.subset_insert _ _))
    have hBx : B ⊂ x := lt_of_le_of_lt (Finset.subset_insert i B) h.2.2.1
    have hBy : B ⊆ y := by
      by_contra hBy
      exact hF.1 ⟨Z, hZ.1, B, hB, y, hy, x, hx, hZB', lt_of_le_of_lt hZz h.2.1, hBx, h.2.2.2.1,
        hBy, hyB⟩
    have hiy : i ∉ y := fun hiy => h.2.2.2.2.1 (Finset.insert_subset hiy hBy)
    exact hyB (hBmax.le_of_ge (Finset.mem_filter.2 ⟨hy, lt_of_lt_of_le hAB hBy, hiy, x, hx,
      h.2.2.2.1, h.2.2.1.subset (Finset.mem_insert_self _ _)⟩) hBy)
  · exact hF.1 ⟨z, hz, p, hp, q, hq, C, hC, h.1, h.2.1, lt_of_lt_of_le h.2.2.1 hBiC,
      lt_of_lt_of_le h.2.2.2.1 hBiC, h.2.2.2.2⟩

/-- Lemma 5 of Ferrara et al.: a saturated family containing `∅` has at least `n + 1` members. -/
theorem card_of_empty_mem (hF : DiamondSaturated F) (h0 : ∅ ∈ F) : n + 1 ≤ F.card := by
  have hA : InA F ∅ := ⟨h0, fun X _ hX => Finset.subset_empty.1 hX⟩
  have hi : ∀ i : Fin n, ∀ A, InA F A → i ∉ A := by
    intro i A hA'
    rw [← hA'.2 ∅ h0 (Finset.empty_subset _)]
    exact Finset.notMem_empty i
  have := cube_forest (Finset.univ : Finset (Fin n)) F {∅} (by simpa using h0) (by simp) (by
    intro i _
    obtain ⟨S, hS, -, hiS, hS'⟩ := exists_edge hF (hi i) hA
    exact ⟨S, hS, hiS, hS'⟩)
  simpa using this

/-- Removing a point `i` from a minimal member gives the bottom of a diamond. -/
theorem isBot_erase (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A) {i : Fin n}
    (hi : i ∈ A) : IsBot F (A.erase i) := by
  have hlt := Finset.erase_ssubset hi
  have hno : ∀ X ∈ F, ¬ X ⊂ A.erase i := fun X hX h =>
    (h.trans hlt).ne (hA.2 X hX (h.trans hlt).subset)
  have hn : A.erase i ∉ F := fun h => hlt.ne (hA.2 _ h hlt.subset)
  rcases hF.cases hn with h | ⟨a, ha, c, -, d, -, h⟩ | ⟨a, ha, p, -, q, -, h⟩
  · exact h
  · exact absurd h.1 (hno a ha)
  · exact absurd (h.1.trans h.2.2.1) (hno a ha)

theorem exists_large_missing (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A)
    {i : Fin n} (hi : i ∈ A) : ∃ D ∈ F, i ∉ D ∧ A.erase i ⊂ D := by
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := isBot_erase hF hA hi
  by_contra hcon
  push Not at hcon
  have hsub : ∀ X ∈ F, A.erase i ⊂ X → A ⊆ X := by
    intro X hX hAX
    have hiX : i ∈ X := by
      by_contra hiX
      exact hcon X hX hiX hAX
    rw [← Finset.insert_erase hi]
    exact Finset.insert_subset hiX hAX.subset
  have hp' := hsub p hp h.1
  have hq' := hsub q hq h.2.1
  refine hF.1 ⟨A, hA.1, p, hp, q, hq, r, hr, lt_of_le_of_ne hp' ?_, lt_of_le_of_ne hq' ?_, h.2.2⟩
  · rintro rfl; exact h.2.2.2.2.1 hq'
  · rintro rfl; exact h.2.2.2.2.2 hp'

/-- At least `|A| + 1` members have size at least `|A|`, for `A` minimal. -/
theorem card_large (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A) :
    A.card + 1 ≤ (F.filter fun X => A.card ≤ X.card).card := by
  classical
  have h : ∀ i ∈ A, ∃ D ∈ F, i ∉ D ∧ A.erase i ⊂ D := fun i hi => exists_large_missing hF hA hi
  choose! D hD hiD hAD using h
  have hinj : Set.InjOn D A := by
    intro i hi j hj e
    by_contra hij
    exact hiD j hj (e ▸ (hAD i hi).subset (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩))
  have hAn : A ∉ A.image D := fun h => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
    exact hiD i hi (e.symm ▸ hi)
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_insert_of_notMem hAn,
    Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.2 ⟨hA.1, le_rfl⟩)
    (Finset.image_subset_iff.2 fun i hi => Finset.mem_filter.2 ⟨hD i hi, ?_⟩))
  have h1 := Finset.card_lt_card (hAD i hi)
  rw [Finset.card_erase_of_mem hi] at h1
  omega

theorem exists_inside_insert (hF : DiamondSaturated F) {B : Finset (Fin n)} (hB : InB F B)
    {i : Fin n} (hi : i ∉ B) : ∃ X ∈ F, X ⊆ insert i B ∧ i ∈ X := by
  have key : ∀ X ∈ F, X ⊆ insert i B → ∃ X ∈ F, X ⊆ insert i B ∧ i ∈ X := by
    intro X hX hXB
    refine ⟨X, hX, hXB, ?_⟩
    by_contra hiX
    exact not_subset_of_isBot hF hB.1 hX fun x hx =>
      (Finset.mem_insert.1 (hXB hx)).resolve_left fun e => hiX (e ▸ hx)
  by_cases hBi : insert i B ∈ F
  · exact key _ hBi subset_rfl
  rcases hF.cases hBi with h | ⟨a, ha, c, -, d, -, h⟩ | ⟨a, ha, p, -, q, -, h⟩
  · exact absurd (hB.2.1 _ h (Finset.subset_insert _ _) ▸ Finset.mem_insert_self i B) hi
  · exact key a ha h.1.subset
  · exact key a ha (h.1.trans h.2.2.1).subset

/-- `x` lies in some member of `𝒜`. -/
def Cov (𝒜 : Finset (Finset (Fin n))) (x : Fin n) : Prop := ∃ T ∈ 𝒜, x ∈ T

/-- `T` avoids the representatives of all levels below the level of `x`. -/
def Clean (𝒜 : Finset (Finset (Fin n))) (l : Fin n → ℕ) (r : Fin n → Fin n) (x : Fin n)
    (T : Finset (Fin n)) : Prop :=
  ∀ z, Cov 𝒜 z → l z < l x → r z ∉ T

/-- The nested sequence `𝒜 = 𝒜₁ ⊋ 𝒜₂ ⊋ …` of the paper, encoded by a level `l x` (the index `i` with
`x ∈ A_i`) and a representative `r x` (the point `a_i`) for every covered point `x`. -/
structure Peel (𝒜 : Finset (Finset (Fin n))) (l : Fin n → ℕ) (r : Fin n → Fin n) : Prop where
  cov : ∀ x, Cov 𝒜 x → Cov 𝒜 (r x)
  lev : ∀ x, Cov 𝒜 x → l (r x) = l x
  rep : ∀ x y, Cov 𝒜 x → Cov 𝒜 y → l y = l x → r y = r x
  mem_iff : ∀ x, Cov 𝒜 x → ∀ T ∈ 𝒜, Clean 𝒜 l r x T → (x ∈ T ↔ r x ∈ T)
  exists_mem : ∀ x, Cov 𝒜 x → ∃ S ∈ 𝒜, Clean 𝒜 l r x S ∧ r x ∈ S

theorem exists_peel (𝒜 : Finset (Finset (Fin n))) : ∃ l r, Peel 𝒜 l r := by
  classical
  induction 𝒜 using Finset.strongInduction with
  | H 𝒜 ih =>
  by_cases hne : ∃ x, Cov 𝒜 x
  swap
  · push Not at hne
    exact ⟨fun _ => 0, id, ⟨fun x h => absurd h (hne x), fun x h => absurd h (hne x),
      fun x _ h => absurd h (hne x), fun x h => absurd h (hne x), fun x h => absurd h (hne x)⟩⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (Cov 𝒜))
    (fun i => (𝒜.filter (i ∈ ·)).card) ⟨x₀, by simpa using hx₀⟩
  replace ha : Cov 𝒜 a := (Finset.mem_filter.1 ha).2
  let same : Fin n → Prop := fun x => ∀ T ∈ 𝒜, (x ∈ T ↔ a ∈ T)
  set 𝒜' := 𝒜.filter (a ∉ ·) with h𝒜'
  have hsame_a : same a := fun _ _ => Iff.rfl
  have hcov' : ∀ x, Cov 𝒜 x → ¬ same x → Cov 𝒜' x := by
    intro x hx hs
    by_contra hcon
    apply hs
    have hsub : 𝒜.filter (x ∈ ·) ⊆ 𝒜.filter (a ∈ ·) := by
      intro T hT
      obtain ⟨hT, hxT⟩ := Finset.mem_filter.1 hT
      refine Finset.mem_filter.2 ⟨hT, ?_⟩
      by_contra haT
      exact hcon ⟨T, Finset.mem_filter.2 ⟨hT, haT⟩, hxT⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
    intro T hT
    have := Finset.ext_iff.1 heq T
    simpa [hT] using this
  have hcov : ∀ x, Cov 𝒜' x → Cov 𝒜 x ∧ ¬ same x := by
    rintro x ⟨T, hT, hxT⟩
    obtain ⟨hT, haT⟩ := Finset.mem_filter.1 hT
    exact ⟨⟨T, hT, hxT⟩, fun hs => haT ((hs T hT).1 hxT)⟩
  have hlt : 𝒜' ⊂ 𝒜 := by
    obtain ⟨T, hT, haT⟩ := ha
    exact Finset.filter_ssubset.2 ⟨T, hT, by simpa using haT⟩
  obtain ⟨l', r', hp⟩ := ih 𝒜' hlt
  let l : Fin n → ℕ := fun x => if same x then 0 else l' x + 1
  let r : Fin n → Fin n := fun x => if same x then a else r' x
  have ls : ∀ x, same x → l x = 0 := fun x h => ite_eq_left h
  have ln : ∀ x, ¬ same x → l x = l' x + 1 := fun x h => ite_eq_right h
  have rs : ∀ x, same x → r x = a := fun x h => ite_eq_left h
  have rn : ∀ x, ¬ same x → r x = r' x := fun x h => ite_eq_right h
  refine ⟨l, r, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases hs : same x
    · rw [rs x hs]; exact ha
    · rw [rn x hs]; exact (hcov _ (hp.cov x (hcov' x hx hs))).1
  · intro x hx
    by_cases hs : same x
    · rw [rs x hs, ls x hs, ls a hsame_a]
    · have h1 := hcov' x hx hs
      rw [rn x hs, ln x hs, ln _ (hcov _ (hp.cov x h1)).2, hp.lev x h1]
  · intro x y hx hy h
    by_cases hs : same x
    · have hsy : same y := by
        by_contra hsy
        rw [ls x hs, ln y hsy] at h
        omega
      rw [rs x hs, rs y hsy]
    · have hsy : ¬ same y := by
        intro hsy
        rw [ln x hs, ls y hsy] at h
        omega
      rw [ln x hs, ln y hsy] at h
      rw [rn x hs, rn y hsy]
      exact hp.rep x y (hcov' x hx hs) (hcov' y hy hsy) (by omega)
  · intro x hx T hT hcl
    by_cases hs : same x
    · rw [rs x hs]; exact hs T hT
    · rw [rn x hs]
      have haT : a ∉ T := by
        have := hcl a ha (by rw [ls a hsame_a, ln x hs]; omega)
        rwa [rs a hsame_a] at this
      refine hp.mem_iff x (hcov' x hx hs) T (Finset.mem_filter.2 ⟨hT, haT⟩) fun z hz hzx => ?_
      obtain ⟨hz1, hz2⟩ := hcov z hz
      have := hcl z hz1 (by rw [ln z hz2, ln x hs]; omega)
      rwa [rn z hz2] at this
  · intro x hx
    by_cases hs : same x
    · obtain ⟨T, hT, haT⟩ := ha
      refine ⟨T, hT, fun z _ hz => ?_, by rw [rs x hs]; exact haT⟩
      rw [ls x hs] at hz
      omega
    · obtain ⟨S, hS, hcl, hrS⟩ := hp.exists_mem x (hcov' x hx hs)
      obtain ⟨hS, haS⟩ := Finset.mem_filter.1 hS
      refine ⟨S, hS, fun z hz hzx => ?_, by rw [rn x hs]; exact hrS⟩
      by_cases hsz : same z
      · rw [rs z hsz]; exact haS
      · rw [rn z hsz]
        rw [ln z hsz, ln x hs] at hzx
        exact hcl z (hcov' z hz hsz) (by omega)

variable {𝒜 : Finset (Finset (Fin n))} {l : Fin n → ℕ} {r : Fin n → Fin n}

theorem Peel.rr (hp : Peel 𝒜 l r) {x : Fin n} (hx : Cov 𝒜 x) : r (r x) = r x :=
  hp.rep x (r x) hx (hp.cov x hx) (hp.lev x hx)

theorem Peel.notMem (hp : Peel 𝒜 l r) {x z : Fin n} {T : Finset (Fin n)} (hT : T ∈ 𝒜)
    (hcl : Clean 𝒜 l r x T) (hz : Cov 𝒜 z) (hzx : l z < l x) : z ∉ T :=
  fun h => hcl z hz hzx ((hp.mem_iff z hz T hT fun w hw hwz => hcl w hw (hwz.trans hzx)).1 h)

theorem Peel.mem_of_level (hp : Peel 𝒜 l r) {x y : Fin n} {S : Finset (Fin n)} (hS : S ∈ 𝒜)
    (hcl : Clean 𝒜 l r x S) (hx : Cov 𝒜 x) (hrS : r x ∈ S) (hy : Cov 𝒜 y) (hyx : l y = l x) :
    y ∈ S := by
  refine (hp.mem_iff y hy S hS fun z hz hzy => hcl z hz (hyx ▸ hzy)).2 ?_
  rwa [hp.rep x y hx hy hyx]

/-- Distinct representatives give distinct members of `𝒜`. -/
theorem Peel.card_reps (hp : Peel 𝒜 l r) (R : Finset (Fin n))
    (hR : ∀ a ∈ R, Cov 𝒜 a ∧ r a = a) :
    ∃ T ⊆ 𝒜, T.card = R.card ∧ ∀ X ∈ T, ∃ a ∈ R, Clean 𝒜 l r a X ∧ a ∈ X := by
  classical
  have h : ∀ a ∈ R, ∃ S ∈ 𝒜, Clean 𝒜 l r a S ∧ r a ∈ S := fun a ha => hp.exists_mem a (hR a ha).1
  choose! S hS hcl hrS using h
  have hlt : ∀ a ∈ R, ∀ b ∈ R, S a = S b → ¬ l a < l b := by
    intro a ha b hb e hab
    refine hp.notMem (hS b hb) (hcl b hb) (hR a ha).1 hab ?_
    rw [← e, ← (hR a ha).2, (hR a ha).2]
    have := hrS a ha
    rwa [(hR a ha).2] at this
  refine ⟨R.image S, Finset.image_subset_iff.2 hS, Finset.card_image_of_injOn ?_, ?_⟩
  · intro a ha b hb e
    have h1 := hlt a ha b hb e
    have h2 := hlt b hb a ha e.symm
    rw [← (hR a ha).2, ← (hR b hb).2]
    exact hp.rep b a (hR b hb).1 (hR a ha).1 (by omega)
  · intro X hX
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hX
    refine ⟨a, ha, hcl a ha, ?_⟩
    have := hrS a ha
    rwa [(hR a ha).2] at this

/-- `P` contains every covered point `y ≠ x` of level at most that of `x`, except perhaps
representatives of lower levels. -/
def Above (𝒜 : Finset (Finset (Fin n))) (l : Fin n → ℕ) (r : Fin n → Fin n) (x : Fin n)
    (P : Finset (Fin n)) : Prop :=
  ∀ y, Cov 𝒜 y → l y ≤ l x → y ≠ x → (r y ≠ y ∨ l y = l x) → y ∈ P

/-- The pair of members of `𝒢` attached to a non-representative `x`. -/
def HasPair (𝒜 𝒢 : Finset (Finset (Fin n))) (l : Fin n → ℕ) (r : Fin n → Fin n) (x : Fin n) :
    Prop :=
  ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢, P ≠ Q ∧ x ∉ P ∧ Above 𝒜 l r x P ∧ Above 𝒜 l r x Q

theorem card_nonreps {𝒢 : Finset (Finset (Fin n))} (N : Finset (Fin n))
    (hN : ∀ x ∈ N, Cov 𝒜 x ∧ r x ≠ x) (h : ∀ x ∈ N, HasPair 𝒜 𝒢 l r x) :
    N.card ≤ 𝒢.card ∧ (N.Nonempty → N.card + 1 ≤ 𝒢.card) := by
  classical
  choose! P hP Q hQ hPQ hxP hPa hQa using h
  have hinj : Set.InjOn P N := by
    have key : ∀ x ∈ N, ∀ y ∈ N, P x = P y → l y ≤ l x → x = y := by
      intro x hx y hy e hyx
      by_contra hne
      exact hxP y hy (e ▸ hPa x hx y (hN y hy).1 hyx (Ne.symm hne) (Or.inl (hN y hy).2))
    intro x hx y hy e
    rcases le_total (l y) (l x) with h | h
    · exact key x hx y hy e h
    · exact (key y hy x hx e.symm h).symm
  have hcard : (N.image P).card = N.card := Finset.card_image_of_injOn hinj
  have hsub : N.image P ⊆ 𝒢 := Finset.image_subset_iff.2 hP
  refine ⟨hcard ▸ Finset.card_le_card hsub, fun hne => ?_⟩
  obtain ⟨x, hx, hmax⟩ := N.exists_max_image l hne
  have hQx : Q x ∉ N.image P := by
    intro hQx
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hQx
    by_cases hyx : y = x
    · subst hyx; exact hPQ y hy e
    · exact hxP y hy (e ▸ hQa x hx y (hN y hy).1 (hmax y hy) hyx (Or.inl (hN y hy).2))
  have := Finset.card_le_card (Finset.insert_subset (hQ x hx) hsub)
  rwa [Finset.card_insert_of_notMem hQx, hcard] at this

open Classical in
/-- The family `𝒜` of minimal members. -/
noncomputable def famA (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := F.filter (InA F)

open Classical in
/-- The family `G(ℬ)`. -/
noncomputable def famG (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := F.filter (InG F)

theorem mem_famA {A : Finset (Fin n)} : A ∈ famA F ↔ InA F A := by
  classical
  simp only [famA, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_famG {A : Finset (Fin n)} : A ∈ famG F ↔ InG F A := by
  classical
  simp only [famG, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

variable {l : Fin n → ℕ} {r : Fin n → Fin n}

open Classical in
/-- The points of lower level than `x`. -/
noncomputable def low (𝒜 : Finset (Finset (Fin n))) (l : Fin n → ℕ) (x : Fin n) :
    Finset (Fin n) := Finset.univ.filter fun z => Cov 𝒜 z ∧ l z < l x

theorem mem_low {𝒜 : Finset (Finset (Fin n))} {x z : Fin n} :
    z ∈ low 𝒜 l x ↔ Cov 𝒜 z ∧ l z < l x := by
  classical
  simp [low]

/-- The set `(S* \ {x}) ∪ Y` of the paper. -/
def zset (𝒜 : Finset (Finset (Fin n))) (l : Fin n → ℕ) (r : Fin n → Fin n) (x : Fin n)
    (S Y : Finset (Fin n)) (z : Fin n) : Prop :=
  (z ∈ S ∧ z ≠ x) ∨ (Cov 𝒜 z ∧ l z < l x ∧ r z ≠ z) ∨ z ∈ Y

/-- If `(S* \ {x}) ∪ Y` is inside a member of `ℬ`, we get the pair for `x`, and both sets
contain `Y`. -/
theorem pair_of_subset (hF : DiamondSaturated F) (hp : Peel (famA F) l r) {x : Fin n}
    (hx : Cov (famA F) x) {S Y B : Finset (Fin n)} (hS : InA F S)
    (hcl : Clean (famA F) l r x S) (hrS : r x ∈ S) (hB : InB F B)
    (hZ : ∀ z, zset (famA F) l r x S Y z → z ∈ B) :
    ∃ P ∈ famG F, ∃ Q ∈ famG F, P ≠ Q ∧ x ∉ P ∧ Above (famA F) l r x P ∧
      Above (famA F) l r x Q ∧ Y ⊆ P ∧ Y ⊆ Q := by
  have hS' := mem_famA.2 hS
  have hxB : x ∉ B := fun hxB => not_subset_of_isBot hF hB.1 hS.1 fun z hz => by
    by_cases hzx : z = x
    · exact hzx ▸ hxB
    · exact hZ z (Or.inl ⟨hz, hzx⟩)
  have hab : ∀ y, Cov (famA F) y → l y ≤ l x → y ≠ x → (r y ≠ y ∨ l y = l x) → y ∈ B := by
    intro y hy hyx hne h
    rcases hyx.lt_or_eq with hlt | heq
    · exact hZ y (Or.inr (Or.inl ⟨hy, hlt, h.resolve_right hlt.ne⟩))
    · exact hZ y (Or.inl ⟨hp.mem_of_level hS' hcl hx hrS hy heq, hne⟩)
  have hYB : Y ⊆ B := fun y hy => hZ y (Or.inr (Or.inr hy))
  obtain ⟨P, Q, hP, hQ, hPQ, hBP, hBQ, hint⟩ := hB.exists_pair
  have hor : x ∉ P ∨ x ∉ Q := by
    by_contra hcon
    push Not at hcon
    exact hxB (hint ▸ Finset.mem_inter.2 hcon)
  rcases hor with hxP | hxQ
  · exact ⟨P, mem_famG.2 hP, Q, mem_famG.2 hQ, hPQ, hxP, fun y a b c d => hBP (hab y a b c d),
      fun y a b c d => hBQ (hab y a b c d), hYB.trans hBP, hYB.trans hBQ⟩
  · exact ⟨Q, mem_famG.2 hQ, P, mem_famG.2 hP, hPQ.symm, hxQ, fun y a b c d => hBQ (hab y a b c d),
      fun y a b c d => hBP (hab y a b c d), hYB.trans hBQ, hYB.trans hBP⟩

/-- A minimal member inside `(S* \ {x}) ∪ Y` is clean below `x`, is inside `(S \ {x}) ∪ Y` and is
not inside `S`. -/
theorem clean_of_subset (hp : Peel (famA F) l r) {x : Fin n} (hx : Cov (famA F) x)
    {S Y A : Finset (Fin n)} (hS : InA F S) (hcl : Clean (famA F) l r x S) (hrS : r x ∈ S)
    (hYS : ∀ y ∈ Y, y ∉ S) (hYl : ∀ y ∈ Y, Cov (famA F) y → ¬ l y < l x) (hA : InA F A)
    (hAZ : ∀ z ∈ A, zset (famA F) l r x S Y z) :
    Clean (famA F) l r x A ∧ x ∉ A ∧ ¬ A ⊆ S ∧ ∀ z ∈ A, z ∈ S ∨ z ∈ Y := by
  have hxS : x ∈ S := hp.mem_of_level (mem_famA.2 hS) hcl hx hrS hx rfl
  have hcA : Clean (famA F) l r x A := by
    intro z hz hzx hrz
    rcases hAZ _ hrz with h | h | h
    · exact hcl z hz hzx h.1
    · exact h.2.2 (hp.rr hz)
    · exact hYl _ h (hp.cov z hz) (by rw [hp.lev z hz]; exact hzx)
  have hsub : ∀ z ∈ A, (z ∈ S ∧ z ≠ x) ∨ z ∈ Y := by
    intro z hz
    rcases hAZ z hz with h | h | h
    · exact Or.inl h
    · exact absurd hz (hp.notMem (mem_famA.2 hA) hcA h.1 h.2.1)
    · exact Or.inr h
  have hxA : x ∉ A := fun hxA => (hsub x hxA).elim (fun h => h.2 rfl) fun h => hYS x h hxS
  refine ⟨hcA, hxA, fun hAS => hxA ?_, fun z hz => (hsub z hz).imp And.left id⟩
  rw [hS.2 A hA.1 hAS]
  exact hxS

/-- Main proposition of the paper (no assumption on the uncovered set). -/
theorem hasPair_of_small (hF : DiamondSaturated F) (hp : Peel (famA F) l r) {m : ℕ}
    (hm : ∀ A, InA F A → A.card ≤ m) (hsmall : (famA F).card + (famG F).card + m ≤ n) :
    ∀ k, ∀ x, l x = k → Cov (famA F) x → r x ≠ x → HasPair (famA F) (famG F) l r x := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hxk hx hrx
  obtain ⟨S, hS, hcl, hrS⟩ := hp.exists_mem x hx
  have hS' := mem_famA.1 hS
  have hxS : x ∈ S := hp.mem_of_level hS hcl hx hrS hx rfl
  have hSm := hm S hS'
  have hSpos : 0 < S.card := Finset.card_pos.2 ⟨x, hxS⟩
  set D := low (famA F) l x with hD
  set U := Finset.univ \ (S ∪ D) with hU
  have hUmem : ∀ y ∈ U, y ∉ S ∧ (Cov (famA F) y → ¬ l y < l x) := by
    intro y hy
    have h := (Finset.mem_sdiff.1 hy).2
    rw [Finset.mem_union, not_or] at h
    exact ⟨h.1, fun h1 h2 => h.2 (mem_low.2 ⟨h1, h2⟩)⟩
  by_cases hY : ∃ Y ⊆ U, Y.card = m - S.card + 1 ∧
      ∀ A, InA F A → ¬ ∀ z ∈ A, zset (famA F) l r x S Y z
  · obtain ⟨Y, hYU, hYc, hYA⟩ := hY
    let Z := Finset.univ.filter (zset (famA F) l r x S Y)
    have hZmem : ∀ z, z ∈ Z ↔ zset (famA F) l r x S Y z := fun z => by simp [Z]
    rcases trichotomy hF Z with ⟨A, hA, hAZ⟩ | ⟨A, hA, hZA⟩ | ⟨B, hB, hZB⟩
    · exact absurd (fun z hz => (hZmem z).1 (hAZ hz)) (hYA A hA)
    · exfalso
      have h1 : S.erase x ∪ Y ⊆ Z := by
        intro z hz
        rw [hZmem]
        rcases Finset.mem_union.1 hz with h | h
        · exact Or.inl ⟨(Finset.mem_erase.1 h).2, (Finset.mem_erase.1 h).1⟩
        · exact Or.inr (Or.inr h)
      have h2 : Disjoint (S.erase x) Y := Finset.disjoint_left.2 fun z hz hzY =>
        (hUmem z (hYU hzY)).1 (Finset.mem_erase.1 hz).2
      have h3 := Finset.card_le_card h1
      rw [Finset.card_union_of_disjoint h2, Finset.card_erase_of_mem hxS, hYc] at h3
      have h4 := Finset.card_lt_card hZA
      have h5 := hm A hA
      omega
    · obtain ⟨P, hP, Q, hQ, h1, h2, h3, h4, -, -⟩ := pair_of_subset hF hp hx hS' hcl hrS hB
        (fun z hz => hZB ((hZmem z).2 hz))
      exact ⟨P, hP, Q, hQ, h1, h2, h3, h4⟩
  · exfalso
    push Not at hY
    set 𝒜x := (famA F).filter fun A => Clean (famA F) l r x A ∧ x ∉ A with h𝒜x
    have hcover := card_cover U (m - S.card + 1) (𝒜x.image (· \ S)) ?_ ?_
    · -- representatives of level at most that of `x`
      set R := Finset.univ.filter fun a => Cov (famA F) a ∧ r a = a ∧ l a ≤ l x with hR
      set N := Finset.univ.filter fun a => Cov (famA F) a ∧ r a ≠ a ∧ l a < l x with hN
      obtain ⟨T, hTA, hTc, hT⟩ := hp.card_reps R fun a ha => by
        have := (Finset.mem_filter.1 ha).2
        exact ⟨this.1, this.2.1⟩
      have hdisj : Disjoint T 𝒜x := by
        rw [Finset.disjoint_left]
        intro X hXT hX
        obtain ⟨a, ha, -, haX⟩ := hT X hXT
        obtain ⟨-, hac, haa, hal⟩ := Finset.mem_filter.1 ha
        obtain ⟨hXA, hXcl, hxX⟩ := Finset.mem_filter.1 hX
        rcases hal.lt_or_eq with h | h
        · exact hp.notMem hXA hXcl hac h haX
        · refine hxX ((hp.mem_iff x hx X hXA hXcl).2 ?_)
          rw [← hp.rep x a hx hac h, haa]
          exact haX
      have h1 : T.card + 𝒜x.card ≤ (famA F).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hTA (Finset.filter_subset _ _))
      have h2 : N.card ≤ (famG F).card := (card_nonreps (𝒜 := famA F) (l := l) (r := r) N
        (fun y hy => by
          have := (Finset.mem_filter.1 hy).2
          exact ⟨this.1, this.2.1⟩)
        (fun y hy => by
          have := (Finset.mem_filter.1 hy).2
          exact ih (l y) (hxk ▸ this.2.2) y rfl this.1 this.2.1)).1
      have h3 : D.card + 1 ≤ R.card + N.card := by
        have hrD : r x ∉ D := fun h => by
          have := (mem_low.1 h).2
          rw [hp.lev x hx] at this
          exact lt_irrefl _ this
        rw [← Finset.card_insert_of_notMem hrD]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le R N)
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.cov x hx,
            hp.rr hx, (hp.lev x hx).le⟩)
        · obtain ⟨hz1, hz2⟩ := mem_low.1 hz
          by_cases hrz : r z = z
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz1, hrz,
              hz2.le⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz1, hrz,
              hz2⟩)
      have h4 : n ≤ U.card + (S.card + D.card) := by
        have := Finset.le_card_sdiff (S ∪ D) (Finset.univ : Finset (Fin n))
        have h := Finset.card_union_le S D
        rw [Finset.card_univ, Fintype.card_fin, ← hU] at this
        omega
      have h5 : (𝒜x.image (· \ S)).card ≤ 𝒜x.card := Finset.card_image_le
      omega
    · intro K hK
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨hA, -, hxA⟩ := Finset.mem_filter.1 hA
      rw [Finset.sdiff_nonempty]
      intro hAS
      exact hxA (hS'.2 A (mem_famA.1 hA).1 hAS ▸ hxS)
    · intro Y hYU hYc
      obtain ⟨A, hA, hAZ⟩ := hY Y hYU hYc
      obtain ⟨h1, h2, -, h4⟩ := clean_of_subset hp hx hS' hcl hrS (fun y hy => (hUmem y (hYU hy)).1)
        (fun y hy => (hUmem y (hYU hy)).2) hA hAZ
      refine ⟨A \ S, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_famA.2 hA, h1, h2⟩), ?_⟩
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
      exact (h4 z hz1).resolve_left hz2

/-- Counting: representatives give members of `𝒜`, the other covered points members of `𝒢`. -/
theorem count_all {𝒜 𝒢 : Finset (Finset (Fin n))} (hp : Peel 𝒜 l r) (W : Finset (Fin n))
    (hW : ∀ x, x ∉ W → Cov 𝒜 x) (h : ∀ x, Cov 𝒜 x → r x ≠ x → HasPair 𝒜 𝒢 l r x)
    (hne : 𝒢.Nonempty) : n + 1 ≤ 𝒜.card + 𝒢.card + W.card := by
  classical
  set R := Finset.univ.filter fun a => Cov 𝒜 a ∧ r a = a with hR
  set N := Finset.univ.filter fun a => Cov 𝒜 a ∧ r a ≠ a with hN
  obtain ⟨T, hTA, hTc, -⟩ := hp.card_reps R fun a ha => (Finset.mem_filter.1 ha).2
  have h1 := Finset.card_le_card hTA
  have h2 := card_nonreps (𝒜 := 𝒜) (𝒢 := 𝒢) (l := l) (r := r) N
    (fun y hy => (Finset.mem_filter.1 hy).2)
    fun y hy => h y (Finset.mem_filter.1 hy).2.1 (Finset.mem_filter.1 hy).2.2
  have h3 : n ≤ R.card + N.card + W.card := by
    have : (Finset.univ : Finset (Fin n)) ⊆ (R ∪ N) ∪ W := by
      intro z _
      by_cases hz : z ∈ W
      · exact Finset.mem_union_right _ hz
      · refine Finset.mem_union_left _ ?_
        have hz' := hW z hz
        by_cases hrz : r z = z
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz', hrz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz', hrz⟩)
    have h4 := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at h4
    have h5 := Finset.card_union_le (R ∪ N) W
    have h6 := Finset.card_union_le R N
    omega
  rcases N.eq_empty_or_nonempty with hN0 | hN0
  · have := Finset.card_pos.2 hne
    rw [hN0, Finset.card_empty] at h3
    omega
  · have := h2.2 hN0
    omega

/-- First corollary: every point is covered by `𝒜`. -/
theorem corollary_covered (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (hcov : ∀ x, Cov (famA F) x) {A₀ : Finset (Fin n)} (hA₀ : InA F A₀)
    (hmax : ∀ A, InA F A → A.card ≤ A₀.card) :
    n + 1 ≤ (famA F).card + (famG F).card + A₀.card := by
  classical
  by_contra hlt
  have hpos : 0 < A₀.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h =>
    h0 (h ▸ hA₀.1))
  obtain ⟨l, r, hp⟩ := exists_peel (famA F)
  have key := hasPair_of_small hF hp hmax (by omega)
  by_cases hne : (famG F).Nonempty
  · have := count_all hp ∅ (fun x _ => hcov x) (fun x hx hrx => key _ x rfl hx hrx) hne
    rw [Finset.card_empty] at this
    omega
  · -- then there are no non-representatives, so `|𝒜| ≥ n`
    have hall : ∀ x, r x = x := by
      intro x
      by_contra hrx
      obtain ⟨P, hP, -⟩ := key _ x rfl (hcov x) hrx
      exact hne ⟨P, hP⟩
    obtain ⟨T, hTA, hTc, -⟩ := hp.card_reps Finset.univ fun a _ => ⟨hcov a, hall a⟩
    have := Finset.card_le_card hTA
    rw [Finset.card_univ, Fintype.card_fin] at hTc
    omega

/-- Second corollary: some points are not covered by `𝒜`. -/
theorem corollary_uncovered (hF : DiamondSaturated F) (h0 : ∅ ∉ F) {W : Finset (Fin n)}
    (hW : ∀ x, x ∈ W ↔ ¬ Cov (famA F) x) (hWne : W.Nonempty) :
    n + 1 ≤ (famA F).card + ((famG F).filter (W ⊆ ·)).card + W.card := by
  classical
  obtain ⟨l, r, hp⟩ := exists_peel (famA F)
  obtain ⟨w, hw⟩ := hWne
  refine count_all hp W (fun x hx => not_not.1 fun h => hx ((hW x).2 h)) ?_ ?_
  · intro x hx hrx
    obtain ⟨S, hS, hcl, hrS⟩ := hp.exists_mem x hx
    have hS' := mem_famA.1 hS
    let Z := Finset.univ.filter (zset (famA F) l r x S W)
    have hZmem : ∀ z, z ∈ Z ↔ zset (famA F) l r x S W z := fun z => by simp [Z]
    rcases trichotomy hF Z with ⟨A, hA, hAZ⟩ | ⟨A, hA, hZA⟩ | ⟨B, hB, hZB⟩
    · obtain ⟨-, -, h3, h4⟩ := clean_of_subset hp hx hS' hcl hrS
        (fun y hy hyS => (hW y).1 hy ⟨S, hS, hyS⟩) (fun y hy h => absurd h ((hW y).1 hy)) hA
        (fun z hz => (hZmem z).1 (hAZ hz))
      exact absurd (fun z hz => (h4 z hz).resolve_right fun hzW =>
        (hW z).1 hzW ⟨A, mem_famA.2 hA, hz⟩) h3
    · exact absurd ⟨A, mem_famA.2 hA, hZA.subset ((hZmem w).2 (Or.inr (Or.inr hw)))⟩
        ((hW w).1 hw)
    · obtain ⟨P, hP, Q, hQ, h1, h2, h3, h4, h5, h6⟩ := pair_of_subset hF hp hx hS' hcl hrS hB
        (fun z hz => hZB ((hZmem z).2 hz))
      exact ⟨P, Finset.mem_filter.2 ⟨hP, h5⟩, Q, Finset.mem_filter.2 ⟨hQ, h6⟩, h1, h2, h3, h4⟩
  · rcases trichotomy hF W with ⟨A, hA, hAW⟩ | ⟨A, hA, hWA⟩ | ⟨B, hB, hWB⟩
    · exfalso
      refine h0 ?_
      have : A = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
        (hW z).1 (hAW hz) ⟨A, mem_famA.2 hA, hz⟩
      exact this ▸ hA.1
    · exact absurd ⟨A, mem_famA.2 hA, hWA.subset hw⟩ ((hW w).1 hw)
    · obtain ⟨P, Q, hP, -, -, hBP, -⟩ := hB.exists_pair
      exact ⟨P, Finset.mem_filter.2 ⟨mem_famG.2 hP, hWB.trans hBP⟩⟩

/-- Contracting directions of the cube: if `V` has an edge in every direction of `W`, then
`|V| ≥ |W| + ` (the number of traces of `V` outside `W`). -/
theorem cube_trace (W : Finset (Fin n)) : ∀ V : Finset (Finset (Fin n)),
    (∀ i ∈ W, ∃ S ∈ V, i ∉ S ∧ insert i S ∈ V) →
    W.card + (V.image (· \ W)).card ≤ V.card := by
  classical
  induction W using Finset.induction_on with
  | empty => intro V _; simp
  | insert i W hi ih =>
    intro V hV
    have key := ih (V.image (·.erase i)) ?_
    · have h1 : (V.image (·.erase i)).image (· \ W) = V.image (· \ insert i W) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun Z _ => ?_
        simp only [Function.comp, Finset.sdiff_insert, Finset.erase_sdiff_comm]
      have h2 : (V.image (·.erase i)).card < V.card := by
        refine lt_of_le_of_ne Finset.card_image_le fun e => ?_
        obtain ⟨S, hS, hiS, hS'⟩ := hV i (Finset.mem_insert_self _ _)
        have := Finset.card_image_iff.1 e hS hS'
          (by simp [Finset.erase_eq_of_notMem hiS, Finset.erase_insert hiS])
        exact hiS (this ▸ Finset.mem_insert_self _ _)
      rw [h1] at key
      rw [Finset.card_insert_of_notMem hi]
      omega
    · intro j hj
      obtain ⟨S, hS, hjS, hS'⟩ := hV j (Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      refine ⟨S.erase i, Finset.mem_image_of_mem _ hS, fun h => hjS (Finset.mem_erase.1 h).2, ?_⟩
      rw [← Finset.erase_insert_of_ne hji]
      exact Finset.mem_image_of_mem _ hS'

/-- The family of complements. -/
def dual (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := F.image (·ᶜ)

theorem mem_dual {X : Finset (Fin n)} : X ∈ dual F ↔ Xᶜ ∈ F := by
  simp only [dual, Finset.mem_image]
  exact ⟨fun ⟨Y, hY, h⟩ => by rw [← h, compl_compl]; exact hY, fun h => ⟨Xᶜ, h, compl_compl X⟩⟩

theorem compl_mem_dual {X : Finset (Fin n)} : Xᶜ ∈ dual F ↔ X ∈ F := by
  rw [mem_dual, compl_compl]

theorem card_dual (F : Finset (Finset (Fin n))) : (dual F).card = F.card :=
  Finset.card_image_of_injective _ compl_injective

theorem dual_dual (F : Finset (Finset (Fin n))) : dual (dual F) = F := by
  ext X
  rw [mem_dual, compl_mem_dual]

theorem IsDiamond.compl {a b c d : Finset (Fin n)} (h : IsDiamond a b c d) :
    IsDiamond dᶜ bᶜ cᶜ aᶜ :=
  ⟨compl_lt_compl_iff_lt.2 h.2.2.1, compl_lt_compl_iff_lt.2 h.2.2.2.1,
    compl_lt_compl_iff_lt.2 h.1, compl_lt_compl_iff_lt.2 h.2.1,
    fun e => h.2.2.2.2.2 (compl_le_compl_iff_le.1 e),
    fun e => h.2.2.2.2.1 (compl_le_compl_iff_le.1 e)⟩

theorem HasDiamond.dual (h : HasDiamond F) : HasDiamond (dual F) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := h
  exact ⟨dᶜ, compl_mem_dual.2 hd, bᶜ, compl_mem_dual.2 hb, cᶜ, compl_mem_dual.2 hc, aᶜ,
    compl_mem_dual.2 ha, h.compl⟩

theorem DiamondSaturated.dual (hF : DiamondSaturated F) :
    DiamondSaturated (DiamondSaturation.dual F) := by
  refine ⟨fun h => hF.1 (dual_dual F ▸ h.dual), fun S hS => ?_⟩
  have h := (hF.2 Sᶜ fun h => hS (mem_dual.2 h)).dual
  have e : DiamondSaturation.dual (insert Sᶜ F) = insert S (DiamondSaturation.dual F) := by
    ext X
    rw [mem_dual, Finset.mem_insert, Finset.mem_insert, mem_dual, compl_inj_iff]
  rwa [e] at h

theorem card_filter_dual (p : ℕ → Prop) [DecidablePred p] :
    ((dual F).filter fun X => p X.card).card = (F.filter fun X => p (n - X.card)).card := by
  rw [dual, Finset.filter_image, Finset.card_image_of_injective _ compl_injective]
  simp only [Finset.card_compl, Fintype.card_fin]

/-- For a member `A` that is both minimal and maximal, and `x ∈ A`: two nested members above
`A \ {x}`, both without `x`. -/
theorem exists_nested_missing (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A)
    (hA' : InA (dual F) Aᶜ) {x : Fin n} (hx : x ∈ A) :
    ∃ P ∈ F, ∃ R ∈ F, P ⊂ R ∧ x ∉ R ∧ A.erase x ⊂ P := by
  obtain ⟨p, hp, q, hq, R, hR, h⟩ := isBot_erase hF hA hx
  have h1 := Finset.card_lt_card h.1
  have h2 := Finset.card_lt_card h.2.2.1
  rw [Finset.card_erase_of_mem hx] at h1
  refine ⟨p, hp, R, hR, h.2.2.1, fun hxR => ?_, h.1⟩
  have hAR : A ⊆ R := by
    rw [← Finset.insert_erase hx]
    exact Finset.insert_subset hxR (h.1.trans h.2.2.1).subset
  have : R = A := compl_inj_iff.1 (hA'.2 Rᶜ (compl_mem_dual.2 hR) (compl_le_compl_iff_le.2 hAR))
  subst this
  omega

theorem card_gt_of_isolated (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A)
    (hA' : InA (dual F) Aᶜ) :
    A.card ≤ (F.filter fun X => A.card < X.card).card ∧
      (A.Nonempty → A.card + 2 ≤ (F.filter fun X => A.card ≤ X.card).card) := by
  classical
  have h : ∀ x ∈ A, ∃ P ∈ F, ∃ R ∈ F, P ⊂ R ∧ x ∉ R ∧ A.erase x ⊂ P := fun x hx =>
    exists_nested_missing hF hA hA' hx
  choose! P hP R hR hPR hxR hAP using h
  have hPc : ∀ x ∈ A, A.card ≤ (P x).card := fun x hx => by
    have := Finset.card_lt_card (hAP x hx)
    rw [Finset.card_erase_of_mem hx] at this
    omega
  have hRc : ∀ x ∈ A, A.card < (R x).card := fun x hx =>
    lt_of_le_of_lt (hPc x hx) (Finset.card_lt_card (hPR x hx))
  have hmem : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ∈ R y := fun x hx y hy hxy =>
    ((hAP y hy).trans (hPR y hy)).subset (Finset.mem_erase.2 ⟨hxy, hx⟩)
  have hinj : Set.InjOn R A := by
    intro x hx y hy e
    by_contra hxy
    exact hxR x hx (e ▸ hmem x hx y hy hxy)
  refine ⟨Finset.card_le_card_of_injOn R
    (fun x hx => Finset.mem_filter.2 ⟨hR x hx, hRc x hx⟩) hinj, fun ⟨x, hx⟩ => ?_⟩
  have h1 : P x ∉ A.image R := by
    intro h
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
    by_cases hyx : y = x
    · subst hyx
      exact (hPR y hy).ne e.symm
    · exact hxR x hx ((hPR x hx).subset (e ▸ hmem x hx y hy (Ne.symm hyx)))
  have h2 : A ∉ insert (P x) (A.image R) := by
    intro h
    rcases Finset.mem_insert.1 h with e | h
    · exact hxR x hx ((hPR x hx).subset (e ▸ hx))
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      exact hxR y hy (e.symm ▸ hy)
  have h3 : insert A (insert (P x) (A.image R)) ⊆ F.filter fun X => A.card ≤ X.card := by
    refine Finset.insert_subset (Finset.mem_filter.2 ⟨hA.1, le_rfl⟩) (Finset.insert_subset
      (Finset.mem_filter.2 ⟨hP x hx, hPc x hx⟩) (Finset.image_subset_iff.2 fun y hy =>
      Finset.mem_filter.2 ⟨hR y hy, (hRc y hy).le⟩))
  have h4 := Finset.card_le_card h3
  rwa [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
    Finset.card_image_of_injOn hinj] at h4

/-- A member of `F` which is both minimal and maximal forces `n + 2` members. -/
theorem card_of_isolated (hF : DiamondSaturated F) (h0 : ∅ ∉ F) {A : Finset (Fin n)}
    (hA : InA F A) (hA' : InA (dual F) Aᶜ) : n + 2 ≤ F.card := by
  have h1 := (card_gt_of_isolated hF hA hA').2 (Finset.nonempty_iff_ne_empty.2 fun h =>
    h0 (h ▸ hA.1))
  have h2 := (card_gt_of_isolated hF.dual hA' (by rw [dual_dual, compl_compl]; exact hA)).1
  rw [Finset.card_compl, Fintype.card_fin, card_filter_dual fun k => n - A.card < k] at h2
  have h3 := A.card_le_univ
  rw [Fintype.card_fin] at h3
  have hd1 : Disjoint (F.filter fun X => A.card ≤ X.card)
      (F.filter fun X => n - A.card < n - X.card) := by
    rw [Finset.disjoint_left]
    intro X h h'
    have := (Finset.mem_filter.1 h).2
    have := (Finset.mem_filter.1 h').2
    omega
  have h4 := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun X => A.card ≤ X.card) F)
    (Finset.filter_subset (fun X => n - A.card < n - X.card) F))
  rw [Finset.card_union_of_disjoint hd1] at h4
  omega

theorem card_of_size_lt (hF : DiamondSaturated F) {A Y : Finset (Fin n)} (hA : InA F A)
    (hY : InA (dual F) Y) (h : n < A.card + Y.card) : n + 2 ≤ F.card := by
  have h1 := card_large hF hA
  have h2 := card_large hF.dual hY
  rw [card_filter_dual fun k => Y.card ≤ k] at h2
  have hd1 : Disjoint (F.filter fun X => A.card ≤ X.card)
      (F.filter fun X => Y.card ≤ n - X.card) := by
    rw [Finset.disjoint_left]
    intro X h h'
    have := (Finset.mem_filter.1 h).2
    have := (Finset.mem_filter.1 h').2
    have h3 := X.card_le_univ
    rw [Fintype.card_fin] at h3
    omega
  have h4 := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun X => A.card ≤ X.card) F)
    (Finset.filter_subset (fun X => Y.card ≤ n - X.card) F))
  rw [Finset.card_union_of_disjoint hd1] at h4
  omega

/-- Some minimal member is not inside some maximal member. -/
theorem exists_incomparable (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    ∃ A X, InA F A ∧ InA (dual F) Xᶜ ∧ ¬ A ⊆ X := by
  classical
  by_contra hcon
  push Not at hcon
  let U := Finset.univ.filter (Cov (famA F))
  have hAU : ∀ A, InA F A → A ⊆ U := fun A hA z hz =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, A, mem_famA.2 hA, hz⟩
  have hUX : ∀ X, InA (dual F) Xᶜ → U ⊆ X := by
    intro X hX z hz
    obtain ⟨A, hA, hzA⟩ := (Finset.mem_filter.1 hz).2
    exact hcon A X (mem_famA.1 hA) hX hzA
  have hno1 : ∀ Z ∈ F, ¬ Z ⊆ Uᶜ := by
    intro Z hZ hZU
    obtain ⟨A, hA, hAZ⟩ := exists_inA hZ
    refine h0 ?_
    have : A = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      Finset.mem_compl.1 (hZU (hAZ hz)) (hAU A hA hz)
    exact this ▸ hA.1
  have hno2 : ∀ Z ∈ F, ¬ Uᶜ ⊆ Z := by
    intro Z hZ hUZ
    obtain ⟨Y, hY, hYZ⟩ := exists_inA (compl_mem_dual.2 hZ)
    have hYF := mem_dual.1 hY.1
    have hUY : U ⊆ Yᶜ := hUX Yᶜ (by rwa [compl_compl])
    refine h1 ?_
    have : Yᶜ = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro z
      by_cases hz : z ∈ U
      · exact hUY hz
      · exact Finset.mem_compl.2 fun hzY =>
          Finset.mem_compl.1 (hYZ hzY) (hUZ (Finset.mem_compl.2 hz))
    exact this ▸ hYF
  by_cases hU : Uᶜ ∈ F
  · exact hno1 _ hU subset_rfl
  rcases hF.cases hU with ⟨p, hp, q, -, r, -, h⟩ | ⟨a, ha, c, -, d, -, h⟩ | ⟨a, ha, p, -, q, -, h⟩
  · exact hno2 p hp h.1.subset
  · exact hno1 a ha h.1.subset
  · exact hno1 a ha (h.1.trans h.2.2.1).subset

theorem not_inG_of_max {X : Finset (Fin n)} (hX : InA (dual F) Xᶜ) : ¬ InG F X := by
  rintro ⟨-, B, -, q, -, r, hr, h⟩
  have := hX.2 rᶜ (compl_mem_dual.2 hr) (compl_le_compl_iff_le.2 h.2.2.1.subset)
  exact h.2.2.1.ne (compl_inj_iff.1 this).symm

/-- `G(ℬ)` and `H(𝒴)` are disjoint unless `F` has `n + 2` members: an injection `φ` of `[n]` into
`F \ {X}` misses `P` or the bottom `Q` of the second diamond. -/
theorem card_of_inG_inG (hF : DiamondSaturated F) {P : Finset (Fin n)} (hP : InG F P)
    (hP' : InG (dual F) Pᶜ) : n + 2 ≤ F.card := by
  classical
  obtain ⟨hPF, B, hB, _, -, X, hX, h⟩ := hP
  obtain ⟨-, B', hB', _, -, Q', hQ', h'⟩ := hP'
  have hQF : Q'ᶜ ∈ F := mem_dual.1 hQ'
  have hQP : Q'ᶜ ⊂ P := by
    have := compl_lt_compl_iff_lt.2 h'.2.2.1
    rwa [compl_compl] at this
  have hBP := h.1
  have hPX := h.2.2.1
  have hPB' : P ⊂ B'ᶜ := by
    have := compl_lt_compl_iff_lt.2 h'.1
    rwa [compl_compl] at this
  have c1 := Finset.card_lt_card hBP
  have c2 := Finset.card_lt_card hPX
  have c3 := Finset.card_lt_card hPB'
  have key : ∀ i : Fin n, ∃ Z ∈ F, (i ∈ B → i ∉ Z ∧ ∀ t ∈ B'ᶜ, t ≠ i → t ∈ Z) ∧
      (i ∉ B → i ∈ Z ∧ Z ⊆ insert i B) := by
    intro i
    by_cases hi : i ∈ B
    · have hiB' : i ∉ B' := Finset.mem_compl.1 (hPB'.subset (hBP.subset hi))
      obtain ⟨Y, hY, hYB, hiY⟩ := exists_inside_insert hF.dual hB' hiB'
      refine ⟨Yᶜ, mem_dual.1 hY, fun _ => ⟨fun h => Finset.mem_compl.1 h hiY, ?_⟩,
        fun h => absurd hi h⟩
      intro t ht hti
      refine Finset.mem_compl.2 fun htY => ?_
      exact (Finset.mem_insert.1 (hYB htY)).elim hti (Finset.mem_compl.1 ht)
    · obtain ⟨Z, hZ, hZB, hiZ⟩ := exists_inside_insert hF hB hi
      exact ⟨Z, hZ, fun h => absurd h hi, fun _ => ⟨hiZ, hZB⟩⟩
  choose φ hφF hφ1 hφ2 using key
  have hmix : ∀ i ∈ B, ∀ j, j ∉ B → φ i ≠ φ j := by
    intro i hi j hj e
    have hsub : B'ᶜ ⊆ insert j B := by
      intro t ht
      by_cases hti : t = i
      · exact Finset.mem_insert_of_mem (hti ▸ hi)
      · exact (hφ2 j hj).2 (e ▸ (hφ1 i hi).2 t ht hti)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  have hinj : Function.Injective φ := by
    intro i j e
    by_contra hij
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
    · exact (hφ1 i hi).1 (e ▸ (hφ1 j hj).2 i (hPB'.subset (hBP.subset hi)) hij)
    · exact hmix i hi j hj e
    · exact hmix j hj i hi e.symm
    · have := (hφ2 j hj).2 (e ▸ (hφ2 i hi).1)
      exact (Finset.mem_insert.1 this).elim hij hi
  have hXφ : X ∉ Finset.univ.image φ := by
    intro hXφ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hXφ
    by_cases hi : i ∈ B
    · exact (hφ1 i hi).1 (hPX.subset (hBP.subset hi))
    · have := Finset.card_le_card (hφ2 i hi).2
      rw [Finset.card_insert_of_notMem hi] at this
      omega
  have hE : ∃ E ∈ F, E ≠ X ∧ E ∉ Finset.univ.image φ := by
    by_cases hPφ : P ∈ Finset.univ.image φ
    swap
    · exact ⟨P, hPF, hPX.ne, hPφ⟩
    refine ⟨Q'ᶜ, hQF, (hQP.trans hPX).ne, fun hQφ => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hPφ
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hQφ
    have hjB : j ∉ B := fun h => (hφ1 j h).1 (hj ▸ hBP.subset h)
    by_cases hkB : k ∈ B
    · have hsub : B'ᶜ ⊆ insert k (φ k) := by
        intro t ht
        by_cases htk : t = k
        · exact htk ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((hφ1 k hkB).2 t ht htk)
      have c4 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (hφ1 k hkB).1, hk] at c4
      have c5 := Finset.card_lt_card hQP
      omega
    · have hkP : k ∈ P := hQP.subset (hk ▸ (hφ2 k hkB).1)
      have hkj : k = j := (Finset.mem_insert.1 ((hφ2 j hjB).2 (hj ▸ hkP))).resolve_right hkB
      exact hQP.ne (by rw [← hk, ← hj, hkj])
  obtain ⟨E, hEF, hEX, hEφ⟩ := hE
  have hEi : E ∉ insert X (Finset.univ.image φ) := fun h =>
    (Finset.mem_insert.1 h).elim hEX hEφ
  have := Finset.card_le_card (Finset.insert_subset hEF (Finset.insert_subset hX
    (Finset.image_subset_iff.2 fun i (_ : i ∈ Finset.univ) => hφF i)))
  rwa [Finset.card_insert_of_notMem hEi, Finset.card_insert_of_notMem hXφ,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this

/-- The case in which some point lies in no minimal member. -/
theorem card_of_uncovered (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hun : ∃ x, ¬ Cov (famA F) x) : n + 2 ≤ F.card := by
  classical
  by_contra hlt
  obtain ⟨w, hw⟩ := hun
  let W := Finset.univ.filter fun x => ¬ Cov (famA F) x
  have hW : ∀ x, x ∈ W ↔ ¬ Cov (famA F) x := fun x => by simp [W]
  have hc := corollary_uncovered hF h0 hW ⟨w, (hW w).2 hw⟩
  obtain ⟨A, X, hA, hX, hAX⟩ := exists_incomparable hF h0 h1
  set F₁ := (famG F).filter (W ⊆ ·) with hF₁
  set V := F.filter (A ⊆ ·) ∪ F₁ with hV
  have hF₁G : ∀ Z ∈ F₁, InG F Z := fun Z hZ => mem_famG.1 (Finset.mem_filter.1 hZ).1
  have hF₁W : ∀ Z ∈ F₁, W ⊆ Z := fun Z hZ => (Finset.mem_filter.1 hZ).2
  have hAW : Disjoint A W := Finset.disjoint_left.2 fun z hz hzW =>
    (hW z).1 hzW ⟨A, mem_famA.2 hA, hz⟩
  have hcube := cube_trace W V (by
      intro i hi
      obtain ⟨S, hS, hAS, hiS, hS'⟩ := exists_edge hF
        (fun A hA hiA => (hW i).1 hi ⟨A, mem_famA.2 hA, hiA⟩) hA
      exact ⟨S, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS, hAS⟩), hiS,
        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS', hAS.trans (Finset.subset_insert _ _)⟩)⟩)
  -- a member of `V` whose trace outside `W` is not that of a member of `F₁`
  have hnew : ∃ Z ∈ V, ∀ Y ∈ F₁, Y \ W ≠ Z \ W := by
    by_cases hAWF : A ∪ W ∈ F₁
    · obtain ⟨-, B, -, q, -, R, hR, h⟩ := hF₁G _ hAWF
      obtain ⟨Y, hY, hYR⟩ := exists_inA (compl_mem_dual.2 hR)
      have hRY : R ⊆ Yᶜ := by
        have := compl_le_compl_iff_le.2 hYR
        rwa [compl_compl] at this
      have hsub : A ∪ W ⊆ Yᶜ := h.2.2.1.subset.trans hRY
      refine ⟨Yᶜ, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_dual.1 hY.1,
        Finset.union_subset_left hsub⟩), fun Z hZ e => ?_⟩
      have hZY : Z = Yᶜ := by
        rw [← Finset.sdiff_union_of_subset (hF₁W Z hZ), e,
          Finset.sdiff_union_of_subset (Finset.union_subset_right hsub)]
      exact not_inG_of_max (F := F) (X := Yᶜ) (by rwa [compl_compl]) (hZY ▸ hF₁G Z hZ)
    · refine ⟨A, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA.1, subset_rfl⟩), fun Z hZ e => ?_⟩
      apply hAWF
      rw [← Finset.sdiff_eq_self_of_disjoint hAW, ← e, Finset.sdiff_union_of_subset (hF₁W Z hZ)]
      exact hZ
  have htr : F₁.card + 1 ≤ (V.image (· \ W)).card := by
    obtain ⟨Z, hZ, hZ'⟩ := hnew
    have e1 : (F₁.image (· \ W)).card = F₁.card := by
      refine Finset.card_image_of_injOn fun Y hY Y' hY' e => ?_
      rw [← Finset.sdiff_union_of_subset (hF₁W Y hY),
        ← Finset.sdiff_union_of_subset (hF₁W Y' hY')]
      exact congrArg (· ∪ W) e
    have e2 : Z \ W ∉ F₁.image (· \ W) := fun h => by
      obtain ⟨Y, hY, e⟩ := Finset.mem_image.1 h
      exact hZ' Y hY e
    have := Finset.card_le_card (Finset.insert_subset (Finset.mem_image_of_mem (· \ W) hZ)
      (Finset.image_subset_image (f := (· \ W)) (Finset.subset_union_right : F₁ ⊆ V)))
    rwa [Finset.card_insert_of_notMem e2, e1] at this
  have hint : V ∩ famA F ⊆ {A} := by
    intro Z hZ
    obtain ⟨hZV, hZA⟩ := Finset.mem_inter.1 hZ
    have hZA' := mem_famA.1 hZA
    rcases Finset.mem_union.1 hZV with h | h
    · exact Finset.mem_singleton.2 (hZA'.2 A hA.1 (Finset.mem_filter.1 h).2).symm
    · exact absurd hZA' (not_inA_of_inG (hF₁G Z h))
  have h2 := Finset.card_le_card hint
  rw [Finset.card_singleton] at h2
  have h3 := Finset.card_union_add_card_inter V (famA F)
  have hXn : X ∉ V ∪ famA F := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hAX (Finset.mem_filter.1 h).2
      · exact not_inG_of_max hX (hF₁G X h)
    · exact hlt (card_of_isolated hF h0 (mem_famA.1 h) hX)
  have hsub : insert X (V ∪ famA F) ⊆ F := by
    refine Finset.insert_subset (compl_mem_dual.1 hX.1) (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) fun Z hZ => (hF₁G Z hZ).1)
      fun Z hZ => (mem_famA.1 hZ).1)
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hXn] at h4
  omega

theorem exists_max_inA (hF : F.Nonempty) :
    ∃ A, InA F A ∧ ∀ A', InA F A' → A'.card ≤ A.card := by
  obtain ⟨X, hX⟩ := hF
  obtain ⟨A, hA, -⟩ := exists_inA hX
  obtain ⟨B, hB, hmax⟩ := (famA F).exists_max_image Finset.card ⟨A, mem_famA.2 hA⟩
  exact ⟨B, mem_famA.1 hB, fun A' hA' => hmax A' (mem_famA.2 hA')⟩

/-- A diamond-saturated family without `∅` and `[n]` has at least `n + 2` members. -/
theorem DiamondSaturated.card_ge_add_two (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (h1 : Finset.univ ∉ F) : n + 2 ≤ F.card := by
  classical
  have h0' : Finset.univ ∉ DiamondSaturation.dual F := fun h => h0 (by simpa [mem_dual] using h)
  have h1' : ∅ ∉ DiamondSaturation.dual F := fun h => h1 (by simpa [mem_dual] using h)
  by_cases hun : ∃ x, ¬ Cov (famA F) x
  · exact card_of_uncovered hF h0 h1 hun
  by_cases hun' : ∃ x, ¬ Cov (famA (DiamondSaturation.dual F)) x
  · have := card_of_uncovered hF.dual h1' h0' hun'
    rwa [card_dual] at this
  push Not at hun hun'
  by_contra hlt
  obtain ⟨A, X, hA, hX, -⟩ := exists_incomparable hF h0 h1
  obtain ⟨A₀, hA₀, hmax⟩ := exists_max_inA ⟨A, hA.1⟩
  obtain ⟨A₁, hA₁, hmax'⟩ := exists_max_inA ⟨Xᶜ, hX.1⟩
  have c1 := corollary_covered hF h0 hun hA₀ hmax
  have c2 := corollary_covered hF.dual h1' hun' hA₁ hmax'
  have c3 : A₀.card + A₁.card ≤ n := by
    by_contra h
    exact hlt (card_of_size_lt hF hA₀ hA₁ (by omega))
  have hdj : ∀ G : Finset (Finset (Fin n)), Disjoint (famA G) (famG G) := fun G =>
    Finset.disjoint_left.2 fun Z h h' => not_inA_of_inG (mem_famG.1 h') (mem_famA.1 h)
  have hsubF : ∀ G : Finset (Finset (Fin n)), famA G ∪ famG G ⊆ G := fun G =>
    Finset.union_subset (fun Z hZ => (mem_famA.1 hZ).1) fun Z hZ => (mem_famG.1 hZ).1
  set S₁ := famA F ∪ famG F with hS₁
  set S₂ := famA (DiamondSaturation.dual F) ∪ famG (DiamondSaturation.dual F) with hS₂
  have hd : Disjoint S₁ (DiamondSaturation.dual S₂) := by
    rw [Finset.disjoint_left]
    intro Z hZ hZ'
    rw [mem_dual] at hZ'
    rcases Finset.mem_union.1 hZ with h | h <;> rcases Finset.mem_union.1 hZ' with h' | h'
    · exact hlt (card_of_isolated hF h0 (mem_famA.1 h) (mem_famA.1 h'))
    · refine not_inG_of_max (F := DiamondSaturation.dual F) (X := Zᶜ) ?_ (mem_famG.1 h')
      rw [dual_dual, compl_compl]
      exact mem_famA.1 h
    · exact not_inG_of_max (mem_famA.1 h') (mem_famG.1 h)
    · exact hlt (card_of_inG_inG hF (mem_famG.1 h) (mem_famG.1 h'))
  have hsub : S₁ ∪ DiamondSaturation.dual S₂ ⊆ F := by
    refine Finset.union_subset (hsubF F) fun Z hZ => ?_
    exact compl_mem_dual.1 (hsubF _ (mem_dual.1 hZ))
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, card_dual, Finset.card_union_of_disjoint (hdj _),
    Finset.card_union_of_disjoint (hdj _)] at h4
  omega

/-- **Ivan–Jaffe**: a diamond-saturated family of subsets of `[n]` has at least `n + 1` members. -/
theorem DiamondSaturated.card_ge (hF : DiamondSaturated F) : n + 1 ≤ F.card := by
  by_cases h0 : ∅ ∈ F
  · exact card_of_empty_mem hF h0
  by_cases h1 : Finset.univ ∈ F
  · have := card_of_empty_mem hF.dual (by simpa [mem_dual] using h1)
    rwa [card_dual] at this
  · have := hF.card_ge_add_two h0 h1
    omega

/-- The initial segment `{0, …, k - 1}`. -/
def initSeg (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

theorem card_initSeg {k : ℕ} (hk : k ≤ n) : (initSeg n k).card = k := by
  rw [initSeg, Fin.card_filter_val_lt]
  omega

/-- The maximal chain of initial segments. -/
def chainFamily (n : ℕ) : Finset (Finset (Fin n)) := (Finset.range (n + 1)).image (initSeg n)

theorem card_chainFamily (n : ℕ) : (chainFamily n).card = n + 1 := by
  rw [chainFamily, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  have := congrArg Finset.card e
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  rwa [card_initSeg (by omega), card_initSeg (by omega)] at this

theorem initSeg_mono {a b : ℕ} (h : a ≤ b) : initSeg n a ⊆ initSeg n b := fun _ hi =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 hi).2 h⟩

theorem chainFamily_saturated (n : ℕ) : DiamondSaturated (chainFamily n) := by
  have hmem : ∀ k ≤ n, initSeg n k ∈ chainFamily n := fun k hk =>
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
  have he : initSeg n 0 = ∅ := Finset.card_eq_zero.1 (card_initSeg (Nat.zero_le n))
  have hu : initSeg n n = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 (by rw [card_initSeg le_rfl, Fintype.card_fin])
  constructor
  · rintro ⟨_, -, b, hb, c, hc, _, -, h⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    rcases le_total i j with hij | hij
    · exact h.2.2.2.2.1 (initSeg_mono hij)
    · exact h.2.2.2.2.2 (initSeg_mono hij)
  · intro S hS
    have hSn : S.card ≤ n := by simpa using S.card_le_univ
    have hC := hmem S.card hSn
    have hCc := card_initSeg hSn
    have hne : S ≠ initSeg n S.card := fun e => hS (e ▸ hC)
    have hS0 : S ≠ ∅ := fun e => hS (by rw [e, ← he]; exact hmem 0 (Nat.zero_le n))
    have hSu : S ≠ Finset.univ := fun e => hS (by rw [e, ← hu]; exact hmem n le_rfl)
    have hC0 : initSeg n S.card ≠ ∅ := fun e => by
      rw [e, Finset.card_empty] at hCc
      exact hS0 (Finset.card_eq_zero.1 hCc.symm)
    have hCu : initSeg n S.card ≠ Finset.univ := fun e => by
      rw [e] at hCc
      exact hSu ((Finset.card_eq_iff_eq_univ _).1 (by rw [← hCc, Finset.card_univ]))
    refine ⟨∅, Finset.mem_insert_of_mem (he ▸ hmem 0 (Nat.zero_le n)), S,
      Finset.mem_insert_self _ _, initSeg n S.card, Finset.mem_insert_of_mem hC, Finset.univ,
      Finset.mem_insert_of_mem (hu ▸ hmem n le_rfl),
      Finset.empty_ssubset.2 (Finset.nonempty_iff_ne_empty.2 hS0),
      Finset.empty_ssubset.2 (Finset.nonempty_iff_ne_empty.2 hC0),
      Finset.ssubset_univ_iff.2 hSu, Finset.ssubset_univ_iff.2 hCu, ?_, ?_⟩
    · exact fun h => hne (Finset.eq_of_subset_of_card_le h hCc.le)
    · exact fun h => hne (Finset.eq_of_subset_of_card_le h hCc.ge).symm

/-- The sizes of diamond-saturated families of subsets of `[n]`. -/
def saturatedSizes (n : ℕ) : Set ℕ :=
  {m | ∃ F : Finset (Finset (Fin n)), DiamondSaturated F ∧ F.card = m}

/-- The induced saturation number `sat*(n, D₂)`. -/
noncomputable def satDiam (n : ℕ) : ℕ :=
  sInf (saturatedSizes n)

/-- Ivan–Jaffe: `sat*(n, D₂) = n + 1` for every `n`. -/
theorem ivan_jaffe_diamond_saturation (n : ℕ) : satDiam n = n + 1 := by
  have hmem : n + 1 ∈ saturatedSizes n :=
    ⟨chainFamily n, chainFamily_saturated n, card_chainFamily n⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨F, hF, h⟩ := Nat.sInf_mem ⟨_, hmem⟩
  rw [satDiam, ← h]
  exact hF.card_ge

/-- `∅` and all singletons. -/
def star (n : ℕ) : Finset (Finset (Fin n)) := insert ∅ (Finset.univ.image fun i => {i})

theorem card_star (n : ℕ) : (star n).card = n + 1 := by
  rw [star, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]
  simp

/-- If no member contains both `i` and `j`, then `{i}` and `{j}` are members. -/
theorem singletons_mem (hF : DiamondSaturated F) {i j : Fin n} (hij : i ≠ j)
    (h : ∀ Z ∈ F, i ∈ Z → j ∉ Z) : {i} ∈ F ∧ {j} ∈ F := by
  have hi : i ∈ ({i, j} : Finset (Fin n)) := by simp
  have hj : j ∈ ({i, j} : Finset (Fin n)) := by simp
  have hS : ({i, j} : Finset (Fin n)) ∉ F := fun hS => h _ hS hi hj
  rcases hF.cases hS with ⟨p, hp, q, -, r, -, hd⟩ | ⟨a, -, c, -, d, hd', hd⟩ |
    ⟨a, -, p, hp, q, hq, hd⟩
  · exact absurd (hd.1.subset hj) (h p hp (hd.1.subset hi))
  · exact absurd (hd.2.2.1.subset hj) (h d hd' (hd.2.2.1.subset hi))
  · -- two incomparable members inside `{i, j}`
    have key : ∀ {x y : Fin n} {p : Finset (Fin n)}, p ⊆ {x, y} → x ∈ p → y ∉ p → p = {x} := by
      intro x y p hp hx hy
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 (hp hz) with e | e
      · exact e
      · exact absurd (Finset.mem_singleton.1 e ▸ hz) hy
    have hpS := hd.2.2.1.subset
    have hqS := hd.2.2.2.1.subset
    obtain ⟨x, hxp, hxq⟩ := Finset.not_subset.1 hd.2.2.2.2.1
    obtain ⟨y, hyq, hyp⟩ := Finset.not_subset.1 hd.2.2.2.2.2
    have hxy : x ≠ y := fun e => hxq (e ▸ hyq)
    have hx := hpS hxp
    have hy := hqS hyq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨key hpS hxp hyp ▸ hp, key (Finset.pair_comm x y ▸ hqS) hyq hxq ▸ hq⟩
    · exact ⟨key hqS hyq hxq ▸ hq, key (Finset.pair_comm y x ▸ hpS) hxp hyp ▸ hp⟩
    · exact absurd rfl hxy

/-- In a saturated family of size `n + 1` that contains `∅`, the trace on `U` has at most
`|U| + 1` members. -/
theorem card_trace_le (hF : DiamondSaturated F) (h0 : ∅ ∈ F) (hc : F.card = n + 1)
    (U : Finset (Fin n)) : (F.image (· ∩ U)).card ≤ U.card + 1 := by
  classical
  have hA : InA F ∅ := ⟨h0, fun X _ hX => Finset.subset_empty.1 hX⟩
  have h := cube_trace Uᶜ F fun i _ => by
    obtain ⟨S, hS, -, hiS, hS'⟩ := exists_edge hF (i := i) (fun A hA' => by
      rw [← hA'.2 ∅ h0 (Finset.empty_subset _)]
      exact Finset.notMem_empty i) hA
    exact ⟨S, hS, hiS, hS'⟩
  have e : F.image (· \ Uᶜ) = F.image (· ∩ U) :=
    Finset.image_congr fun Z _ => by ext x; simp
  rw [e, Finset.card_compl, Fintype.card_fin, hc] at h
  have := U.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- A saturated family of size `n + 1` that contains `∅` is a chain or the star. -/
theorem chain_or_star (hF : DiamondSaturated F) (h0 : ∅ ∈ F) (hc : F.card = n + 1) :
    (∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X) ∨ F = star n := by
  classical
  by_cases hch : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X
  · exact Or.inl hch
  right
  push Not at hch
  obtain ⟨P, hP, Q, hQ, hPQ, hQP⟩ := hch
  obtain ⟨p, hpP, hpQ⟩ := Finset.not_subset.1 hPQ
  obtain ⟨q, hqQ, hqP⟩ := Finset.not_subset.1 hQP
  have hpq : p ≠ q := fun e => hpQ (e ▸ hqQ)
  -- no member contains both `p` and `q`
  have h1 : ∀ Z ∈ F, p ∈ Z → q ∉ Z := by
    intro Z hZ hpZ hqZ
    have ht := card_trace_le hF h0 hc {p, q}
    have hsub : ({∅, {p}, {q}, {p, q}} : Finset (Finset (Fin n))) ⊆ F.image (· ∩ {p, q}) := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact Finset.mem_image.2 ⟨∅, h0, by simp⟩
      · refine Finset.mem_image.2 ⟨P, hP, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩
          · rfl
          · exact absurd h hqP
        · rintro rfl; exact ⟨hpP, Or.inl rfl⟩
      · refine Finset.mem_image.2 ⟨Q, hQ, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩
          · exact absurd h hpQ
          · rfl
        · rintro rfl; exact ⟨hqQ, Or.inr rfl⟩
      · refine Finset.mem_image.2 ⟨Z, hZ, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hpZ, Or.inl rfl⟩
          · exact ⟨hqZ, Or.inr rfl⟩
    have h4 : ({∅, {p}, {q}, {p, q}} : Finset (Finset (Fin n))).card = 4 := by
      have a1 : ({p} : Finset (Fin n)) ≠ {q} := fun e => hpq (Finset.singleton_injective e)
      have a2 : ({p} : Finset (Fin n)) ≠ {p, q} := fun e => by
        have : q ∈ ({p} : Finset (Fin n)) := e ▸ (by simp)
        exact hpq (Finset.mem_singleton.1 this).symm
      have a3 : ({q} : Finset (Fin n)) ≠ {p, q} := fun e => by
        have : p ∈ ({q} : Finset (Fin n)) := e ▸ (by simp)
        exact hpq (Finset.mem_singleton.1 this)
      have a4 : (∅ : Finset (Fin n)) ≠ {p, q} := fun e => by
        have : p ∈ (∅ : Finset (Fin n)) := e ▸ (by simp)
        exact Finset.notMem_empty p this
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using a3
      · simp [a1, a2]
      · simp [a4, (Finset.singleton_ne_empty p).symm, (Finset.singleton_ne_empty q).symm]
    have := Finset.card_le_card hsub
    rw [h4] at this
    rw [Finset.card_pair hpq] at ht
    omega
  obtain ⟨hp', hq'⟩ := singletons_mem hF hpq h1
  have hall : ∀ s : Fin n, {s} ∈ F := by
    intro s
    by_cases hsp : s = p
    · exact hsp ▸ hp'
    by_cases hsq : s = q
    · exact hsq ▸ hq'
    by_contra hs
    have e1 : ∃ Z ∈ F, s ∈ Z ∧ p ∈ Z := by
      by_contra hcon
      push Not at hcon
      exact hs (singletons_mem hF hsp fun Z hZ h => hcon Z hZ h).1
    have e2 : ∃ Z ∈ F, s ∈ Z ∧ q ∈ Z := by
      by_contra hcon
      push Not at hcon
      exact hs (singletons_mem hF hsq fun Z hZ h => hcon Z hZ h).1
    obtain ⟨Z₁, hZ₁, hs1, hp1⟩ := e1
    obtain ⟨Z₂, hZ₂, hs2, hq2⟩ := e2
    have hq1 : q ∉ Z₁ := h1 Z₁ hZ₁ hp1
    have hp2 : p ∉ Z₂ := fun h => h1 Z₂ hZ₂ h hq2
    have ht := card_trace_le hF h0 hc {p, q, s}
    have hU : ({p, q, s} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.2 ⟨p, q, s, hpq, Ne.symm hsp, Ne.symm hsq, rfl⟩
    have hsub : ({∅, {p}, {q}, {p, s}, {q, s}} : Finset (Finset (Fin n))) ⊆
        F.image (· ∩ {p, q, s}) := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.2 ⟨∅, h0, by simp⟩
      · exact Finset.mem_image.2 ⟨{p}, hp', Finset.inter_eq_left.2 (by simp)⟩
      · exact Finset.mem_image.2 ⟨{q}, hq', Finset.inter_eq_left.2 (by simp)⟩
      · refine Finset.mem_image.2 ⟨Z₁, hZ₁, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd h hq1
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hp1, Or.inl rfl⟩
          · exact ⟨hs1, Or.inr (Or.inr rfl)⟩
      · refine Finset.mem_image.2 ⟨Z₂, hZ₂, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl | rfl⟩
          · exact absurd h hp2
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hq2, Or.inr (Or.inl rfl)⟩
          · exact ⟨hs2, Or.inr (Or.inr rfl)⟩
    have h5 : ({∅, {p}, {q}, {p, s}, {q, s}} : Finset (Finset (Fin n))).card = 5 := by
      have hmem : ∀ {S T : Finset (Fin n)} (x : Fin n), x ∈ S → x ∉ T → S ≠ T :=
        fun x h h' e => h' (e ▸ h)
      have hqp := Ne.symm hpq
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rw [Finset.mem_singleton]
        exact hmem p (by simp) (by simp [hpq, Ne.symm hsp])
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hmem q (by simp) (by simp [hqp, Ne.symm hsq]),
          (hmem s (by simp) (by simp [hsq])).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hmem p (by simp) (by simp [hpq]), (hmem s (by simp) (by simp [hsp])).symm,
          hmem p (by simp) (by simp [hpq, Ne.symm hsp])⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hmem p (by simp) (by simp)).symm, (hmem q (by simp) (by simp)).symm,
          (hmem p (by simp) (by simp)).symm, (hmem q (by simp) (by simp)).symm⟩
    have := Finset.card_le_card hsub
    rw [h5] at this
    rw [hU] at ht
    omega
  refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset h0
    (Finset.image_subset_iff.2 fun i _ => hall i)) ?_).symm
  have := card_star n
  rw [star] at this
  rw [this, hc]

/-- **Extremal families** (the first part of the conjecture of Ivan and Jaffe): a diamond-saturated
family of size `n + 1` is a chain, or `∅` with all singletons, or `[n]` with all complements of
singletons. -/
theorem DiamondSaturated.extremal (hF : DiamondSaturated F) (hc : F.card = n + 1) :
    (∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X) ∨ F = star n ∨ F = DiamondSaturation.dual (star n) := by
  by_cases h0 : ∅ ∈ F
  · exact (chain_or_star hF h0 hc).imp id Or.inl
  by_cases h1 : Finset.univ ∈ F
  · rcases chain_or_star hF.dual (by simpa [mem_dual] using h1) (by rw [card_dual, hc]) with h | h
    · refine Or.inl fun X hX Y hY => ?_
      exact (h Yᶜ (compl_mem_dual.2 hY) Xᶜ (compl_mem_dual.2 hX)).imp
        compl_le_compl_iff_le.1 compl_le_compl_iff_le.1
    · exact Or.inr (Or.inr (by rw [← h, dual_dual]))
  · have := hF.card_ge_add_two h0 h1
    omega

/-- A chain with `n + 1` members is diamond-saturated. -/
theorem saturated_of_chain (hc : F.card = n + 1) (h : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X) :
    DiamondSaturated F := by
  -- the members have the sizes `0, …, n`, once each
  have hinj : Set.InjOn Finset.card (F : Set (Finset (Fin n))) := by
    intro X hX Y hY hXY
    rcases h X hX Y hY with h' | h'
    · exact Finset.eq_of_subset_of_card_le h' hXY.ge
    · exact (Finset.eq_of_subset_of_card_le h' hXY.le).symm
  have himg : F.image Finset.card = Finset.range (n + 1) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨X, -, rfl⟩ := Finset.mem_image.1 hk
      have := X.card_le_univ
      rw [Fintype.card_fin] at this
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.card_image_of_injOn hinj, hc, Finset.card_range]
  have hex : ∀ S : Finset (Fin n), ∃ X ∈ F, X.card = S.card := by
    intro S
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    exact Finset.mem_image.1 (himg ▸ Finset.mem_range.2 (by omega))
  obtain ⟨E, hE, hE0⟩ := hex ∅
  obtain ⟨U, hU, hU1⟩ := hex Finset.univ
  obtain rfl : E = ∅ := Finset.card_eq_zero.1 (by simpa using hE0)
  obtain rfl : U = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hU1)
  refine ⟨?_, fun S hS => ?_⟩
  · rintro ⟨a, -, b, hb, c, hc, d, -, hd⟩
    exact (h b hb c hc).elim hd.2.2.2.2.1 hd.2.2.2.2.2
  · obtain ⟨X, hX, hXS⟩ := hex S
    have hne : S ≠ X := fun e => hS (e ▸ hX)
    have h1 : ¬ S ⊆ X := fun e => hne (Finset.eq_of_subset_of_card_le e hXS.le)
    have h2 : ¬ X ⊆ S := fun e => hne (Finset.eq_of_subset_of_card_le e hXS.ge).symm
    refine ⟨∅, Finset.mem_insert_of_mem hE, S, Finset.mem_insert_self _ _, X,
      Finset.mem_insert_of_mem hX, Finset.univ, Finset.mem_insert_of_mem hU, ?_, ?_, ?_, ?_, h1, h2⟩
    · exact Finset.empty_ssubset.2 (Finset.nonempty_iff_ne_empty.2 fun e => hS (e ▸ hE))
    · exact Finset.empty_ssubset.2 (Finset.nonempty_iff_ne_empty.2 fun e => h2 (by simp [e]))
    · exact Finset.ssubset_univ_iff.2 fun e => hS (e ▸ hU)
    · exact Finset.ssubset_univ_iff.2 fun e => h1 (by simp [e])

/-- The star `{∅} ∪ {{i}}` is diamond-saturated. -/
theorem star_saturated (n : ℕ) : DiamondSaturated (star n) := by
  have hm : ∀ X : Finset (Fin n), X ∈ star n ↔ X = ∅ ∨ ∃ i, {i} = X := by simp [star]
  refine ⟨?_, fun S hS => ?_⟩
  · rintro ⟨a, -, b, hb, c, -, d, hd, h⟩
    rcases (hm d).1 hd with rfl | ⟨i, rfl⟩
    · exact Finset.not_ssubset_empty _ h.2.2.1
    · have := Finset.ssubset_singleton_iff.1 h.2.2.1
      subst this
      exact Finset.not_ssubset_empty _ h.1
  · rw [hm, not_or, not_exists] at hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS.1
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ S, j ≠ i := by
      by_contra! hall
      exact hS.2 i (Finset.eq_singleton_iff_unique_mem.2 ⟨hi, hall⟩).symm
    refine ⟨∅, Finset.mem_insert_of_mem ((hm _).2 (.inl rfl)), {i},
      Finset.mem_insert_of_mem ((hm _).2 (.inr ⟨i, rfl⟩)), {j},
      Finset.mem_insert_of_mem ((hm _).2 (.inr ⟨j, rfl⟩)), S, Finset.mem_insert_self _ _,
      by simp, by simp, ?_, ?_, by simpa using hji.symm, by simpa using hji⟩
    · exact Finset.ssubset_iff_subset_ne.2 ⟨by simpa using hi, hS.2 i⟩
    · exact Finset.ssubset_iff_subset_ne.2 ⟨by simpa using hj, hS.2 j⟩

/-- **The extremal families.** A family is diamond-saturated with `n + 1` members if and only if it
is a chain with `n + 1` members, the star `{∅} ∪ {{i}}`, or the family of complements of that
star. -/
theorem saturated_card_eq_iff :
    DiamondSaturated F ∧ F.card = n + 1 ↔
      (F.card = n + 1 ∧ ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X) ∨ F = star n ∨ F = dual (star n) := by
  constructor
  · rintro ⟨hF, hc⟩
    exact (hF.extremal hc).imp_left fun h => ⟨hc, h⟩
  · rintro (⟨hc, h⟩ | rfl | rfl)
    · exact ⟨saturated_of_chain hc h, hc⟩
    · exact ⟨star_saturated n, card_star n⟩
    · exact ⟨(star_saturated n).dual, (card_dual _).trans (card_star n)⟩

end DiamondSaturation
