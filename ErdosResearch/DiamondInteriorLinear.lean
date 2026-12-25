module
public import ErdosResearch.DiamondInterior
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Interior diamond-saturated families have at least `9n/8` members

The constant is improved to `4/3` in `ErdosResearch.DiamondInteriorThird`, with the lemmas below.

`F` is a diamond-saturated family of subsets of `[n]` that contains neither `∅` nor `[n]`. Ivan and
Jaffe conjecture `|F| ≥ 2n - c`. This file proves, with no condition on `F`:

* `nine_mul_le`: `9n ≤ 8|F|`;
* `card_unc_le`: if `|F| ≤ n + k`, at most `3k + 1` points lie in no minimal member.

The first follows from the second, applied to `F` and to the complements, and
`three_mul_le`: `2|F| ≥ 3n + 2 - w - w'`. That bound is weak only when many points lie in no minimal
member or in all maximal members, and `card_unc_le` says that `F` is then large for another reason.

## The proof of `card_unc_le`

Let `W = unc F` be the points in no minimal member. In each direction `i ∈ W` there is an edge
`Y, Y ∪ {i}` in `F` with `i ∉ Y` (`exists_edge`). `tops F i` are the upper ends of these edges.

1. **The count** (`card_extra`). A member is an upper end in at most one direction of `W`. So the
   members split into minimal members, upper ends and other *roots*. The bound
   `n + 1 ≤ |𝒜| + |ℳ| + |W|` of Ivan and Jaffe uses only some of them. What is left over counts
   on top of `n`: the roots in `extra F`, the members in `above F \ famM F`, and one for each
   direction with two edges.
2. **One edge.** Let `i` have a unique edge, with lower end `Y` (`One F i Y`). A member without `i`
   that is inside a member with `i` is inside `Y` (`One.subset`). If a member `p` without `i` is
   not inside `Y`, some member contains `i` and is inside `p ∪ {i}` (`One.exists_below`).
3. **Two such points `i`, `j`.** Either one of them lies in the lower end of the other, or
   `X ∪ {i, j}` is a member for some member `X` (`exists_pair_member`). The second kind gives
   different roots, so after removing few points only the first kind is left: a `Clique`.
4. **A clique `R`.** Few maximal members miss only points of `R` (`Clique.card_max_le`). Remove one
   missing point of each. Then no member contains the complement of `R`, so this complement is the
   top of a diamond. One of the two middle sets, `p`, is not inside the lower end of any `i ∈ R`
   (`Clique.exists_blocked`). By 2 there is a member inside `p ∪ {i}` with `i`, for each `i ∈ R`:
   these are `|R|` different members, and all but one lead to different roots in `extra F`
   (`Clique.card_le_of_no`).
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

open Classical in
/-- The members `p` that contain `i` and stay in `F` without it. -/
noncomputable def tops (F : Finset (Finset (Fin n))) (i : Fin n) : Finset (Finset (Fin n)) :=
  F.filter fun p => i ∈ p ∧ p.erase i ∈ F

theorem mem_tops {i : Fin n} {p : Finset (Fin n)} :
    p ∈ tops F i ↔ p ∈ F ∧ i ∈ p ∧ p.erase i ∈ F := by
  classical
  simp [tops]

theorem notMem_of_unc {i : Fin n} (hi : i ∈ unc F) {A : Finset (Fin n)} (hA : InA F A) : i ∉ A := by
  classical
  exact fun h => (Finset.mem_filter.1 hi).2 ⟨A, mem_famA.2 hA, h⟩

/-- A member is the upper end of an edge in at most one direction of `unc F`. -/
theorem eq_of_mem_tops (hF : DiamondSaturated F) {i j : Fin n} (hi : i ∈ unc F) (hj : j ∈ unc F)
    {p : Finset (Fin n)} (h : p ∈ tops F i) (h' : p ∈ tops F j) : i = j := by
  classical
  obtain ⟨hp, hip, hpi⟩ := mem_tops.1 h
  obtain ⟨-, hjp, hpj⟩ := mem_tops.1 h'
  by_contra hij
  obtain ⟨A, hA, hAp⟩ := exists_inA hp
  have hiA := notMem_of_unc hi hA
  have hjA := notMem_of_unc hj hA
  have hji : j ∈ p.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hjp⟩
  have hij' : i ∈ p.erase j := Finset.mem_erase.2 ⟨hij, hip⟩
  refine hF.1 ⟨A, hA.1, _, hpi, _, hpj, p, hp, ?_, ?_, Finset.erase_ssubset hip,
    Finset.erase_ssubset hjp, fun h => (Finset.mem_erase.1 (h hji)).1 rfl,
    fun h => (Finset.mem_erase.1 (h hij')).1 rfl⟩
  · exact lt_of_le_of_ne (fun x hx => Finset.mem_erase.2 ⟨fun e => hiA (e ▸ hx), hAp hx⟩)
      fun e => hjA (e ▸ hji)
  · exact lt_of_le_of_ne (fun x hx => Finset.mem_erase.2 ⟨fun e => hjA (e ▸ hx), hAp hx⟩)
      fun e => hiA (e ▸ hij')

/-- The direction `i` lies in no minimal member, and `(Y, Y ∪ {i})` is its only edge in `F`. -/
def One (F : Finset (Finset (Fin n))) (i : Fin n) (Y : Finset (Fin n)) : Prop :=
  i ∈ unc F ∧ i ∉ Y ∧ Y ∈ F ∧ insert i Y ∈ F ∧ ∀ Z ∈ F, i ∉ Z → insert i Z ∈ F → Z = Y

theorem exists_one {i : Fin n} (hi : i ∈ unc F) (h : (tops F i).card = 1) : ∃ Y, One F i Y := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
  obtain ⟨hvF, hiv, hve⟩ := mem_tops.1 (hv ▸ Finset.mem_singleton_self v : v ∈ tops F i)
  refine ⟨v.erase i, hi, Finset.notMem_erase i v, hve, by rwa [Finset.insert_erase hiv],
    fun Z hZ hiZ hZi => ?_⟩
  have : insert i Z ∈ tops F i :=
    mem_tops.2 ⟨hZi, Finset.mem_insert_self i Z, by rwa [Finset.erase_insert hiZ]⟩
  rw [hv, Finset.mem_singleton] at this
  rw [← this, Finset.erase_insert hiZ]

/-- Every minimal member lies in `Y`. -/
theorem One.min_subset (hF : DiamondSaturated F) {i : Fin n} {Y : Finset (Fin n)} (h : One F i Y)
    {A : Finset (Fin n)} (hA : InA F A) : A ⊆ Y := by
  obtain ⟨S, hS, hAS, hiS, hS'⟩ := exists_edge hF (fun A hA => notMem_of_unc h.1 hA) hA
  exact h.2.2.2.2 S hS hiS hS' ▸ hAS

/-- A member without `i` that lies in a member with `i` lies in `Y`. -/
theorem One.subset (hF : DiamondSaturated F) {i : Fin n} {Y : Finset (Fin n)} (h : One F i Y)
    {p z : Finset (Fin n)} (hp : p ∈ F) (hip : i ∉ p) (hz : z ∈ F) (hiz : i ∈ z) (hpz : p ⊆ z) :
    p ⊆ Y := by
  classical
  obtain ⟨X, hpX, hX⟩ := (F.filter fun X => i ∉ X ∧ ∃ z ∈ F, i ∈ z ∧ X ⊆ z).exists_le_maximal
    (Finset.mem_filter.2 ⟨hp, hip, z, hz, hiz, hpz⟩)
  obtain ⟨hXF, hiX, z', hz', hiz', hXz'⟩ := Finset.mem_filter.1 hX.prop
  by_cases hS : insert i X ∈ F
  · exact h.2.2.2.2 X hXF hiX hS ▸ hpX
  · obtain ⟨d, hd, z'', hz'', hXd, hdz, hSz, -, hSd⟩ := exists_incomparable_above hF hXF
      (Finset.ssubset_insert hiX) (fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
        exact (Finset.mem_insert.1 h1).resolve_right h2 ▸ h.1) hS hz'
      (Finset.insert_subset hiz' hXz')
    have hid : i ∉ d := fun hid => hSd (Finset.insert_subset hid hXd.subset)
    exact absurd (hX.le_of_ge (Finset.mem_filter.2 ⟨hd, hid, z'', hz'',
      hSz.subset (Finset.mem_insert_self _ _), hdz.subset⟩) hXd.subset) (not_le_of_gt hXd)

/-- If a member `p` without `i` does not lie in `Y`, some member with `i` lies in `p ∪ {i}`. -/
theorem One.exists_below (hF : DiamondSaturated F) {i : Fin n} {Y : Finset (Fin n)}
    (h : One F i Y) {p : Finset (Fin n)} (hp : p ∈ F) (hip : i ∉ p) (hpY : ¬ p ⊆ Y) :
    ∃ q ∈ F, i ∈ q ∧ q ⊆ insert i p := by
  classical
  have hno : ∀ z ∈ F, ¬ insert i p ⊆ z := fun z hz hz' =>
    hpY (h.subset hF hp hip hz (hz' (Finset.mem_insert_self i p))
      ((Finset.subset_insert i p).trans hz'))
  rcases hF.cases (fun h => hno _ h subset_rfl) with h' | ⟨a, -, c, -, d, hd, h'⟩ |
    ⟨a, ha, q, hq, r, hr, h'⟩
  · exact absurd (Finset.subset_insert i p) (not_subset_of_isBot hF h' hp)
  · exact absurd h'.2.2.1.subset (hno d hd)
  · by_contra hcon
    push Not at hcon
    have hsub : ∀ q ∈ F, q ⊆ insert i p → q ⊆ p := fun q hq hqp x hx =>
      (Finset.mem_insert.1 (hqp hx)).resolve_left fun e => hcon q hq (e ▸ hx) hqp
    have hqp := hsub q hq h'.2.2.1.subset
    have hrp := hsub r hr h'.2.2.2.1.subset
    exact hF.1 ⟨a, ha, q, hq, r, hr, p, hp, h'.1, h'.2.1,
      lt_of_le_of_ne hqp fun e => h'.2.2.2.2.2 (e ▸ hrp),
      lt_of_le_of_ne hrp fun e => h'.2.2.2.2.1 (e ▸ hqp), h'.2.2.2.2⟩

/-- A member that is not the upper end of an edge in a direction of `unc F`. -/
def Root (F : Finset (Finset (Fin n))) (r : Finset (Fin n)) : Prop :=
  r ∈ F ∧ ∀ l ∈ unc F, l ∈ r → r.erase l ∉ F

/-- Two points with a unique edge, neither in the other's `Y`: some `X` and `X ∪ {i, j}` are in
`F`. -/
theorem exists_pair_member (hF : DiamondSaturated F) {i j : Fin n} {Y Y' : Finset (Fin n)}
    (h : One F i Y) (h' : One F j Y') (hi : i ∉ Y') (hj : j ∉ Y) {A P : Finset (Fin n)}
    (hA : InA F A) (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P) :
    ∃ X ∈ F, A ⊆ X ∧ i ∉ X ∧ j ∉ X ∧ insert i (insert j X) ∈ F := by
  classical
  obtain ⟨X, hAX, hX⟩ := (F.filter fun X => i ∉ X ∧ j ∉ X ∧
    ∃ z ∈ F, i ∈ z ∧ j ∈ z ∧ X ⊆ z).exists_le_maximal (Finset.mem_filter.2 ⟨hA.1,
      notMem_of_unc h.1 hA, notMem_of_unc h'.1 hA, P, hP, hWP h.1, hWP h'.1, hAP⟩)
  obtain ⟨hXF, hiX, hjX, z, hz, hiz, hjz, hXz⟩ := Finset.mem_filter.1 hX.prop
  refine ⟨X, hXF, hAX, hiX, hjX, ?_⟩
  by_contra hS
  obtain ⟨d, hd, z', hz', hXd, hdz, hSz, -, hSd⟩ := exists_incomparable_above hF hXF
    (lt_of_lt_of_le (Finset.ssubset_insert hjX) (Finset.subset_insert i _)) (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
      rcases Finset.mem_insert.1 h1 with e | e
      · exact e ▸ h.1
      · exact (Finset.mem_insert.1 e).resolve_right h2 ▸ h'.1) hS hz
    (Finset.insert_subset hiz (Finset.insert_subset hjz hXz))
  have hiz' := hSz.subset (Finset.mem_insert_self i _)
  have hjz' := hSz.subset (Finset.mem_insert_of_mem (Finset.mem_insert_self j X))
  by_cases hid : i ∈ d <;> by_cases hjd : j ∈ d
  · exact hSd (Finset.insert_subset hid (Finset.insert_subset hjd hXd.subset))
  · exact hi (h'.subset hF hd hjd hz' hjz' hdz.subset hid)
  · exact hj (h.subset hF hd hid hz' hiz' hdz.subset hjd)
  · exact absurd (hX.le_of_ge (Finset.mem_filter.2 ⟨hd, hid, hjd, z', hz', hiz', hjz', hdz.subset⟩)
      hXd.subset) (not_le_of_gt hXd)

/-- Two members with a common lower and a common upper bound in `F` are comparable. -/
theorem comparable (hF : DiamondSaturated F) {A X Y Z : Finset (Fin n)} (hA : A ∈ F) (hX : X ∈ F)
    (hY : Y ∈ F) (hZ : Z ∈ F) (h1 : A ⊆ X) (h2 : A ⊆ Y) (h3 : X ⊆ Z) (h4 : Y ⊆ Z) :
    X ⊆ Y ∨ Y ⊆ X := by
  by_contra hc
  push Not at hc
  refine hF.1 ⟨A, hA, X, hX, Y, hY, Z, hZ, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_,
    lt_of_le_of_ne h3 ?_, lt_of_le_of_ne h4 ?_, hc.1, hc.2⟩
  · rintro rfl; exact hc.1 h2
  · rintro rfl; exact hc.2 h1
  · rintro rfl; exact hc.2 h4
  · rintro rfl; exact hc.1 h3

/-- `p` is reached from `r` inside `F` by adding points of `unc F` one at a time. -/
inductive Reach (F : Finset (Finset (Fin n))) (r : Finset (Fin n)) : Finset (Fin n) → Prop
  | refl : Reach F r r
  | step {p : Finset (Fin n)} {l : Fin n} : l ∈ unc F → l ∈ p → p ∈ F → p.erase l ∈ F →
      Reach F r (p.erase l) → Reach F r p

theorem Reach.subset {r p : Finset (Fin n)} (h : Reach F r p) : r ⊆ p := by
  induction h with
  | refl => exact subset_rfl
  | step _ _ _ _ _ ih => exact ih.trans (Finset.erase_subset _ _)

theorem Reach.subset_union {r p : Finset (Fin n)} (h : Reach F r p) : p ⊆ r ∪ unc F := by
  classical
  induction h with
  | refl => exact Finset.subset_union_left
  | @step p l hl _ _ _ _ ih =>
    intro x hx
    by_cases hxl : x = l
    · exact Finset.mem_union_right _ (hxl ▸ hl)
    · exact ih (Finset.mem_erase.2 ⟨hxl, hx⟩)

theorem exists_reach (p : Finset (Fin n)) : p ∈ F → ∃ r, Root F r ∧ Reach F r p := by
  classical
  induction p using Finset.strongInduction with
  | H p ih =>
    intro hp
    by_cases hr : ∀ l ∈ unc F, l ∈ p → p.erase l ∉ F
    · exact ⟨p, ⟨hp, hr⟩, .refl⟩
    push Not at hr
    obtain ⟨l, hl, hlp, hpl⟩ := hr
    obtain ⟨r, hr, h⟩ := ih _ (Finset.erase_ssubset hlp) hpl
    exact ⟨r, hr, .step hl hlp hp hpl h⟩

/-- On the way to `p ∋ i`, either the root contains `i` or the edge of `i` is used. -/
theorem One.mem_or_edge {i : Fin n} {Y r p : Finset (Fin n)} (h : One F i Y) (hr : Reach F r p) :
    i ∈ p → i ∈ r ∨ insert i Y ⊆ p := by
  classical
  induction hr with
  | refl => exact Or.inl
  | @step p l hl hlp hp hpl _ ih =>
    intro hip
    by_cases hli : l = i
    · subst hli
      have := h.2.2.2.2 _ hpl (Finset.notMem_erase l p) (by rwa [Finset.insert_erase hlp])
      rw [← this, Finset.insert_erase hlp]
      exact Or.inr subset_rfl
    · exact (ih (Finset.mem_erase.2 ⟨fun e => hli e.symm, hip⟩)).imp id
        fun h => h.trans (Finset.erase_subset _ _)

/-- A member between the root and `z` has a next step towards `z`. -/
theorem Reach.next (hF : DiamondSaturated F) {r z X : Finset (Fin n)} (hr : r ∈ F)
    (h : Reach F r z) (hX : X ∈ F) (hrX : r ⊆ X) :
    X ⊂ z → ∃ l ∈ unc F, l ∉ X ∧ insert l X ∈ F ∧ insert l X ⊆ z := by
  classical
  induction h with
  | refl => exact fun h => absurd hrX h.2
  | @step p l hl hlp hp hpl hrp ih =>
    intro hXp
    rcases comparable hF hr hX hpl hp hrX hrp.subset hXp.subset (Finset.erase_subset _ _) with h | h
    · rcases h.eq_or_ssubset with e | h
      · subst e
        exact ⟨l, hl, Finset.notMem_erase l p, by rwa [Finset.insert_erase hlp],
          by rw [Finset.insert_erase hlp]⟩
      · obtain ⟨m, h1, h2, h3, h4⟩ := ih h
        exact ⟨m, h1, h2, h3, h4.trans (Finset.erase_subset _ _)⟩
    · have hlX : l ∉ X := fun hlX => hXp.2 (by
        rw [← Finset.insert_erase hlp]
        exact Finset.insert_subset hlX h)
      have : X = p.erase l := le_antisymm
        (fun x (hx : x ∈ X) => Finset.mem_erase.2
          ⟨fun (e : x = l) => hlX (e ▸ hx), hXp.subset hx⟩) h
      subst this
      exact ⟨l, hl, Finset.notMem_erase l p, by rwa [Finset.insert_erase hlp],
        by rw [Finset.insert_erase hlp]⟩

/-- There are two different minimal members. -/
theorem exists_two_inA (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    ∃ A P A', InA F A ∧ InA F A' ∧ A ≠ A' ∧ InM F P ∧ A ⊆ P := by
  obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h => h0 (Finset.subset_empty.1 h ▸ hA.1)
  obtain ⟨P, Q, hP, hQ, -, -, -, hint⟩ := hB.exists_pair
  obtain ⟨A, hA, hAP⟩ := exists_inA hP.1
  obtain ⟨A', hA', hAQ⟩ := exists_inA hQ.1
  refine ⟨A, P, A', hA, hA', ?_, hP, hAP⟩
  rintro rfl
  exact not_subset_of_isBot hF hB.1 hA.1 (hint ▸ Finset.subset_inter hAP hAQ)

open Classical in
/-- The points of `unc F` with a unique edge. -/
noncomputable def single (F : Finset (Finset (Fin n))) : Finset (Fin n) :=
  (unc F).filter fun i => (tops F i).card = 1

open Classical in
/-- The points of `unc F` with two or more edges, except `i₀`. -/
noncomputable def multi (F : Finset (Finset (Fin n))) (i₀ : Fin n) : Finset (Fin n) :=
  ((unc F).erase i₀).filter fun i => (tops F i).card ≠ 1

open Classical in
/-- The roots that are not minimal members. -/
noncomputable def roots (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter fun p => p ∉ famA F ∧ Root F p

open Classical in
/-- The roots `p`, not minimal members, that miss some point of `single F` or have
`p ∪ unc F ∉ F`. -/
noncomputable def extra (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (roots F).filter fun p => ¬ (single F ⊆ p ∧ p ∪ unc F ∈ F)

open Classical in
/-- The members that contain `unc F`. All of `ℳ` is among them. -/
noncomputable def above (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter fun p => unc F ⊆ p

open Classical in
/-- The maximal members. -/
noncomputable def maxM (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter fun z => ∀ z' ∈ F, z ⊆ z' → z' = z

theorem mem_maxM {z : Finset (Fin n)} : z ∈ maxM F ↔ z ∈ F ∧ ∀ z' ∈ F, z ⊆ z' → z' = z := by
  classical
  simp [maxM]

open Classical in
/-- The upper ends of edges in direction `i` that are maximal members and miss a point of
`unc F`. -/
noncomputable def ends (F : Finset (Finset (Fin n))) (i : Fin n) : Finset (Finset (Fin n)) :=
  (tops F i).filter fun p => p ∈ maxM F ∧ ¬ unc F ⊆ p

theorem mem_ends {i : Fin n} {p : Finset (Fin n)} :
    p ∈ ends F i ↔ p ∈ tops F i ∧ p ∈ maxM F ∧ ¬ unc F ⊆ p := by
  classical
  simp [ends]

theorem mem_single {i : Fin n} : i ∈ single F ↔ i ∈ unc F ∧ (tops F i).card = 1 := by
  classical
  simp [single]

theorem mem_roots {p : Finset (Fin n)} : p ∈ roots F ↔ p ∉ famA F ∧ Root F p := by
  classical
  simp only [roots, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

theorem mem_extra {p : Finset (Fin n)} :
    p ∈ extra F ↔ p ∈ roots F ∧ ¬ (single F ⊆ p ∧ p ∪ unc F ∈ F) := by
  classical
  simp [extra]

theorem mem_above {p : Finset (Fin n)} : p ∈ above F ↔ p ∈ F ∧ unc F ⊆ p := by
  classical
  simp [above]

/-- Going down from `Q` along edges in directions of `unc F` ends in a root that contains
`single F`, or meets an edge in direction `i₀`. -/
theorem exists_base (hF : DiamondSaturated F) {i₀ : Fin n} (hi₀ : i₀ ∈ unc F)
    (Q : Finset (Fin n)) : Q ∈ F → single F ⊆ Q → i₀ ∈ Q → (¬ ∀ A, InA F A → A ⊆ Q) →
    ∃ X ∈ F, X ∪ unc F = Q ∪ unc F ∧ ((X ∈ roots F ∧ single F ⊆ X) ∨ X ∈ tops F i₀) := by
  classical
  induction Q using Finset.strongInduction with
  | H Q ih =>
    intro hQ hsQ hiQ hnot
    by_cases hr : ∀ l ∈ unc F, l ∈ Q → Q.erase l ∉ F
    · exact ⟨Q, hQ, rfl, Or.inl ⟨mem_roots.2 ⟨fun h => notMem_of_unc hi₀ (mem_famA.1 h) hiQ,
        hQ, hr⟩, hsQ⟩⟩
    push Not at hr
    obtain ⟨l, hl, hlQ, hQl⟩ := hr
    by_cases hli : l = i₀
    · exact ⟨Q, hQ, rfl, Or.inr (mem_tops.2 ⟨hQ, hiQ, hli ▸ hQl⟩)⟩
    have hls : l ∉ single F := fun hls => by
      obtain ⟨Y, hY⟩ := exists_one hl (mem_single.1 hls).2
      have : Q.erase l = Y := hY.2.2.2.2 _ hQl (Finset.notMem_erase l Q)
        (by rwa [Finset.insert_erase hlQ])
      exact hnot fun A hA => (hY.min_subset hF hA).trans (this ▸ Finset.erase_subset l Q)
    obtain ⟨X, hX, hXQ, h⟩ := ih _ (Finset.erase_ssubset hlQ) hQl
      (fun x hx => Finset.mem_erase.2 ⟨fun e => hls (e ▸ hx), hsQ hx⟩)
      (Finset.mem_erase.2 ⟨fun e => hli e.symm, hiQ⟩)
      fun h => hnot fun A hA => (h A hA).trans (Finset.erase_subset _ _)
    refine ⟨X, hX, hXQ.trans ?_, h⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    by_cases hx : x = l
    · simp [hx, hl]
    · simp [hx]

theorem unc_subset_of_inM (hF : DiamondSaturated F) {P : Finset (Fin n)} (hP : InM F P) :
    unc F ⊆ P := by
  obtain ⟨-, B, hB, q, -, r, -, h⟩ := hP
  exact (hB.unc_subset hF).trans h.1.subset

/-- No member other than `[n]` contains all minimal members and all of `unc F`. -/
theorem not_forall_subset (h1 : Finset.univ ∉ F) {P : Finset (Fin n)} (hP : P ∈ F)
    (hWP : unc F ⊆ P) : ¬ ∀ A, InA F A → A ⊆ P := by
  classical
  intro h
  refine h1 ((Finset.eq_univ_of_forall fun x => ?_ : P = Finset.univ) ▸ hP)
  by_cases hx : x ∈ unc F
  · exact hWP hx
  · obtain ⟨A, hA, hxA⟩ : Cov (famA F) x := by
      by_contra hc
      exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, hc⟩)
    exact h A (mem_famA.1 hA) hxA

/-- The members that contain `unc F` are at most as many as the roots outside `extra F` and the
upper ends in direction `i₀` outside `ends F i₀` together. `𝒱` are the roots that this count does not
use. The others that miss a point of `unc F` are at most as many as the upper ends that contain
`unc F`. -/
theorem card_above_le (hF : DiamondSaturated F) (h1 : Finset.univ ∉ F) {i₀ : Fin n}
    (hi₀ : i₀ ∈ unc F) :
    ∃ 𝒱 : Finset (Finset (Fin n)), (above F).card + (extra F).card + (ends F i₀).card + 𝒱.card ≤
        (roots F).card + (tops F i₀).card ∧
      ∀ 𝒬 ⊆ roots F \ extra F, (∀ Q ∈ 𝒬, Q ∉ 𝒱 ∧ ¬ unc F ⊆ Q) →
        ∃ 𝒯 ⊆ above F, 𝒬.card = 𝒯.card ∧ ∀ P ∈ 𝒯, ∃ l ∈ unc F, P ∈ tops F l := by
  classical
  have key : ∀ P ∈ above F, ∃ X ∈ (roots F \ extra F) ∪ (tops F i₀ \ ends F i₀),
      X ∪ unc F = P ∧ (X = P ∨ ∃ l ∈ unc F, P ∈ tops F l) := fun P hP => by
    obtain ⟨hP, hWP⟩ := mem_above.1 hP
    have hsP : single F ⊆ P := fun x hx => hWP (mem_single.1 hx).1
    by_cases hr : ∀ l ∈ unc F, l ∈ P → P.erase l ∉ F
    · refine ⟨P, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨mem_roots.2 ⟨fun h =>
        notMem_of_unc hi₀ (mem_famA.1 h) (hWP hi₀), hP, hr⟩, fun h => (mem_extra.1 h).2
          ⟨hsP, ?_⟩⟩), Finset.union_eq_left.2 hWP, Or.inl rfl⟩
      rwa [Finset.union_eq_left.2 hWP]
    push Not at hr
    obtain ⟨l, hl, hlP, hPl⟩ := hr
    obtain ⟨X, -, hXP, h⟩ := exists_base hF hi₀ P hP hsP (hWP hi₀) (not_forall_subset h1 hP hWP)
    have hXP := hXP.trans (Finset.union_eq_left.2 hWP)
    refine ⟨X, ?_, hXP, Or.inr ⟨l, hl, mem_tops.2 ⟨hP, hlP, hPl⟩⟩⟩
    rcases h with ⟨h, h'⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, fun h'' =>
        (mem_extra.1 h'').2 ⟨h', hXP.symm ▸ hP⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, fun h' => ?_⟩)
      obtain ⟨-, hm, hW⟩ := mem_ends.1 h'
      exact hW ((mem_maxM.1 hm).2 P hP (hXP ▸ Finset.subset_union_left) ▸ hWP)
  choose! φ hφ hφP hφt using key
  have hinj : Set.InjOn φ (above F) := fun P hP Q hQ e => by
    rw [← hφP P hP, ← hφP Q hQ, e]
  refine ⟨(roots F \ extra F) \ (above F).image φ, ?_, fun 𝒬 h𝒬 h => ?_⟩
  · have h2 : (above F).image φ ∪ ((roots F \ extra F) \ (above F).image φ) ⊆
        (roots F \ extra F) ∪ (tops F i₀ \ ends F i₀) :=
      Finset.union_subset (Finset.image_subset_iff.2 hφ)
        (Finset.sdiff_subset.trans Finset.subset_union_left)
    have h2 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_image_of_injOn hinj] at h2
    have h3 := Finset.card_union_le (roots F \ extra F) (tops F i₀ \ ends F i₀)
    have h4 := Finset.card_sdiff_add_card_eq_card (s := extra F) (t := roots F)
      fun p hp => (mem_extra.1 hp).1
    have h5 := Finset.card_sdiff_add_card_eq_card (s := ends F i₀) (t := tops F i₀)
      fun p hp => (mem_ends.1 hp).1
    omega
  · have h2 : ∀ Q ∈ 𝒬, ∃ P ∈ above F, φ P = Q := fun Q hQ => by
      by_contra hc
      exact (h Q hQ).1 (Finset.mem_sdiff.2 ⟨h𝒬 hQ, fun h => hc (by simpa using h)⟩)
    refine ⟨(above F).filter fun P => φ P ∈ 𝒬, Finset.filter_subset _ _, ?_, fun P hP => ?_⟩
    · rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      congr 1
      ext Q
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun hQ => ?_, ?_⟩
      · obtain ⟨P, hP, e⟩ := h2 Q hQ
        exact ⟨P, ⟨hP, e.symm ▸ hQ⟩, e⟩
      · rintro ⟨P, ⟨-, hP⟩, rfl⟩
        exact hP
    · obtain ⟨hP, hPQ⟩ := Finset.mem_filter.1 hP
      exact (hφt P hP).resolve_left fun e => (h _ hPQ).2 (e.symm ▸ (mem_above.1 hP).2)

theorem tops_nonempty (hF : DiamondSaturated F) (h0 : F.Nonempty) {i : Fin n} (hi : i ∈ unc F) :
    1 ≤ (tops F i).card := by
  classical
  obtain ⟨X, hX⟩ := h0
  obtain ⟨A, hA, -⟩ := exists_inA hX
  obtain ⟨S, hS, -, hiS, hS'⟩ := exists_edge hF (fun A hA => notMem_of_unc hi hA) hA
  exact Finset.card_pos.2 ⟨insert i S, mem_tops.2 ⟨hS', Finset.mem_insert_self _ _, by
    rwa [Finset.erase_insert hiS]⟩⟩

/-- **The count.** The roots in `extra F`, the members in `above F \ famM F`, the edges after the
first in each direction other than `i₀`, the members in `ends F i₀` and the unused roots `𝒱` all come
on top of `n`. -/
theorem card_extra_sum (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) {i₀ : Fin n}
    (hi₀ : i₀ ∈ unc F) :
    ∃ 𝒱 : Finset (Finset (Fin n)), n + (extra F).card + (above F \ famM F).card +
        ∑ i ∈ (unc F).erase i₀, ((tops F i).card - 1) + (ends F i₀).card + 𝒱.card ≤ F.card ∧
      ∀ 𝒬 ⊆ roots F \ extra F, (∀ Q ∈ 𝒬, Q ∉ 𝒱 ∧ ¬ unc F ⊆ Q) →
        ∃ 𝒯 ⊆ above F, 𝒬.card = 𝒯.card ∧ ∀ P ∈ 𝒯, ∃ l ∈ unc F, P ∈ tops F l := by
  classical
  obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h => h0 (Finset.subset_empty.1 h ▸ hA.1)
  obtain ⟨P, -, hP, -⟩ := hB.exists_pair
  have h3 : n + 1 ≤ (famA F).card + (famM F).card + (unc F).card := by
    obtain ⟨l, r, hp⟩ := exists_peel (famA F)
    exact count_all hp (unc F) (fun x hx => by simpa [unc] using hx)
      (fun x hx _ => hasPair hF hp hx) ⟨P, mem_famM.2 hP⟩
  obtain ⟨𝒱, h4, h𝒱⟩ := card_above_le hF h1 hi₀
  refine ⟨𝒱, ?_, h𝒱⟩
  have h9 := Finset.card_sdiff_add_card_eq_card (s := famM F) (t := above F) fun P hP =>
    mem_above.2 ⟨(mem_famM.1 hP).1, unc_subset_of_inM hF (mem_famM.1 hP)⟩
  -- the members split into minimal members, upper ends and other roots
  have h5 : (famA F).card + ∑ i ∈ unc F, (tops F i).card + (roots F).card ≤ F.card := by
    have hT : ((unc F).biUnion (tops F)).card = ∑ i ∈ unc F, (tops F i).card :=
      Finset.card_biUnion fun i hi j hj hij => Finset.disjoint_left.2 fun p hp hp' =>
        hij (eq_of_mem_tops hF hi hj hp hp')
    have hd1 : Disjoint (famA F) ((unc F).biUnion (tops F)) := Finset.disjoint_left.2
      fun p hp hp' => by
        obtain ⟨i, hi, hip⟩ := Finset.mem_biUnion.1 hp'
        exact notMem_of_unc hi (mem_famA.1 hp) (mem_tops.1 hip).2.1
    have hd2 : Disjoint (famA F ∪ (unc F).biUnion (tops F)) (roots F) := Finset.disjoint_left.2
      fun p hp hp' => by
        obtain ⟨hpA, hpr⟩ := mem_roots.1 hp'
        rcases Finset.mem_union.1 hp with h | h
        · exact hpA h
        · obtain ⟨i, hi, hip⟩ := Finset.mem_biUnion.1 h
          exact hpr.2 i hi (mem_tops.1 hip).2.1 (mem_tops.1 hip).2.2
    rw [← hT, ← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    refine Finset.card_le_card (Finset.union_subset (Finset.union_subset
      (fun X hX => (mem_famA.1 hX).1) fun X hX => ?_) fun X hX => (mem_roots.1 hX).2.1)
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hX
    exact (mem_tops.1 hi).1
  have h6 : ((unc F).erase i₀).card + ∑ i ∈ (unc F).erase i₀, ((tops F i).card - 1) ≤
      ∑ i ∈ (unc F).erase i₀, (tops F i).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := tops_nonempty hF ⟨P, hP.1⟩ (Finset.mem_of_mem_erase hi)
    omega
  have h7 := Finset.add_sum_erase (unc F) (fun i => (tops F i).card) hi₀
  have h8 := Finset.card_erase_add_one hi₀
  omega

theorem card_multi_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (i₀ : Fin n) :
    (multi F i₀).card ≤ ∑ i ∈ (unc F).erase i₀, ((tops F i).card - 1) := by
  classical
  rw [multi, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨A, -, -, hA, -⟩ := exists_two_inA hF h0
  have := tops_nonempty hF ⟨A, hA.1⟩ (Finset.mem_of_mem_erase hi)
  split_ifs <;> omega

/-- The count with one for each point that has two edges. -/
theorem card_extra (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) {i₀ : Fin n}
    (hi₀ : i₀ ∈ unc F) :
    n + (extra F).card + (above F \ famM F).card + (multi F i₀).card ≤ F.card := by
  classical
  obtain ⟨_, h2, -⟩ := card_extra_sum hF h0 h1 hi₀
  have h3 := card_multi_le hF h0 i₀
  omega

open Classical in
/-- The lower end of the unique edge in direction `i`. -/
noncomputable def lowEnd (F : Finset (Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  if h : ∃ Y, One F i Y then h.choose else ∅

theorem one_lowEnd {i : Fin n} (hi : i ∈ single F) : One F i (lowEnd F i) := by
  have h := exists_one (mem_single.1 hi).1 (mem_single.1 hi).2
  rw [lowEnd, dite_eq_left h]
  exact h.choose_spec

/-- Points with a unique edge, for any two of which one is below the edge of the other. -/
def Clique (F : Finset (Finset (Fin n))) (R : Finset (Fin n)) : Prop :=
  R ⊆ single F ∧ ∀ i ∈ R, ∀ j ∈ R, i ≠ j → i ∈ lowEnd F j ∨ j ∈ lowEnd F i

open Classical in
/-- The maximal members that miss only points of `R` are at most as many as the roots in
`extra F` that contain all minimal members. -/
theorem Clique.card_max_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    {R : Finset (Fin n)} (hR : Clique F R) {𝒵 : Finset (Finset (Fin n))}
    (h𝒵 : ∀ z ∈ 𝒵, z ∈ F ∧ (∀ z' ∈ F, z ⊆ z' → z' = z) ∧ ∀ x, x ∉ z → x ∈ R) :
    𝒵.card ≤ ((extra F).filter fun r => ∀ A, InA F A → A ⊆ r).card := by
  classical
  obtain ⟨A₁, -, A₂, hA₁, hA₂, hne, -, -⟩ := exists_two_inA hF h0
  have hAz : ∀ z ∈ 𝒵, ∀ A, InA F A → A ⊆ z := fun z hz A hA x hx => by
    by_contra hxz
    exact notMem_of_unc (mem_single.1 (hR.1 ((h𝒵 z hz).2.2 x hxz))).1 hA hx
  have key : ∀ z ∈ 𝒵, ∃ r, Root F r ∧ Reach F r z := fun z hz => exists_reach z (h𝒵 z hz).1
  choose! ρ hρ hρz using key
  have hAρ : ∀ z ∈ 𝒵, ∀ A, InA F A → A ⊆ ρ z := fun z hz A hA x hx =>
    (Finset.mem_union.1 ((hρz z hz).subset_union (hAz z hz A hA hx))).resolve_right
      fun h => notMem_of_unc h hA hx
  refine Finset.card_le_card_of_injOn ρ (fun z hz => ?_) fun z hz z' hz' e => ?_
  · refine Finset.mem_filter.2 ⟨mem_extra.2 ⟨mem_roots.2 ⟨fun h => ?_, hρ z hz⟩, fun h => ?_⟩,
      hAρ z hz⟩
    · have h := mem_famA.1 h
      exact hne ((h.2 A₁ hA₁.1 (hAρ z hz A₁ hA₁)).trans (h.2 A₂ hA₂.1 (hAρ z hz A₂ hA₂)).symm)
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ z := by
        by_contra hc
        push Not at hc
        exact h1 (Finset.eq_univ_of_forall hc ▸ (h𝒵 z hz).1)
      exact hx ((hρz z hz).subset (h.1 (hR.1 ((h𝒵 z hz).2.2 x hx))))
  · by_contra hzz
    obtain ⟨hzF, hzm, hzR⟩ := h𝒵 z hz
    obtain ⟨hzF', hzm', hzR'⟩ := h𝒵 z' hz'
    have hr := (hρ z hz).1
    -- the largest member between the common root and both
    obtain ⟨X, hrX, hX⟩ := (F.filter fun X => X ⊆ z ∧ X ⊆ z').exists_le_maximal
      (Finset.mem_filter.2 ⟨hr, (hρz z hz).subset, e ▸ (hρz z' hz').subset⟩)
    obtain ⟨hXF, hXz, hXz'⟩ := Finset.mem_filter.1 hX.prop
    have s1 : X ⊂ z := lt_of_le_of_ne hXz fun e' => hzz (hzm z' hzF' (e' ▸ hXz')).symm
    have s2 : X ⊂ z' := lt_of_le_of_ne hXz' fun e' => hzz (hzm' z hzF (e' ▸ hXz))
    obtain ⟨l, hl, hlX, hlF, hlz⟩ := (hρz z hz).next hF hr hXF hrX s1
    obtain ⟨m, hm, hmX, hmF, hmz⟩ := (hρz z' hz').next hF (hρ z' hz').1 hXF (e ▸ hrX) s2
    have hlz' : l ∉ z' := fun h => hlX (hX.le_of_ge (Finset.mem_filter.2
      ⟨hlF, hlz, Finset.insert_subset h hXz'⟩) (Finset.subset_insert l X)
        (Finset.mem_insert_self l X))
    have hmz' : m ∉ z := fun h => hmX (hX.le_of_ge (Finset.mem_filter.2
      ⟨hmF, Finset.insert_subset h hXz, hmz⟩) (Finset.subset_insert m X)
        (Finset.mem_insert_self m X))
    have hlR := hzR' l hlz'
    have hmR := hzR m hmz'
    have hlm : l ≠ m := fun e => hmz' (e ▸ hlz (Finset.mem_insert_self l X))
    have e1 : X = lowEnd F l := (one_lowEnd (hR.1 hlR)).2.2.2.2 X hXF hlX hlF
    have e2 : X = lowEnd F m := (one_lowEnd (hR.1 hmR)).2.2.2.2 X hXF hmX hmF
    rcases hR.2 l hlR m hmR hlm with h | h
    · exact hlX (e2 ▸ h)
    · exact hmX (e1 ▸ h)

/-- If the set `S` misses the clique `R` and lies in no member, some member inside `S` lies below no
edge in a direction of `R`. -/
theorem Clique.exists_blocked (hF : DiamondSaturated F) {R S : Finset (Fin n)} (hR : Clique F R)
    (hRS : ∀ i ∈ R, i ∉ S) (hno : ∀ z ∈ F, ¬ S ⊆ z) :
    ∃ p ∈ F, p ⊆ S ∧ ∀ i ∈ R, ¬ p ⊆ lowEnd F i := by
  classical
  rcases hF.cases (fun h => hno _ h subset_rfl) with ⟨p, hp, q, -, r, -, h⟩ |
    ⟨a, -, c, -, d, hd, h⟩ | ⟨a, ha, p, hp, q, hq, h⟩
  · exact absurd h.1.subset (hno p hp)
  · exact absurd h.2.2.1.subset (hno d hd)
  have hpR : ∀ i ∈ R, i ∉ p := fun i hi hip => hRS i hi (h.2.2.1.subset hip)
  have hqR : ∀ i ∈ R, i ∉ q := fun i hi hiq => hRS i hi (h.2.2.2.1.subset hiq)
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, hpi⟩ := hcon p hp h.2.2.1.subset
  obtain ⟨j, hj, hqj⟩ := hcon q hq h.2.2.2.1.subset
  have hoi := one_lowEnd (hR.1 hi)
  have hoj := one_lowEnd (hR.1 hj)
  -- both would lie in the lower end of the same edge
  have hboth : ∀ m ∈ R, p ⊆ lowEnd F m → q ⊆ lowEnd F m → False := fun m hm h2 h3 => by
    exact (comparable hF ha hp hq (one_lowEnd (hR.1 hm)).2.2.1 h.1.subset h.2.1.subset h2 h3).elim
      h.2.2.2.2.1 h.2.2.2.2.2
  by_cases hij : i = j
  · subst hij
    exact hboth i hi hpi hqj
  rcases hR.2 i hi j hj hij with h2 | h2
  · exact hboth i hi hpi (hoi.subset hF hq (hqR i hi) hoj.2.2.1 h2 hqj)
  · exact hboth j hj (hoj.subset hF hp (hpR j hj) hoi.2.2.1 h2 hpi) hqj

/-- If no member contains all points outside the clique `R`, then `|R| ≤ |extra F| + 1`. -/
theorem Clique.card_le_of_no (hF : DiamondSaturated F)
    {R : Finset (Fin n)} (hR : Clique F R) (hno : ∀ z ∈ F, ¬ Rᶜ ⊆ z) :
    R.card ≤ (extra F).card + 1 := by
  classical
  obtain ⟨p, hp, hpS, hpl⟩ := hR.exists_blocked hF
    (fun i hi h => Finset.mem_compl.1 h hi) hno
  have hpR : ∀ i ∈ R, i ∉ p := fun i hi h => Finset.mem_compl.1 (hpS h) hi
  rcases Nat.lt_or_ge 1 R.card with hcard | hcard
  swap
  · omega
  have key : ∀ i ∈ R, ∃ r, Root F r ∧ r ⊆ insert i p ∧ (i ∈ r ∨ lowEnd F i ⊆ p) := fun i hi => by
    have ho := one_lowEnd (hR.1 hi)
    obtain ⟨q, hq, hiq, hqp⟩ := ho.exists_below hF hp (hpR i hi) (hpl i hi)
    obtain ⟨r, hr, hrq⟩ := exists_reach q hq
    refine ⟨r, hr, hrq.subset.trans hqp, (ho.mem_or_edge hrq hiq).imp id fun h x hx => ?_⟩
    exact (Finset.mem_insert.1 (hqp (h (Finset.mem_insert_of_mem hx)))).resolve_left
      fun e => ho.2.1 (e ▸ hx)
  choose! ρ hρ hρp hρi using key
  have hB : (R.filter fun i => lowEnd F i ⊆ p).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => by
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
    by_contra hij
    rcases hR.2 i hi j hj hij with h | h
    · exact hpR i hi (hj' h)
    · exact hpR j hj (hi' h)
  have hG : (R.filter fun i => i ∈ ρ i).card ≤ (extra F).card := by
    refine Finset.card_le_card_of_injOn ρ (fun i hi => ?_) fun i hi j hj e => ?_
    · obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
      refine mem_extra.2 ⟨mem_roots.2 ⟨fun h =>
        notMem_of_unc (mem_single.1 (hR.1 hi)).1 (mem_famA.1 h) hi', hρ i hi⟩, fun h => ?_⟩
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard i
      rcases Finset.mem_insert.1 (hρp i hi (h.1 (hR.1 hj))) with e | e
      · exact hji e
      · exact hpR j hj e
    · obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
      rcases Finset.mem_insert.1 (hρp j hj (e ▸ hi')) with e | e
      · exact e
      · exact absurd e (hpR i hi)
  have hsub : R ⊆ (R.filter fun i => i ∈ ρ i) ∪ R.filter fun i => lowEnd F i ⊆ p := fun i hi =>
    (hρi i hi).elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩))
      fun h => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_union_le (R.filter fun i => i ∈ ρ i) (R.filter fun i => lowEnd F i ⊆ p)
  omega

/-- **A clique** has at most `2 |extra F| + 1` points. -/
theorem Clique.card_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    {R : Finset (Fin n)} (hR : Clique F R) : R.card ≤ 2 * (extra F).card + 1 := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨i₁, -⟩
  · simp
  have : Nonempty (Fin n) := ⟨i₁⟩
  set 𝒵 := F.filter fun z => (∀ z' ∈ F, z ⊆ z' → z' = z) ∧ ∀ x, x ∉ z → x ∈ R with h𝒵
  have h2 : 𝒵.card ≤ (extra F).card :=
    (hR.card_max_le hF h0 h1 fun z hz =>
      ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩).trans (Finset.card_filter_le _ _)
  have key : ∀ z ∈ 𝒵, ∃ x, x ∉ z := fun z hz => by
    by_contra hc
    push Not at hc
    exact h1 (Finset.eq_univ_of_forall hc ▸ (Finset.mem_filter.1 hz).1)
  choose! x hx using key
  -- remove one missing point of each maximal member
  have hR' : Clique F (R \ 𝒵.image x) := ⟨Finset.sdiff_subset.trans hR.1, fun i hi j hj =>
    hR.2 i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1⟩
  have h3 := hR'.card_le_of_no hF fun z hz hsub => by
    obtain ⟨z', hzz', hz'⟩ := F.exists_le_maximal hz
    have hout : ∀ y, y ∉ z' → y ∈ R \ 𝒵.image x := fun y hy => by
      by_contra hc
      exact hy (hzz' (hsub (Finset.mem_compl.2 hc)))
    have hz𝒵 : z' ∈ 𝒵 := Finset.mem_filter.2 ⟨hz'.prop, fun z'' h'' hle =>
      le_antisymm (hz'.le_of_ge h'' hle) hle, fun y hy => (Finset.mem_sdiff.1 (hout y hy)).1⟩
    exact (Finset.mem_sdiff.1 (hout _ (hx z' hz𝒵))).2 (Finset.mem_image_of_mem x hz𝒵)
  have h4 := Finset.le_card_sdiff (𝒵.image x) R
  have h5 := Finset.card_image_le (s := 𝒵) (f := x)
  omega

/-- Every set `T` of points with a unique edge contains a clique `R` such that `T \ R` has at most
`|extra F| + |above F \ famM F|` points. -/
theorem exists_clique (hF : DiamondSaturated F) (h0 : ∅ ∉ F) {T : Finset (Fin n)}
    (hT : T ⊆ single F) : ∃ R ⊆ T, Clique F R ∧
      (T \ R).card ≤ (extra F).card + (above F \ famM F).card := by
  classical
  obtain ⟨A, P, -, hA, -, -, hP, hAP⟩ := exists_two_inA hF h0
  have hWP := unc_subset_of_inM hF hP
  obtain ⟨R, hRm⟩ := (T.powerset.filter (Clique F)).exists_maximal
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, Finset.empty_subset _, by simp⟩⟩
  have hR : Clique F R := (Finset.mem_filter.1 hRm.prop).2
  have hRT : R ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 hRm.prop).1
  refine ⟨R, hRT, hR, ?_⟩
  -- every other point `x` is not comparable to some `j ∈ R`, which gives a member `X ∪ {x, j}`
  have key : ∀ x ∈ T \ R, ∃ j ∈ R, ∃ X ∈ F, A ⊆ X ∧ x ∉ X ∧ j ∉ X ∧
      insert x (insert j X) ∈ F ∧ x ∉ lowEnd F j ∧ j ∉ lowEnd F x := fun x hx => by
    obtain ⟨hxs, hxR⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨j, hj, h2, h3⟩ : ∃ j ∈ R, x ∉ lowEnd F j ∧ j ∉ lowEnd F x := by
      by_contra hcon
      push Not at hcon
      have hC : Clique F (insert x R) := by
        refine ⟨Finset.insert_subset (hT hxs) hR.1, fun a ha b hb hab => ?_⟩
        rcases Finset.mem_insert.1 ha with ha' | ha' <;>
          rcases Finset.mem_insert.1 hb with hb' | hb'
        · exact absurd (ha'.trans hb'.symm) hab
        · subst ha'
          by_cases h : a ∈ lowEnd F b
          · exact Or.inl h
          · exact Or.inr (hcon b hb' h)
        · subst hb'
          by_cases h : b ∈ lowEnd F a
          · exact Or.inr h
          · exact Or.inl (hcon a ha' h)
        · exact hR.2 a ha' b hb' hab
      exact hxR (hRm.le_of_ge (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.insert_subset hxs hRT), hC⟩)
        (Finset.subset_insert x R) (Finset.mem_insert_self x R))
    obtain ⟨X, hX, hAX, hxX, hjX, hc⟩ := exists_pair_member hF (one_lowEnd (hT hxs))
      (one_lowEnd (hR.1 hj)) h2 h3 hA hP.1 hAP hWP
    exact ⟨j, hj, X, hX, hAX, hxX, hjX, hc, h2, h3⟩
  have hne : ∀ x ∈ T \ R, ∀ j ∈ R, x ≠ j := fun x hx j hj e =>
    (Finset.mem_sdiff.1 hx).2 (e ▸ hj)
  rcases (T \ R).eq_empty_or_nonempty with hemp | ⟨x₀, -⟩
  · simp [hemp]
  have : Nonempty (Fin n) := ⟨x₀⟩
  choose! j hjR X hX hAX hxX hjX hc hxj hjx using key
  set c : Fin n → Finset (Fin n) := fun x => insert x (insert (j x) (X x)) with hcdef
  have hXc : ∀ x, X x ⊆ c x := fun x =>
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hcard : ∀ x ∈ T \ R, (c x).card = (X x).card + 2 := fun x hx => by
    have : x ∉ insert (j x) (X x) := fun h =>
      (Finset.mem_insert.1 h).elim (hne x hx _ (hjR x hx)) (hxX x hx)
    rw [hcdef]
    simp only
    rw [Finset.card_insert_of_notMem this, Finset.card_insert_of_notMem (hjX x hx)]
  have hinj : ∀ x ∈ T \ R, ∀ y ∈ T \ R, c x = c y → x = y := fun x hx y hy e => by
    have h2 := hcard x hx
    have h3 := hcard y hy
    rw [e] at h2
    have hXY : X x = X y := by
      rcases comparable hF hA.1 (hX x hx) (hX y hy) (hc y hy) (hAX x hx) (hAX y hy)
        ((hXc x).trans e.subset) (hXc y) with h | h
      · exact Finset.eq_of_subset_of_card_le h (by omega)
      · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
    have hyc : y ∈ c x := e ▸ Finset.mem_insert_self y _
    rcases Finset.mem_insert.1 hyc with h | h
    · exact h.symm
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd h (hne y hy _ (hjR x hx))
    · exact absurd (hXY ▸ h) (hxX y hy)
  have hroot : ∀ x ∈ T \ R, Root F (c x) := fun x hx => by
    refine ⟨hc x hx, fun l hl hlc hcl => ?_⟩
    have hox := one_lowEnd (hT (Finset.mem_sdiff.1 hx).1)
    have hoj := one_lowEnd (hR.1 (hjR x hx))
    have hxj' := hne x hx _ (hjR x hx)
    have n1 : x ∉ insert (j x) (X x) := fun h => (Finset.mem_insert.1 h).elim hxj' (hxX x hx)
    have n2 : j x ∉ insert x (X x) := fun h =>
      (Finset.mem_insert.1 h).elim hxj'.symm (hjX x hx)
    have e2 : c x = insert (j x) (insert x (X x)) := Finset.insert_comm _ _ _
    rcases Finset.mem_insert.1 hlc with rfl | h
    · rw [hcdef] at hcl
      simp only at hcl
      rw [Finset.erase_insert n1] at hcl
      exact hjx l hx (hox.2.2.2.2 _ hcl n1 (hc l hx) ▸ Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.1 h with h | h
    · rw [h, e2, Finset.erase_insert n2] at hcl
      exact hxj x hx (hoj.2.2.2.2 _ hcl n2 (e2 ▸ hc x hx) ▸ Finset.mem_insert_self _ _)
    · have hlA := notMem_of_unc hl hA
      rcases comparable hF hA.1 (hX x hx) hcl (hc x hx) (hAX x hx)
        (fun y hy => Finset.mem_erase.2 ⟨fun e => hlA (e ▸ hy), hXc x (hAX x hx hy)⟩) (hXc x)
        (Finset.erase_subset _ _) with h' | h'
      · exact (Finset.mem_erase.1 (h' h)).1 rfl
      · exact hxX x hx (h' (Finset.mem_erase.2
          ⟨fun e => hxX x hx (e ▸ h), Finset.mem_insert_self _ _⟩))
  -- the members `c x` in `extra F`
  have h2 : ((T \ R).filter fun x => c x ∈ extra F).card ≤ (extra F).card :=
    Finset.card_le_card_of_injOn c (fun x hx => (Finset.mem_filter.1 hx).2) fun x hx y hy e =>
      hinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 e
  -- the others lie in different maximal members that contain `unc F`
  have h3 : ((T \ R).filter fun x => c x ∉ extra F).card ≤ (above F \ famM F).card := by
    have hs : ∀ x ∈ (T \ R).filter fun x => c x ∉ extra F,
        single F ⊆ c x ∧ c x ∪ unc F ∈ F := fun x hx => by
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
      by_contra hcon
      exact hx' (mem_extra.2 ⟨mem_roots.2 ⟨fun h => notMem_of_unc
        (mem_single.1 (hT (Finset.mem_sdiff.1 hx).1)).1 (mem_famA.1 h) (Finset.mem_insert_self _ _),
        hroot x hx⟩, hcon⟩)
    have hZ : ∀ x ∈ (T \ R).filter fun x => c x ∉ extra F,
        ∃ Z ∈ above F \ famM F, c x ⊆ Z := fun x hx => by
      obtain ⟨Z, hle, hZ⟩ := F.exists_le_maximal (hs x hx).2
      refine ⟨Z, Finset.mem_sdiff.2 ⟨mem_above.2 ⟨hZ.prop, Finset.subset_union_right.trans hle⟩,
        fun hM => ?_⟩, Finset.subset_union_left.trans hle⟩
      obtain ⟨-, B, -, q, -, r, hr, h⟩ := mem_famM.1 hM
      exact h.2.2.1.2 (hZ.le_of_ge hr h.2.2.1.subset)
    choose! Z hZ hcZ using hZ
    have hle : ∀ x ∈ (T \ R).filter fun x => c x ∉ extra F,
        ∀ y ∈ (T \ R).filter fun x => c x ∉ extra F, c x ⊆ c y → x = y := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.1 hx).1
      have hy' := (Finset.mem_filter.1 hy).1
      have hsx := (hs x hx).1
      have hyx : y ∈ c x := hsx (hT (Finset.mem_sdiff.1 hy').1)
      rcases comparable hF hA.1 (hc x hx') (hX y hy') (hc y hy') ((hAX x hx').trans (hXc x))
        (hAX y hy') hxy (hXc y) with h | h
      · exact absurd (h hyx) (hxX y hy')
      · exact hinj x hx' y hy' (le_antisymm hxy
          (Finset.insert_subset hyx (Finset.insert_subset (hsx (hR.1 (hjR y hy'))) h)))
    refine Finset.card_le_card_of_injOn Z hZ fun x hx y hy e => ?_
    have hx' := (Finset.mem_filter.1 hx).1
    have hy' := (Finset.mem_filter.1 hy).1
    rcases comparable hF hA.1 (hc x hx') (hc y hy')
      (mem_above.1 (Finset.mem_sdiff.1 (hZ y hy)).1).1 ((hAX x hx').trans (hXc x))
      ((hAX y hy').trans (hXc y)) (e ▸ hcZ x hx) (hcZ y hy) with h | h
    · exact hle x hx y hy h
    · exact (hle y hy x hx h).symm
  have h4 := Finset.card_filter_add_card_filter_not (s := T \ R) fun x => c x ∈ extra F
  omega

/-- **The points with a unique edge** are at most `3 |extra F| + |above F \ famM F| + 1`. -/
theorem card_single_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    (single F).card ≤ 3 * (extra F).card + (above F \ famM F).card + 1 := by
  classical
  obtain ⟨R, hRT, hR, h2⟩ := exists_clique hF h0 (subset_refl (single F))
  have h3 := hR.card_le hF h0 h1
  have h4 := Finset.card_sdiff_add_card_eq_card hRT
  omega

theorem card_unc_le_multi {i₀ : Fin n} (hi₀ : i₀ ∈ single F) :
    (unc F).card ≤ (multi F i₀).card + (single F).card := by
  classical
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
  by_cases hxs : (tops F x).card = 1
  · exact Finset.mem_union_right _ (mem_single.2 ⟨hx, hxs⟩)
  · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun e => ?_, hx⟩, hxs⟩)
    exact hxs (e ▸ (mem_single.1 hi₀).2)

/-- The points of `unc F` with two or more edges, except perhaps one, come on top of `n`. -/
theorem exists_card_unc_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hW : (unc F).Nonempty) :
    ∃ m, n + (extra F).card + (above F \ famM F).card + m ≤ F.card ∧
      (unc F).card ≤ m + max 1 (single F).card := by
  classical
  rcases (single F).eq_empty_or_nonempty with hs | ⟨i₀, hi₀⟩
  · obtain ⟨i₀, hi₀⟩ := hW
    refine ⟨_, card_extra hF h0 h1 hi₀, ?_⟩
    have h2 : (unc F).erase i₀ ⊆ multi F i₀ := fun x hx => Finset.mem_filter.2 ⟨hx, fun h => by
      have := mem_single.2 ⟨Finset.mem_of_mem_erase hx, h⟩
      rw [hs] at this
      exact Finset.notMem_empty _ this⟩
    have h2 := Finset.card_le_card h2
    have h3 := Finset.card_erase_add_one hi₀
    omega
  · refine ⟨_, card_extra hF h0 h1 (mem_single.1 hi₀).1, ?_⟩
    have := card_unc_le_multi hi₀
    omega

/-- If an interior family has at most `n + k` members, then at most `3k + 1` points lie in no
minimal member. -/
theorem card_unc_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) {k : ℕ}
    (hk : F.card ≤ n + k) : (unc F).card ≤ 3 * k + 1 := by
  rcases (unc F).eq_empty_or_nonempty with hW | hW
  · simp [hW]
  obtain ⟨m, h2, h3⟩ := exists_card_unc_le hF h0 h1 hW
  have h4 := card_single_le hF h0 h1
  omega

/-- **Interior families.** A diamond-saturated family of subsets of `[n]` that contains neither `∅`
nor `[n]` has at least `9n/8` members. -/
theorem nine_mul_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    9 * n ≤ 8 * F.card := by
  have h2 := three_mul_le hF h0 h1
  have h3 := hF.card_ge_add_two h0 h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ F.card by omega)
  have h4 := card_unc_le hF h0 h1 hk.le
  have h5 := card_unc_le hF.dual (by simpa [mem_dual] using h1) (by simpa [mem_dual] using h0)
    (k := k) (by rw [card_dual]; exact hk.le)
  omega

end DiamondSaturation
