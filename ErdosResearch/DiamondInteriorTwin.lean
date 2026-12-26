module
public import ErdosResearch.DiamondInteriorChain

/-!
# Counting up to twins in an interior diamond-saturated family

`F` is a diamond-saturated family of subsets of `[n]` without `∅` and `[n]`, `W = unc F` are the
points in no minimal member, `W' = unc (dual F)` those in all maximal members, `𝒵` the maximal
members.

By `ErdosResearch.DiamondInteriorHalf` we may assume that a maximal member `T` contains a member of
`ℋ` and not all of `W`. Let `A` be a minimal member below a member of `ℳ`.

* `exists_twins`: `2n ≤ |F| + |𝒵| + t` with `t` twins. The members above `A` pay for `W`
  (`card_le_mass_up`), the members below `T` pay for `W'` (`card_le_mass_low`). The members between
  `A` and `T` form a chain and could pay twice. This happens only for `Twin` members: the step from
  `x` to the next member `c` adds only points of `W ∩ W'`.
* `Child.subset_of_ssubset`, `Child.subset_of_ssubset'`: if `x` is a twin, all members above `x`
  contain `c` and all members below `c` lie in `x`.
* `add_card_maxM_add_le'`: the bound `n + |𝒵| ≤ |F|`, with room for other members.
* `exists_below`: members below `g` that pay for points of `W ∩ W'`.

`ErdosResearch.DiamondInteriorCut` shows that there are few twins.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- All maximal members contain `unc (dual F)`. -/
theorem unc_dual_subset {z : Finset (Fin n)} (hz : z ∈ maxM F) : unc (dual F) ⊆ z := fun x hx => by
  by_contra hxz
  exact notMem_of_unc hx (mem_maxM_iff.1 hz) (Finset.mem_compl.2 hxz)

theorem disjoint_unc {A V : Finset (Fin n)} (hA : InA F A) (hV : V ⊆ unc F) : Disjoint V A :=
  Finset.disjoint_left.2 fun _ hx hxA => notMem_of_unc (hV hx) hA hxA

/-- If the step from `x` to `c` adds points of `unc (dual F)`, all members above `x` contain `c`. -/
theorem Child.subset_of_ssubset (hF : DiamondSaturated F) {x c p : Finset (Fin n)} (hx : x ∈ F)
    (hc : Child F x c) (hcx : c \ x ⊆ unc (dual F)) (hp : p ∈ F) (hxp : x ⊂ p) : c ⊆ p := by
  obtain ⟨z, hz, hpz⟩ := exists_maxM hp
  have hcz : c ⊆ z := fun y hy => by
    by_cases hyx : y ∈ x
    · exact hpz (hxp.subset hyx)
    · exact unc_dual_subset hz (hcx (Finset.mem_sdiff.2 ⟨hy, hyx⟩))
  rcases comparable hF hx hc.1 hp (mem_maxM.1 hz).1 hc.2.1.subset hxp.subset hcz hpz with h | h
  · exact h
  · by_contra hcon
    exact hc.2.2 p hp hxp (lt_of_le_of_ne h fun e => hcon (e ▸ subset_rfl))

/-- If the step from `x` to `c` adds points of `unc F`, all members below `c` lie in `x`. -/
theorem Child.subset_of_ssubset' (hF : DiamondSaturated F) {x c p : Finset (Fin n)} (hx : x ∈ F)
    (hc : Child F x c) (hcx : c \ x ⊆ unc F) (hp : p ∈ F) (hpc : p ⊂ c) : p ⊆ x := by
  obtain ⟨B, hB, hBp⟩ := exists_inA hp
  have hBx : B ⊆ x := fun y hy => by
    by_contra hyx
    exact notMem_of_unc (hcx (Finset.mem_sdiff.2 ⟨hpc.subset (hBp hy), hyx⟩)) hB hy
  rcases comparable hF hB.1 hp hx hc.1 hBp hBx hpc.subset hc.2.1.subset with h | h
  · exact h
  · by_contra hcon
    exact hc.2.2 p hp (lt_of_le_of_ne h fun e => hcon (e ▸ subset_rfl)) hpc

open Classical in
/-- The weights for the tree below `T`, for the complements. -/
noncomputable def wtLow (F : Finset (Finset (Fin n))) (A T y : Finset (Fin n)) : ℕ :=
  if Down F A T y then 1 else 0

theorem card_le_mass_low (hF : DiamondSaturated F) {A T : Finset (Fin n)}
    (y : Finset (Fin n)) : ∀ V z : Finset (Fin n), y ∈ dual F → z ∈ dual F → y ⊆ z → V ⊆ z →
      V ⊆ unc (dual F) → Disjoint V y → V.card ≤ mass (dual F) (wtLow F A T) y := by
  classical
  induction y using WellFoundedGT.induction with
  | ind y ih =>
  intro V z hy hz hyz hVz hVW hVy
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp
  obtain ⟨g, S, ψ, hg, hgz, hSV, hS1, hSg, hψ⟩ := exists_assign hF.dual hy hz hyz hVz hVW hVy hV
  have hcardS := Finset.card_sdiff_add_card_eq_card hSV
  obtain ⟨v, hv⟩ := hV
  have hvy := Finset.disjoint_left.1 hVy hv
  have hWy : ¬ unc (dual F) ⊆ y := fun h => hvy (h (hVW hv))
  have hym : y ∉ maxM (dual F) := fun h => hvy ((mem_maxM.1 h).2 z hz hyz ▸ hVz hv)
  have hV₀W : V \ S ⊆ unc (dual F) := Finset.sdiff_subset.trans hVW
  set 𝒞 := insert g ((V \ S).image ψ) with h𝒞
  have hψ𝒞 : ∀ u ∈ V \ S, ψ u ∈ 𝒞 := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hu)
  have hchild : ∀ c ∈ 𝒞, Child (dual F) y c := fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hg
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      exact (hψ u hu).1
  have a := card_le_sum_mass (wtLow F A T) (fun _ => 0) hV₀W hψ𝒞 hψ hchild
    fun c hc V' z' h1 h2 h3 h4 h5 => ih c (hchild c hc).2.1 V' z' (hchild c hc).1 h1 h2 h3 h4 h5
  rw [Finset.sum_const_zero] at a
  by_cases hTop : Top F A T yᶜ
  · have b := sum_mass_le hF.dual (wtLow F A T) hy hchild (R := ∅) (by simp)
    rw [Finset.sum_empty] at b
    suffices S.card = 0 by omega
    rw [Finset.card_eq_zero]
    by_contra hS
    -- the only member below `yᶜ` is the lower end of the step
    obtain ⟨x₀, hx₀, -, -, hc, -, hxW, hxW'⟩ := hTop
    have hgW : g \ y ⊆ unc (dual F) := (hSg (Finset.nonempty_iff_ne_empty.2 hS)).trans hVW
    have hgF : gᶜ ∈ F := mem_dual.1 hg.1
    have hgy : gᶜ ⊂ yᶜ := compl_lt_compl_iff_lt.2 hg.2.1
    have h1 := hc.subset_of_ssubset' hF hx₀ hxW hgF hgy
    refine hxW' fun p hp => hgW ?_
    obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hp
    refine Finset.mem_sdiff.2 ⟨?_, Finset.mem_compl.1 h2⟩
    by_contra hpg
    exact h3 (h1 (Finset.mem_compl.2 hpg))
  · have hp : 1 ≤ wtLow F A T y := by
      have : Down F A T y := ⟨hWy, hym, hTop⟩
      simp [wtLow, this]
    have b := sum_mass_le hF.dual (wtLow F A T) hy hchild (R := {y}) fun x hx => by
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨hy, subset_rfl, fun c hc h' => not_le_of_gt (hchild c hc).2.1 h'⟩
    rw [Finset.sum_singleton] at b
    omega

/-- The bound for the number of maximal members, with room for other members `𝒢`. -/
theorem add_card_maxM_add_le' (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {A : Finset (Fin n)} (hA : InA F A)
    (hW : 0 < (unc F).card) {e : ℕ} (he : (unc F).card + e ≤ (nodes F A (unc F)).card)
    {𝒢 : Finset (Finset (Fin n))}
    (h𝒢 : ∀ x ∈ 𝒢, x ∈ F ∧ x ∉ famA F ∧ x ∉ famM F ∧ x ∉ maxM F ∧ ¬ A ⊆ x) :
    n + (maxM F).card + e + 𝒢.card ≤ F.card := by
  classical
  have h2 := card_lower' hF h0
  have hd1 : Disjoint (famA F ∪ famM F) (maxM F) := Finset.disjoint_left.2 fun p hp hp' =>
    (Finset.mem_union.1 hp).elim (notMem_of_maxM hiso hp').2.1 (notMem_of_maxM hiso hp').2.2
  have hd3 : Disjoint 𝒢 ((nodes F A (unc F)).erase A) := Finset.disjoint_left.2 fun p hp hp' =>
    (h𝒢 p hp).2.2.2.2 (mem_nodes.1 (Finset.mem_of_mem_erase hp')).2.1
  have hd2 : Disjoint ((famA F ∪ famM F) ∪ maxM F) (𝒢 ∪ (nodes F A (unc F)).erase A) := by
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    rcases Finset.mem_union.1 hp' with hp' | hp'
    · obtain ⟨-, a1, a2, a3, -⟩ := h𝒢 p hp'
      rcases Finset.mem_union.1 hp with hp | hp
      · exact (Finset.mem_union.1 hp).elim a1 a2
      · exact a3 hp
    · obtain ⟨hpA, hp'⟩ := Finset.mem_erase.1 hp'
      obtain ⟨-, hAp, hWp, hpm⟩ := mem_nodes.1 hp'
      rcases Finset.mem_union.1 hp with hp | hp
      · rcases Finset.mem_union.1 hp with hp | hp
        · exact hpA ((mem_famA.1 hp).2 A hA.1 hAp).symm
        · exact hWp (unc_subset_of_inM hF (mem_famM.1 hp))
      · exact hpm hp
  have h3 : ((famA F ∪ famM F) ∪ maxM F) ∪ (𝒢 ∪ (nodes F A (unc F)).erase A) ⊆ F := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (fun p hp => (mem_famA.1 hp).1) fun p hp => (mem_famM.1 hp).1)
      fun p hp => (mem_maxM.1 hp).1) (Finset.union_subset (fun p hp => (h𝒢 p hp).1)
        fun p hp => (mem_nodes.1 (Finset.mem_of_mem_erase hp)).1)
  have h3 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd3] at h3
  have h4 := Finset.pred_card_le_card_erase (s := nodes F A (unc F)) (a := A)
  omega

/-- Members below `g` that contain points of `V`, are not minimal and not in `ℳ`. -/
theorem exists_below (hF : DiamondSaturated F) {g V : Finset (Fin n)} (hg : g ∈ F) (hVg : V ⊆ g)
    (hVW : V ⊆ unc F) (hVW' : V ⊆ unc (dual F)) :
    ∃ ℰ : Finset (Finset (Fin n)), V.card ≤ ℰ.card + 1 ∧
      ∀ p ∈ ℰ, p ∈ F ∧ p ∉ famA F ∧ p ∉ famM F ∧ p ∉ maxM F ∧ p ⊂ g ∧ ¬ Disjoint V p := by
  classical
  obtain ⟨P, hPg, hP⟩ := (F.filter fun P => P ⊆ g ∧ (P = g ∨ P ∈ famM F)).exists_le_minimal
    (Finset.mem_filter.2 ⟨hg, subset_rfl, Or.inl rfl⟩)
  obtain ⟨hPF, -, hP'⟩ := Finset.mem_filter.1 hP.prop
  have hVP : V ⊆ P := by
    rcases hP' with rfl | h
    · exact hVg
    · exact hVW.trans (unc_subset_of_inM hF (mem_famM.1 h))
  obtain ⟨B, hB, hBP⟩ := exists_inA hPF
  have h1 := card_le_card_nodes hF.dual Pᶜ V Bᶜ (compl_mem_dual.2 hPF) (compl_mem_dual.2 hB.1)
    (compl_le_compl hBP) (fun x hx => Finset.mem_compl.2 fun hxB =>
      notMem_of_unc (hVW hx) hB hxB) hVW'
    (Finset.disjoint_left.2 fun x hx hx' => Finset.mem_compl.1 hx' (hVP hx))
  refine ⟨(dual (nodes (dual F) Pᶜ V)).erase P, ?_, fun p hp => ?_⟩
  · have := Finset.pred_card_le_card_erase (s := dual (nodes (dual F) Pᶜ V)) (a := P)
    rw [card_dual] at this
    omega
  obtain ⟨hpP, hp⟩ := Finset.mem_erase.1 hp
  obtain ⟨a1, a2, a3, a4⟩ := mem_nodes.1 (mem_dual.1 hp)
  have hpF : p ∈ F := compl_mem_dual.1 a1
  have hlt : p ⊂ P := lt_of_le_of_ne (compl_le_compl_iff_le.1 a2) hpP
  have hpg : p ⊂ g := lt_of_lt_of_le hlt hPg
  refine ⟨hpF, fun h => a4 (mem_maxM_iff.2 ?_), fun h => ?_, fun h => ?_, hpg, fun h => ?_⟩
  · rw [dual_dual, compl_compl]
    exact mem_famA.1 h
  · exact not_le_of_gt hlt (hP.le_of_le
      (Finset.mem_filter.2 ⟨hpF, hpg.subset, Or.inr h⟩) hlt.subset)
  · exact hpg.ne' ((mem_maxM.1 h).2 g hg hpg.subset)
  · exact a3 fun x hx => Finset.mem_compl.2 (Finset.disjoint_left.1 h hx)

open Classical in
/-- The members that count in `nodes F f (unc F)`. -/
noncomputable def wtNode (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) : ℕ :=
  if ¬ unc F ⊆ x ∧ x ∉ maxM F then 1 else 0

theorem mass_wtNode (f : Finset (Fin n)) : mass F (wtNode F) f = (nodes F f (unc F)).card := by
  classical
  unfold mass wtNode
  rw [← Finset.card_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_nodes]
  tauto

/-- The members between `A` and `T` with a step inside `unc F ∩ unc (dual F)`. -/
def Twin (F : Finset (Finset (Fin n))) (A T x : Finset (Fin n)) : Prop :=
  x ∈ F ∧ A ⊆ x ∧ ∃ c, Child F x c ∧ c ⊆ T ∧ c \ x ⊆ unc F ∧ c \ x ⊆ unc (dual F)

/-- **The chain case**: `A` lies in `T`, `T` contains a member of `ℋ` and not `unc F`. Only the
twins between `A` and `T` are lost. -/
theorem exists_twins (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ)
    {A P T q : Finset (Fin n)} (hA : InA F A) (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P)
    (hT : T ∈ maxM F) (hq : InM (dual F) qᶜ) (hqT : q ⊆ T) (hWT : ¬ unc F ⊆ T)
    (hW' : 0 < (unc (dual F)).card) :
    ∃ 𝒳 : Finset (Finset (Fin n)), (∀ x ∈ 𝒳, Twin F A T x) ∧
      2 * n ≤ F.card + (maxM F).card + 𝒳.card := by
  classical
  have hTF := (mem_maxM.1 hT).1
  have hTA : InA (dual F) Tᶜ := mem_maxM_iff.1 hT
  have hW : 0 < (unc F).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun e =>
    hWT (e ▸ Finset.empty_subset T))
  have up := (card_le_mass_up hF hT A (unc F) P hA.1 subset_rfl hP hAP hWP subset_rfl
    (disjoint_unc hA subset_rfl)).1
  have down := card_le_mass_low (A := A) (T := T) hF Tᶜ (unc (dual F)) qᶜ hTA.1 hq.1
    (compl_le_compl hqT) (unc_subset_of_inM hF.dual hq) subset_rfl (disjoint_unc hTA subset_rfl)
  unfold mass wtUp at up
  unfold mass wtLow at down
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
    ← Finset.card_filter] at up
  rw [← Finset.card_filter] at down
  set S1 := (F.filter fun x => A ⊆ x).filter fun x => Up F T x with hS1
  set S2 := (F.filter fun x => A ⊆ x).filter fun x => x ∈ maxM F with hS2
  set S3 := (F.filter fun x => A ⊆ x).filter fun x => Step F A T x with hS3
  set R1 := ((dual F).filter fun y => Tᶜ ⊆ y).filter fun y => Down F A T y with hR1
  set B := (dual F).filter fun y => Tᶜ ⊆ y ∧ ¬ unc (dual F) ⊆ y ∧ y ∉ maxM (dual F) with hB
  refine ⟨S3.filter fun x => Twin F A T x, fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
  have e1 : S2.card ≤ (maxM F).card :=
    Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have e2 : R1.card + (B.filter fun y => Top F A T yᶜ).card ≤ B.card := by
    rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := B) fun y => Top F A T yᶜ]
    refine Nat.add_le_add_left (Finset.card_le_card fun y hy => ?_) _
    obtain ⟨hy, h2, h3, h4⟩ := Finset.mem_filter.1 hy
    obtain ⟨hy, h5⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hy, h5, h2, h3⟩, h4⟩
  have e3 : S3.card ≤ (S3.filter fun x => Twin F A T x).card +
      (B.filter fun y => Top F A T yᶜ).card := by
    rw [← card_dual (B.filter fun y => Top F A T yᶜ),
      ← Finset.card_filter_add_card_filter_not (s := S3) fun x => Twin F A T x]
    refine Nat.add_le_add_left ?_ _
    have h : ∀ x ∈ S3.filter (fun x => ¬ Twin F A T x), ∃ c, Child F x c ∧ c ⊆ T ∧
        c \ x ⊆ unc F := fun x hx => by
      obtain ⟨-, -, -, h⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
      exact h
    choose! γ hγ hγT hγW using h
    refine Finset.card_le_card_of_injOn γ (fun x hx => ?_) fun x hx x' hx' e => ?_
    · have hx := Finset.mem_coe.1 hx
      have hγ := hγ x hx
      have hγT := hγT x hx
      have hγW := hγW x hx
      obtain ⟨hx, hxn⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxF, hAx, hxW, -⟩ := (Finset.mem_filter.1 hx).2
      have hγW' : ¬ γ x \ x ⊆ unc (dual F) := fun h => hxn ⟨hxF, hAx, _, hγ, hγT, hγW, h⟩
      refine Finset.mem_coe.2 (mem_dual.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨compl_mem_dual.2 hγ.1, compl_le_compl hγT, fun hcon => hxW ?_, fun hcon => ?_⟩, ?_⟩))
      · exact Finset.disjoint_left.2 fun p hp hp' =>
          Finset.mem_compl.1 (hcon hp') (hγ.2.1.subset hp)
      · have := mem_maxM_iff.1 hcon
        rw [dual_dual, compl_compl] at this
        exact hγ.2.1.ne (this.2 x hxF hγ.2.1.subset)
      · rw [compl_compl]
        exact ⟨x, hxF, hAx, hxW, hγ, hγT, hγW, hγW'⟩
    · have hx := Finset.mem_coe.1 hx
      have hx' := Finset.mem_coe.1 hx'
      have hxF : x ∈ F := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1
      have hxF' : x' ∈ F :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx').1).1).1
      exact le_antisymm
        ((hγ x' hx').subset_of_ssubset' hF hxF' (hγW x' hx') hxF (e ▸ (hγ x hx).2.1))
        ((hγ x hx).subset_of_ssubset' hF hxF (hγW x hx) hxF' (e.symm ▸ (hγ x' hx').2.1))
  have e5 := count_two hF h0 h1 hiso hdis (𝒩 := S1.erase A) (𝒩' := B.erase Tᶜ)
    (fun x hx => (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1).1)
    (fun x hx => (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).1)
    (fun x hx => by
      obtain ⟨hxA, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨hx, h2, h3, h4, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, h5⟩ := Finset.mem_filter.1 hx
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_union.1 h with h | h
        · exact hxA ((mem_famA.1 h).2 A hA.1 h5).symm
        · exact h2 (unc_subset_of_inM hF (mem_famM.1 h))
      · rcases Finset.mem_union.1 h with h | h
        · exact h3 (mem_maxM_iff.2 (mem_famA.1 h))
        · exact h4 (mem_famM.1 h))
    (fun y hy => by
      obtain ⟨hyT, hy⟩ := Finset.mem_erase.1 hy
      obtain ⟨hy, h2, h3, h4⟩ := Finset.mem_filter.1 hy
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_union.1 h with h | h
        · exact hyT ((mem_famA.1 h).2 Tᶜ hTA.1 h2).symm
        · exact h3 (unc_subset_of_inM hF.dual (mem_famM.1 h))
      · rcases Finset.mem_union.1 h with h | h
        · exact h4 (mem_maxM_iff.2 (mem_famA.1 h))
        · rw [dual_dual] at h
          refine hWT ((unc_subset_of_inM hF (mem_famM.1 h)).trans ?_)
          simpa using compl_le_compl h2)
    (fun x hx hx' => by
      obtain ⟨-, -, -, h4⟩ := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hx)).2
      obtain ⟨-, h2, h3, -⟩ := Finset.mem_filter.1 (Finset.mem_of_mem_erase hx')
      exact h3 fun p hp => Finset.mem_compl.2 fun hpx =>
        Finset.disjoint_left.1 (h4 (compl_le_compl_iff_le.1 h2)) hpx hp)
  have e6 := Finset.pred_card_le_card_erase (s := S1) (a := A)
  have e7 := Finset.pred_card_le_card_erase (s := B) (a := Tᶜ)
  rw [max_eq_right hW, max_eq_right hW'] at e5
  omega

end DiamondSaturation
