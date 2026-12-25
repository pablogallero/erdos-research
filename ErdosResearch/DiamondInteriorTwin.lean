module
public import ErdosResearch.DiamondInteriorChain
public import ErdosResearch.DiamondInteriorTrunk

/-!
# An interior diamond-saturated family has at least `(7n - 4)/5` members

`F` is a diamond-saturated family of subsets of `[n]` without `∅` and `[n]`, `W = unc F` are the
points in no minimal member, `W' = unc (dual F)` those in all maximal members, `𝒵` the maximal
members.

* `seven_mul_le`: `5|F| + 4 ≥ 7n`.
* `three_mul_le_add_inter`: `2|F| + 1 + |W ∩ W'| ≥ 3n`.

By `ErdosResearch.DiamondInteriorHalf` we may assume that a maximal member `T` contains a member of
`ℋ` and not all of `W`. Let `A` be a minimal member below a member of `ℳ`.

**Count.** The members above `A` pay for `W` (`card_le_mass_up`), the members below `T` pay for `W'`
(`card_le_mass_low`). The members between `A` and `T` form a chain and could pay twice. This happens
only for `Twin` members: the step from `x` to the next member `c` adds only points of `W ∩ W'`. With
`t` twins, `2n ≤ |F| + |𝒵| + t` (`exists_twins`).

**Twins.** If `x` is a twin, all members above `x` contain `c` and all members below `c` lie in `x`
(`Child.subset_of_ssubset`, `Child.subset_of_ssubset'`). At most one twin lies in the trunk. The
twins that do not lie in all maximal members come on top of `n + |𝒵|`
(`card_add_le_of_not_subset`), and so do those that lie in all maximal members and miss a point of
some minimal member (`card_add_le_of_not_subset'`). So `t ≤ 2(|F| - n - |𝒵|) + 3`
(`card_twin_le`). Finally `t ≤ |W ∩ W'| ≤ |F| - n + 1` (`add_card_inter_le`).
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

theorem card_le_mass_node (hF : DiamondSaturated F) {f V z : Finset (Fin n)} (hf : f ∈ F)
    (hz : z ∈ F) (hfz : f ⊆ z) (hVz : V ⊆ z) (hVW : V ⊆ unc F) (hVf : Disjoint V f) :
    V.card ≤ mass F (wtNode F) f := by
  classical
  rw [mass_wtNode]
  refine (card_le_card_nodes hF f V z hf hz hfz hVz hVW hVf).trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨a1, a2, a3, a4⟩ := mem_nodes.1 hp
  exact mem_nodes.2 ⟨a1, a2, fun h => a3 (hVW.trans h), a4⟩

/-- Two next members of `f` that both miss `U` pay for `U` twice. -/
theorem card_add_le_mass_node (hF : DiamondSaturated F) {f g g' U V z : Finset (Fin n)}
    (hf : f ∈ F) (hg : Child F f g) (hg' : Child F f g') (hne : g ≠ g') (hUW : U ⊆ unc F)
    (hUW' : U ⊆ unc (dual F)) (hUg : Disjoint U g) (hUg' : Disjoint U g') (hz : z ∈ F)
    (hfz : f ⊆ z) (hVz : V ⊆ z) (hVW : V ⊆ unc F) (hVf : Disjoint V f) :
    V.card + U.card ≤ mass F (wtNode F) f := by
  classical
  rcases U.eq_empty_or_nonempty with hU | hU
  · rw [hU, Finset.card_empty, Nat.add_zero]
    exact card_le_mass_node hF hf hz hfz hVz hVW hVf
  -- `U ⊆ V` without loss of generality
  obtain ⟨m, hm, hzm⟩ := exists_maxM hz
  suffices (V ∪ U).card + U.card ≤ mass F (wtNode F) f from
    (Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _).trans this
  have hUf : Disjoint U f := Finset.disjoint_of_subset_right hg.2.1.subset hUg
  have hVm : V ∪ U ⊆ m := Finset.union_subset (hVz.trans hzm) (hUW'.trans (unc_dual_subset hm))
  have hVW : V ∪ U ⊆ unc F := Finset.union_subset hVW hUW
  have hVf : Disjoint (V ∪ U) f := Finset.disjoint_union_left.2 ⟨hVf, hUf⟩
  have hUV : U ⊆ V ∪ U := Finset.subset_union_right
  have hmF := (mem_maxM.1 hm).1
  have hfm := hfz.trans hzm
  generalize V ∪ U = V at *
  obtain ⟨g₁, S, ψ, hg₁, -, hSV, hS1, -, hψ⟩ := exists_assign hF hf hmF hfm hVm hVW hVf
    (hU.mono hUV)
  have hcardS := Finset.card_sdiff_add_card_eq_card hSV
  obtain ⟨u, hu⟩ := hU
  have hWf : ¬ unc F ⊆ f := fun h => Finset.disjoint_left.1 hUf hu (h (hUW hu))
  have hfx : f ∉ maxM F := fun h => hg.2.1.ne ((mem_maxM.1 h).2 g hg.1 hg.2.1.subset).symm
  set 𝒞 : Finset (Finset (Fin n)) := {g, g'} ∪ (V \ S).image ψ with h𝒞
  have hchild : ∀ c ∈ 𝒞, Child F f c := fun c hc => by
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hg
      · exact Finset.mem_singleton.1 hc ▸ hg'
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      exact (hψ u hu).1
  have b := sum_mass_le hF (wtNode F) hf hchild (R := {f}) fun x hx => by
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hf, subset_rfl, fun c hc h' => not_le_of_gt (hchild c hc).2.1 h'⟩
  have hwf : wtNode F f = 1 := by simp [wtNode, hWf, hfx]
  rw [Finset.sum_singleton, hwf] at b
  set fib : Finset (Fin n) → Finset (Fin n) := fun c => (V \ S).filter fun v => ψ v = c with hfib
  have hsum : (V \ S).card = ∑ c ∈ 𝒞, (fib c).card :=
    Finset.card_eq_sum_card_fiberwise fun v hv =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem ψ hv)
  have hfibm : ∀ c, Child F f c → ∃ z ∈ maxM F, c ⊆ z ∧ fib c ⊆ z := fun c hc => by
    rcases (fib c).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · obtain ⟨z, hz, h'⟩ := exists_maxM hc.1
      exact ⟨z, hz, h', by simp [h]⟩
    · obtain ⟨hvV, rfl⟩ := Finset.mem_filter.1 hv
      obtain ⟨-, -, z', hz', h1, h2⟩ := hψ v hvV
      obtain ⟨z, hz, h⟩ := exists_maxM hz'
      exact ⟨z, hz, h1.trans h, fun w hw => h (h2 w (Finset.mem_filter.1 hw).1
        (Finset.mem_filter.1 hw).2)⟩
  have hfibW : ∀ c, fib c ⊆ unc F := fun c =>
    (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hVW)
  have hfibd : ∀ c, Disjoint (fib c) c := fun c => Finset.disjoint_left.2 fun v hv hvc => by
    obtain ⟨hvV, rfl⟩ := Finset.mem_filter.1 hv
    exact (hψ v hvV).2.1 hvc
  have hterm : ∀ c ∈ 𝒞, (fib c).card + (if c = g ∨ c = g' then (U \ fib c).card else 0) ≤
      mass F (wtNode F) c := fun c hc => by
    obtain ⟨z, hz, hcz, hz'⟩ := hfibm c (hchild c hc)
    by_cases h : c = g ∨ c = g'
    · rw [ite_eq_left h]
      have hUc : Disjoint U c := by
        rcases h with rfl | rfl
        · exact hUg
        · exact hUg'
      have h2 : (fib c).card + (U \ fib c).card = (fib c ∪ U).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      rw [h2]
      exact card_le_mass_node hF (hchild c hc).1 (mem_maxM.1 hz).1 hcz
        (Finset.union_subset hz' (hUW'.trans (unc_dual_subset hz)))
        (Finset.union_subset (hfibW c) hUW) (Finset.disjoint_union_left.2 ⟨hfibd c, hUc⟩)
    · rw [ite_eq_right h, Nat.add_zero]
      exact card_le_mass_node hF (hchild c hc).1 (mem_maxM.1 hz).1 hcz hz' (hfibW c) (hfibd c)
  have hsum2 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← hsum] at hsum2
  have h3 : U.card ≤ ∑ c ∈ 𝒞, (if c = g ∨ c = g' then (U \ fib c).card else 0) := by
    have h4 : ∑ c ∈ ({g, g'} : Finset (Finset (Fin n))),
        (if c = g ∨ c = g' then (U \ fib c).card else 0) ≤
          ∑ c ∈ 𝒞, (if c = g ∨ c = g' then (U \ fib c).card else 0) :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    rw [Finset.sum_pair hne] at h4
    simp only [true_or, or_true, ite_true] at h4
    have h5 : U ⊆ (U \ fib g) ∪ (U \ fib g') := fun x hx => by
      by_cases hxg : x ∈ fib g
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, fun h => hne ?_⟩)
        exact (Finset.mem_filter.1 hxg).2.symm.trans (Finset.mem_filter.1 h).2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxg⟩)
    have h6 := (Finset.card_le_card h5).trans (Finset.card_union_le _ _)
    omega
  omega

/-- The same gain, seen from a member below `f₀`. -/
theorem card_add_le_mass_node_of_subset (hF : DiamondSaturated F) {f₀ g g' U : Finset (Fin n)}
    (hf₀ : f₀ ∈ F) (hg : Child F f₀ g) (hg' : Child F f₀ g') (hne : g ≠ g') (hUW : U ⊆ unc F)
    (hUW' : U ⊆ unc (dual F)) (hUg : Disjoint U g) (hUg' : Disjoint U g') (f : Finset (Fin n)) :
    ∀ V z : Finset (Fin n), f ∈ F → f ⊆ f₀ → z ∈ F → f ⊆ z → V ⊆ z → V ⊆ unc F →
      Disjoint V f → V.card + U.card ≤ mass F (wtNode F) f := by
  classical
  induction f using WellFoundedGT.induction with
  | ind f ih =>
  intro V z hf hff hz hfz hVz hVW hVf
  rcases eq_or_ne f f₀ with rfl | hne'
  · exact card_add_le_mass_node hF hf hg hg' hne hUW hUW' hUg hUg' hz hfz hVz hVW hVf
  obtain ⟨f₁, hf₁, hff₁, hf₁f, hno⟩ := exists_child hf₀ (lt_of_le_of_ne hff hne')
  have hc₁ : Child F f f₁ := ⟨hf₁, hff₁, hno⟩
  rcases V.eq_empty_or_nonempty with rfl | hV
  · refine (ih f₁ hff₁ ∅ f₁ hf₁ hf₁f hf₁ subset_rfl (by simp) (by simp) (by simp)).trans ?_
    unfold mass
    exact Finset.sum_le_sum_of_subset fun x hx => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hx).1, hff₁.subset.trans (Finset.mem_filter.1 hx).2⟩
  obtain ⟨g₁, S, ψ, hg₁, -, hSV, hS1, -, hψ⟩ := exists_assign hF hf hz hfz hVz hVW hVf hV
  have hcardS := Finset.card_sdiff_add_card_eq_card hSV
  obtain ⟨v, hv⟩ := hV
  have hvf := Finset.disjoint_left.1 hVf hv
  have hWf : ¬ unc F ⊆ f := fun h => hvf (h (hVW hv))
  have hfx : f ∉ maxM F := fun h => hff₁.ne ((mem_maxM.1 h).2 f₁ hf₁ hff₁.subset).symm
  set 𝒞 := insert f₁ ((V \ S).image ψ) with h𝒞
  have hchild : ∀ c ∈ 𝒞, Child F f c := fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hc₁
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      exact (hψ u hu).1
  have a := card_le_sum_mass (𝒞 := 𝒞) (wtNode F) (fun c => if c = f₁ then U.card else 0)
    (Finset.sdiff_subset.trans hVW) (fun u hu =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hu)) hψ hchild
    fun c hc V' z' h1 h2 h3 h4 h5 => by
      by_cases hcg : c = f₁
      · subst hcg
        simpa using ih c hff₁ V' z' hf₁ hf₁f h1 h2 h3 h4 h5
      · simpa [hcg] using card_le_mass_node hF (hchild c hc).1 h1 h2 h3 h4 h5
  have b := sum_mass_le hF (wtNode F) hf hchild (R := {f}) fun x hx => by
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hf, subset_rfl, fun c hc h' => not_le_of_gt (hchild c hc).2.1 h'⟩
  have hwf : wtNode F f = 1 := by simp [wtNode, hWf, hfx]
  rw [Finset.sum_singleton, hwf] at b
  rw [Finset.sum_ite_eq' 𝒞 f₁, ite_eq_left (Finset.mem_insert_self _ _)] at a
  omega

/-- Points of `unc F ∩ unc (dual F)` outside a member `x₀ ⊇ A` that does not lie in all maximal
members come on top of `n + |𝒵|`. -/
theorem card_add_le_of_not_subset (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {A P x₀ z J : Finset (Fin n)} (hA : InA F A)
    (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P) (hW : 0 < (unc F).card) (hx₀ : x₀ ∈ F)
    (hAx : A ⊆ x₀) (hz : z ∈ maxM F) (hxz : ¬ x₀ ⊆ z) (hJW : J ⊆ unc F)
    (hJW' : J ⊆ unc (dual F)) (hJx : Disjoint J x₀) :
    n + (maxM F).card + J.card ≤ F.card + 1 := by
  classical
  have hzF := (mem_maxM.1 hz).1
  have hWA := disjoint_unc hA (subset_refl (unc F))
  have hJz : J ⊆ z := hJW'.trans (unc_dual_subset hz)
  by_cases hAz : A ⊆ z
  swap
  · obtain ⟨ℰ, h, hℰ⟩ := exists_below hF hzF hJz hJW hJW'
    have := add_card_maxM_add_le' hF h0 hiso hA hW (e := 0)
      (card_le_card_nodes hF A (unc F) P hA.1 hP hAP hWP subset_rfl hWA) (𝒢 := ℰ) fun p hp => by
        obtain ⟨a1, a2, a3, a4, a5, -⟩ := hℰ p hp
        exact ⟨a1, a2, a3, a4, fun h => hAz (h.trans a5.subset)⟩
    omega
  -- the last member below `x₀` and `z`
  obtain ⟨f₀, -, hf₀⟩ := (F.filter fun f => A ⊆ f ∧ f ⊆ z ∧ f ⊆ x₀).exists_le_maximal
    (Finset.mem_filter.2 ⟨hA.1, subset_rfl, hAz, hAx⟩)
  obtain ⟨hf₀F, hAf, hfz, hfx⟩ := Finset.mem_filter.1 hf₀.prop
  have hlt : f₀ ⊂ x₀ := lt_of_le_of_ne hfx fun e => hxz (e ▸ hfz)
  have hlt' : f₀ ⊂ z := lt_of_le_of_ne hfz fun e =>
    hxz ((mem_maxM.1 hz).2 x₀ hx₀ (e ▸ hfx)).subset
  obtain ⟨g, hg, hfg, hgx, hgn⟩ := exists_child hx₀ hlt
  obtain ⟨g', hg', hfg', hgz, hgn'⟩ := exists_child hzF hlt'
  have hne : g ≠ g' := fun e => not_le_of_gt hfg (hf₀.le_of_ge
    (Finset.mem_filter.2 ⟨hg, hAf.trans hfg.subset, e ▸ hgz, hgx⟩) hfg.subset)
  have h1 := card_add_le_mass_node_of_subset hF hf₀F ⟨hg, hfg, hgn⟩ ⟨hg', hfg', hgn'⟩ hne
    (U := J \ g') (Finset.sdiff_subset.trans hJW) (Finset.sdiff_subset.trans hJW')
    (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hgx hJx))
    Finset.sdiff_disjoint A (unc F) P hA.1 hAf hP hAP hWP subset_rfl hWA
  rw [mass_wtNode] at h1
  obtain ⟨ℰ, h, hℰ⟩ := exists_below hF hg' (V := J ∩ g') Finset.inter_subset_right
    (Finset.inter_subset_left.trans hJW) (Finset.inter_subset_left.trans hJW')
  have := add_card_maxM_add_le' hF h0 hiso hA hW h1 (𝒢 := ℰ) fun p hp => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hℰ p hp
    refine ⟨a1, a2, a3, a4, fun h => a6 ?_⟩
    have hpf : p ⊆ f₀ := by
      rcases comparable hF hA.1 a1 hf₀F hg' h hAf a5.subset hfg'.subset with h' | h'
      · exact h'
      · by_contra hcon
        exact hgn' p a1 (lt_of_le_of_ne h' fun e => hcon (e ▸ subset_rfl)) a5
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right (hpf.trans hfx) hJx)
  have h5 := Finset.card_sdiff_add_card_inter J g'
  omega

/-- The same for points of steps below a member `x` that lies in all maximal members and does not
contain some minimal member `A'`. -/
theorem card_add_le_of_not_subset' (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {A A' P x J : Finset (Fin n)} (hA : InA F A)
    (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P) (hW : 0 < (unc F).card) (hx : x ∈ F)
    (hAx : A ⊆ x) (hA' : InA F A') (hAx' : ¬ A' ⊆ x) (hall : ∀ z ∈ maxM F, x ⊆ z)
    (hJW : J ⊆ unc F) (hJW' : J ⊆ unc (dual F))
    (hJ : ∀ j ∈ J, ∃ y ∈ F, ∃ c, Child F y c ∧ c \ y ⊆ unc (dual F) ∧ j ∈ c ∧ y ⊆ x) :
    n + (maxM F).card + J.card ≤ F.card + 1 := by
  classical
  have hWA := disjoint_unc hA (subset_refl (unc F))
  obtain ⟨z', hz', hAz'⟩ := exists_maxM hA'.1
  have h1 := card_le_card_nodes hF A' J z' hA'.1 (mem_maxM.1 hz').1 hAz'
    (hJW'.trans (unc_dual_subset hz')) hJW (disjoint_unc hA' hJW)
  have h2 := Finset.pred_card_le_card_erase (s := nodes F A' J) (a := A')
  have := add_card_maxM_add_le' hF h0 hiso hA hW (e := 0)
    (card_le_card_nodes hF A (unc F) P hA.1 hP hAP hWP subset_rfl hWA)
    (𝒢 := (nodes F A' J).erase A') fun p hp => by
      obtain ⟨hpA, hp⟩ := Finset.mem_erase.1 hp
      obtain ⟨a1, a2, a3, a4⟩ := mem_nodes.1 hp
      refine ⟨a1, fun h => hpA ((mem_famA.1 h).2 A' hA'.1 a2).symm, fun h =>
        a3 (hJW.trans (unc_subset_of_inM hF (mem_famM.1 h))), a4, fun hAp => ?_⟩
      obtain ⟨j, hj, hjp⟩ := Finset.not_subset.1 a3
      obtain ⟨y, hy, c, hc, hcy, hjc, hyx⟩ := hJ j hj
      obtain ⟨z, hz, hpz⟩ := exists_maxM a1
      rcases comparable hF hA.1 a1 hx (mem_maxM.1 hz).1 hAp hAx hpz (hall z hz) with h | h
      · exact hAx' (a2.trans h)
      · have hyp : y ⊂ p := lt_of_le_of_ne (hyx.trans h) fun e => hAx' (a2.trans (e ▸ hyx))
        exact hjp (hc.subset_of_ssubset hF hy hcy a1 hyp hjc)
  omega

/-- The members between `A` and `T` with a step inside `unc F ∩ unc (dual F)`. -/
def Twin (F : Finset (Finset (Fin n))) (A T x : Finset (Fin n)) : Prop :=
  x ∈ F ∧ A ⊆ x ∧ ∃ c, Child F x c ∧ c ⊆ T ∧ c \ x ⊆ unc F ∧ c \ x ⊆ unc (dual F)

theorem card_twin_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {A P T : Finset (Fin n)} (hA : InA F A)
    (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P) (hW : 0 < (unc F).card) (hT : T ∈ F)
    {𝒳 : Finset (Finset (Fin n))} (h𝒳 : ∀ x ∈ 𝒳, Twin F A T x) :
    2 * n + 2 * (maxM F).card + 𝒳.card ≤ 2 * F.card + 3 ∧
      𝒳.card ≤ (unc F ∩ unc (dual F)).card := by
  classical
  have hbase : n + (maxM F).card ≤ F.card := by
    have := add_card_maxM_add_le' hF h0 hiso hA hW (e := 0) (𝒢 := ∅)
      (card_le_card_nodes hF A (unc F) P hA.1 hP hAP hWP subset_rfl
        (disjoint_unc hA subset_rfl)) (by simp)
    simpa using this
  rcases 𝒳.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact ⟨by rw [Finset.card_empty]; omega, by simp⟩
  have hxF : ∀ x ∈ 𝒳, x ∈ F := fun x hx => (h𝒳 x hx).1
  have hAx : ∀ x ∈ 𝒳, A ⊆ x := fun x hx => (h𝒳 x hx).2.1
  have h : ∀ x ∈ 𝒳, ∃ c, Child F x c ∧ c ⊆ T ∧ c \ x ⊆ unc F ∧ c \ x ⊆ unc (dual F) :=
    fun x hx => (h𝒳 x hx).2.2
  choose! γ hγ hγT hγW hγW' using h
  have hp : ∀ x ∈ 𝒳, ∃ p, p ∈ γ x ∧ p ∉ x := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := Finset.exists_of_ssubset (hγ x hx).2.1
    exact ⟨p, hp, hp'⟩
  have : Nonempty (Fin n) := ⟨(hp x₁ hx₁).choose⟩
  choose! π hπ hπ' using hp
  have hπs : ∀ x ∈ 𝒳, π x ∈ γ x \ x := fun x hx => Finset.mem_sdiff.2 ⟨hπ x hx, hπ' x hx⟩
  have hcomp : ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, x ⊆ x' ∨ x' ⊆ x := fun x hx x' hx' =>
    comparable hF hA.1 (hxF x hx) (hxF x' hx') hT (hAx x hx) (hAx x' hx')
      ((hγ x hx).2.1.subset.trans (hγT x hx)) ((hγ x' hx').2.1.subset.trans (hγT x' hx'))
  have hinj : Set.InjOn π (𝒳 : Set (Finset (Fin n))) := fun x hx x' hx' e => by
    have hx := Finset.mem_coe.1 hx
    have hx' := Finset.mem_coe.1 hx'
    have key : ∀ y ∈ 𝒳, ∀ y' ∈ 𝒳, y ⊆ y' → π y = π y' → y = y' := fun y hy y' hy' h e => by
      by_contra hne
      exact hπ' y' hy' (e ▸ (hγ y hy).subset_of_ssubset hF (hxF y hy) (hγW' y hy) (hxF y' hy')
        (lt_of_le_of_ne h hne) (hπ y hy))
    rcases hcomp x hx x' hx' with h | h
    · exact key x hx x' hx' h e
    · exact (key x' hx' x hx h e.symm).symm
  refine ⟨?_, Finset.card_le_card_of_injOn π (fun x hx => Finset.mem_inter.2
    ⟨hγW x hx (hπs x hx), hγW' x hx (hπs x hx)⟩) hinj⟩
  -- the members that do not lie in all maximal members
  have g2 : n + (maxM F).card + (𝒳.filter fun x => ∃ z ∈ maxM F, ¬ x ⊆ z).card ≤ F.card + 1 := by
    rcases (𝒳.filter fun x => ∃ z ∈ maxM F, ¬ x ⊆ z).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, Finset.card_empty]
      omega
    obtain ⟨x₀, -, hx₀⟩ := (𝒳.filter fun x => ∃ z ∈ maxM F, ¬ x ⊆ z).exists_le_minimal hy
    obtain ⟨hx₀𝒳, z, hz, hxz⟩ := Finset.mem_filter.1 hx₀.prop
    rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    refine card_add_le_of_not_subset hF h0 hiso hA hP hAP hWP hW (hxF x₀ hx₀𝒳) (hAx x₀ hx₀𝒳) hz
      hxz (fun j hj => ?_) (fun j hj => ?_) (Finset.disjoint_left.2 fun j hj hjx => ?_)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hx := (Finset.mem_filter.1 hx).1
      exact hγW x hx (hπs x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hx := (Finset.mem_filter.1 hx).1
      exact hγW' x hx (hπs x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hx' := (Finset.mem_filter.1 hx).1
      refine hπ' x hx' ?_
      rcases hcomp x₀ hx₀𝒳 x hx' with h | h
      · exact h hjx
      · exact hx₀.le_of_le hx h hjx
  -- the members that lie in all maximal members and do not contain all minimal members
  have g1 : n + (maxM F).card + (𝒳.filter fun x => (∀ z ∈ maxM F, x ⊆ z) ∧
      ∃ B, InA F B ∧ ¬ B ⊆ x).card ≤ F.card + 1 := by
    rcases (𝒳.filter fun x => (∀ z ∈ maxM F, x ⊆ z) ∧
      ∃ B, InA F B ∧ ¬ B ⊆ x).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, Finset.card_empty]
      omega
    obtain ⟨x₀, -, hx₀⟩ := (𝒳.filter fun x => (∀ z ∈ maxM F, x ⊆ z) ∧
      ∃ B, InA F B ∧ ¬ B ⊆ x).exists_le_maximal hy
    obtain ⟨hx₀𝒳, hall, B, hB, hBx⟩ := Finset.mem_filter.1 hx₀.prop
    rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    refine card_add_le_of_not_subset' hF h0 hiso hA hP hAP hWP hW (hxF x₀ hx₀𝒳) (hAx x₀ hx₀𝒳) hB
      hBx hall (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hx := (Finset.mem_filter.1 hx).1
      exact hγW x hx (hπs x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hx := (Finset.mem_filter.1 hx).1
      exact hγW' x hx (hπs x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hx' := (Finset.mem_filter.1 hx).1
      refine ⟨x, hxF x hx', γ x, hγ x hx', hγW' x hx', hπ x hx', ?_⟩
      rcases hcomp x hx' x₀ hx₀𝒳 with h | h
      · exact h
      · exact hx₀.le_of_ge hx h
  -- the trunk
  have g0 : (𝒳.filter fun x => Trunk F x).card ≤ 1 := by
    have key : ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, Trunk F x → Trunk F x' → x ⊆ x' → x = x' :=
      fun x hx x' hx' ht ht' hle => by
        by_contra hne
        refine ht.not_three hF h1 ht' ⟨(hγ x' hx').1, fun B hB => (ht'.2.1 B hB).trans
          (hγ x' hx').2.1.subset, fun z hz j hj => ?_⟩ (lt_of_le_of_ne hle hne) (hγ x' hx').2.1
        by_cases hjx : j ∈ x'
        · exact ht'.2.2 z hz hjx
        · exact unc_dual_subset hz (hγW' x' hx' (Finset.mem_sdiff.2 ⟨hj, hjx⟩))
    refine Finset.card_le_one.2 fun x hx x' hx' => ?_
    obtain ⟨hx, ht⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx', ht'⟩ := Finset.mem_filter.1 hx'
    rcases hcomp x hx x' hx' with h | h
    · exact key x hx x' hx' ht ht' h
    · exact (key x' hx' x hx ht' ht h).symm
  have hcov : 𝒳 ⊆ ((𝒳.filter fun x => ∃ z ∈ maxM F, ¬ x ⊆ z) ∪ (𝒳.filter fun x =>
      (∀ z ∈ maxM F, x ⊆ z) ∧ ∃ B, InA F B ∧ ¬ B ⊆ x)) ∪ (𝒳.filter fun x => Trunk F x) :=
    fun x hx => by
      by_cases a : ∃ z ∈ maxM F, ¬ x ⊆ z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, a⟩))
      push Not at a
      by_cases b : ∃ B, InA F B ∧ ¬ B ⊆ x
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, a, b⟩))
      push Not at b
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hxF x hx, b, a⟩)
  have h5 := Finset.card_le_card hcov
  have h6 := h5.trans (Finset.card_union_le _ _)
  have h7 := Finset.card_union_le (𝒳.filter fun x => ∃ z ∈ maxM F, ¬ x ⊆ z) (𝒳.filter fun x =>
      (∀ z ∈ maxM F, x ⊆ z) ∧ ∃ B, InA F B ∧ ¬ B ⊆ x)
  omega

/-- `|unc F ∩ unc (dual F)| ≤ |F| - n + 1`. -/
theorem add_card_inter_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    n + (unc F ∩ unc (dual F)).card ≤ F.card + 1 := by
  classical
  have key : ∀ i₀ ∈ unc F ∩ unc (dual F), (∀ i ∈ unc F ∩ unc (dual F), i ∈ single F → i = i₀) →
      n + (unc F ∩ unc (dual F)).card ≤ F.card + 1 := fun i₀ hi₀ h => by
    have a := card_extra hF h0 h1 (Finset.mem_inter.1 hi₀).1
    have b : unc F ∩ unc (dual F) ⊆ insert i₀ (multi F i₀) := fun i hi => by
      by_cases hs : (tops F i).card = 1
      · exact Finset.mem_insert.2 (Or.inl (h i hi (mem_single.2 ⟨(Finset.mem_inter.1 hi).1, hs⟩)))
      by_cases e : i = i₀
      · exact Finset.mem_insert.2 (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨e, (Finset.mem_inter.1 hi).1⟩, hs⟩)
    have c := (Finset.card_le_card b).trans (Finset.card_insert_le _ _)
    omega
  by_cases hs : ∃ i₀ ∈ unc F ∩ unc (dual F), i₀ ∈ single F
  · obtain ⟨i₀, hi₀, hs⟩ := hs
    exact key i₀ hi₀ fun i hi h => eq_of_single hF h1 h (Finset.mem_inter.1 hi).2 hs
      (Finset.mem_inter.1 hi₀).2
  push Not at hs
  rcases (unc F ∩ unc (dual F)).eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
  · have := hF.card_ge_add_two h0 h1
    rw [h, Finset.card_empty]
    omega
  · exact key i₀ hi₀ fun i hi h => absurd h (hs i hi)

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

/-- If `Full F` fails, only the twins of one chain are missing for `2|F| ≥ 3n`. -/
theorem exists_twins_of_not_full (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ)
    (hfull : ¬ Full F) : 3 * n ≤ 2 * F.card ∨ ∃ t, 2 * n ≤ F.card + (maxM F).card + t ∧
      2 * n + 2 * (maxM F).card + t ≤ 2 * F.card + 3 ∧ t ≤ (unc F ∩ unc (dual F)).card := by
  classical
  unfold Full at hfull
  push Not at hfull
  obtain ⟨T, hT, q, hq, hqT, hWT⟩ := hfull
  obtain ⟨P, Q, r, hP, -⟩ := exists_pair_inM hF h0
  obtain ⟨A, hA, hAP⟩ := exists_inA hP.1
  have hWP := unc_subset_of_inM hF hP
  have hW : 0 < (unc F).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun e =>
    hWT (e ▸ Finset.empty_subset T))
  rcases Nat.eq_zero_or_pos (unc (dual F)).card with hW' | hW'
  · have := three_mul_add_one_le hF h0 h1
    rw [hW', Nat.min_zero] at this
    exact Or.inl (by omega)
  obtain ⟨𝒳, h𝒳, a⟩ := exists_twins hF h0 h1 hiso hdis hA hP.1 hAP hWP hT hq hqT hWT hW'
  exact Or.inr ⟨𝒳.card, a, card_twin_le hF h0 h1 hiso hA hP.1 hAP hWP hW (mem_maxM.1 hT).1 h𝒳⟩

/-- All cases together: `2|F| ≥ 3n - 1`, or the bounds with the number `t` of twins, for some number
`m` with `n + m ≤ |F|` (the number of maximal or of minimal members). -/
theorem three_mul_le_or_twins (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    3 * n ≤ 2 * F.card + 1 ∨ ∃ m t, n + m ≤ F.card ∧ 2 * n ≤ F.card + m + t ∧
      2 * n + 2 * m + t ≤ 2 * F.card + 3 ∧ t ≤ (unc F ∩ unc (dual F)).card := by
  classical
  by_cases hiso : ∃ A, InA F A ∧ InA (dual F) Aᶜ
  · obtain ⟨A, hA, hA'⟩ := hiso
    have := two_mul_add_one_le_of_isolated hF hA hA'
    omega
  push Not at hiso
  by_cases hdis : ∃ P, InM F P ∧ InM (dual F) Pᶜ
  · obtain ⟨P, hP, hP'⟩ := hdis
    have := three_mul_add_two_le_of_inM_inM hF h0 h1 hP hP'
    omega
  push Not at hdis
  by_cases hfull : Full F
  swap
  · rcases exists_twins_of_not_full hF h0 h1 hiso hdis hfull with h | ⟨t, a, b, c⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨_, t, add_card_maxM_le hF h0 hiso, a, b, c⟩
  by_cases hfull' : Full (dual F)
  · exact Or.inl (three_mul_le_of_full hF h0 h1 hiso hdis hfull hfull')
  have h0' : ∅ ∉ dual F := by simpa [mem_dual] using h1
  have h1' : Finset.univ ∉ dual F := by simpa [mem_dual] using h0
  have hiso' : ∀ A, InA (dual F) A → ¬ InA (dual (dual F)) Aᶜ :=
    fun A hA h => hiso Aᶜ (by rwa [dual_dual] at h) (by rwa [compl_compl])
  have hdis' : ∀ P, InM (dual F) P → ¬ InM (dual (dual F)) Pᶜ :=
    fun A hA h => hdis Aᶜ (by rwa [dual_dual] at h) (by rwa [compl_compl])
  have d := add_card_maxM_le hF.dual h0' hiso'
  rcases exists_twins_of_not_full hF.dual h0' h1' hiso' hdis' hfull' with h | ⟨t, a, b, c⟩
  · rw [card_dual] at h
    exact Or.inl (by omega)
  · rw [dual_dual, Finset.inter_comm] at c
    rw [card_dual] at a b d
    exact Or.inr ⟨_, t, d, a, b, c⟩

/-- **Three halves**, up to the points of `unc F ∩ unc (dual F)`: those in no minimal member and in
all maximal members. -/
theorem three_mul_le_add_inter (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    3 * n ≤ 2 * F.card + 1 + (unc F ∩ unc (dual F)).card := by
  rcases three_mul_le_or_twins hF h0 h1 with h | ⟨m, t, a, b, c, d⟩ <;> omega

/-- **Seven fifths.** An interior diamond-saturated family has at least `(7n - 4)/5` members. -/
theorem seven_mul_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    7 * n ≤ 5 * F.card + 4 := by
  have e := add_card_inter_le hF h0 h1
  rcases three_mul_le_or_twins hF h0 h1 with h | ⟨m, t, a, b, c, d⟩ <;> omega

end DiamondSaturation
