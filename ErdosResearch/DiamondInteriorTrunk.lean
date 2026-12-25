module
public import ErdosResearch.DiamondInteriorTree

/-!
# The trunk of an interior diamond-saturated family

`F` is a diamond-saturated family of subsets of `[n]` without `[n]`. The trunk consists of the
members that contain all minimal members and lie in all maximal members (`Trunk`).

* `Trunk.exists_insert`: two consecutive members of the trunk differ in one point.
* `Trunk.not_three`: the trunk has at most two members.
* `eq_of_single`: at most one point of `unc F ∩ unc (dual F)` is the direction of only one edge.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

theorem Trunk.of_between {t t' x : Finset (Fin n)} (ht : Trunk F t) (ht' : Trunk F t') (hx : x ∈ F)
    (h : t ⊆ x) (h' : x ⊆ t') : Trunk F x :=
  ⟨hx, fun A hA => (ht.2.1 A hA).trans h, fun z hz => h'.trans (ht'.2.2 z hz)⟩

/-- Two consecutive members of the trunk differ in one point: a set strictly between them would be
comparable to all members, so it could be added. -/
theorem Trunk.exists_insert (hF : DiamondSaturated F) {t t' : Finset (Fin n)} (ht : Trunk F t)
    (ht' : Trunk F t') (hlt : t ⊂ t') (hno : ∀ q ∈ F, t ⊂ q → ¬ q ⊂ t') :
    ∃ j ∉ t, t' = insert j t := by
  obtain ⟨j, hjt', hjt⟩ := Finset.exists_of_ssubset hlt
  refine ⟨j, hjt, ?_⟩
  by_contra hne
  have h1 : t ⊂ insert j t := Finset.ssubset_insert hjt
  have h2 : insert j t ⊂ t' := lt_of_le_of_ne (Finset.insert_subset hjt' hlt.subset) (Ne.symm hne)
  have hS : insert j t ∉ F := fun h => hno _ h h1 h2
  have hup : ∀ m ∈ F, insert j t ⊆ m → t' ⊆ m := fun m hm h => by
    rcases ht'.comparable hF hm with h' | h'
    · exact h'
    · by_contra hcon
      exact hno m hm (lt_of_lt_of_le h1 h) (lt_of_le_of_ne h' fun e => hcon (e ▸ subset_rfl))
  have hdown : ∀ m ∈ F, ¬ insert j t ⊆ m → m ⊆ t := fun m hm h => by
    rcases ht.comparable hF hm with h' | h'
    · rcases ht'.comparable hF hm with h3 | h3
      · exact absurd (h2.subset.trans h3) h
      · by_contra hcon
        refine hno m hm (lt_of_le_of_ne h' fun e => hcon (e ▸ subset_rfl))
          (lt_of_le_of_ne h3 fun e => h (e ▸ h2.subset))
    · exact h'
  rcases hF.cases hS with ⟨x, hx, y, hy, r, hr, h⟩ | ⟨a, ha, c, hc, d, hd, h⟩ |
    ⟨a, ha, x, hx, y, hy, h⟩
  · have hx' := hup x hx h.1.subset
    have hy' := hup y hy h.2.1.subset
    exact hF.1 ⟨t', ht'.1, x, hx, y, hy, r, hr,
      lt_of_le_of_ne hx' fun e => h.2.2.2.2.1 (e ▸ hy'),
      lt_of_le_of_ne hy' fun e => h.2.2.2.2.2 (e ▸ hx'), h.2.2⟩
  · by_cases hSc : insert j t ⊆ c
    · exact h.2.2.2.2.1 hSc
    · exact h.2.2.2.2.2 ((hdown c hc hSc).trans h1.subset)
  · have hx' := hdown x hx fun h' => not_le_of_gt h.2.2.1 h'
    have hy' := hdown y hy fun h' => not_le_of_gt h.2.2.2.1 h'
    exact hF.1 ⟨a, ha, x, hx, y, hy, t, ht.1, h.1, h.2.1,
      lt_of_le_of_ne hx' fun e => h.2.2.2.2.2 (e ▸ hy'),
      lt_of_le_of_ne hy' fun e => h.2.2.2.2.1 (e ▸ hx'), h.2.2.2.2⟩

/-- **The trunk has at most two members.** -/
theorem Trunk.not_three (hF : DiamondSaturated F) (h1 : Finset.univ ∉ F) {a b c : Finset (Fin n)}
    (ha : Trunk F a) (hb : Trunk F b) (hc : Trunk F c) (hab : a ⊂ b) (hbc : b ⊂ c) : False := by
  have key : ∀ x, Trunk F x → x ⊂ c → ∃ j ∉ x, Trunk F (insert j x) ∧ insert j x ⊆ c ∧
      ∀ q ∈ F, x ⊂ q → ¬ q ⊂ insert j x := fun x hx hxc => by
    obtain ⟨g, hg, hxg, hgc, hno⟩ := exists_child hc.1 hxc
    have hgt := hx.of_between hc hg hxg.subset hgc
    obtain ⟨j, hj, rfl⟩ := hx.exists_insert hF hgt hxg hno
    exact ⟨j, hj, hgt, hgc, hno⟩
  obtain ⟨i, hi, hit, -, hno⟩ := key a ha (hab.trans hbc)
  have hib : insert i a ⊆ b := by
    rcases hit.comparable hF hb.1 with h | h
    · exact h
    · by_contra hcon
      exact hno b hb.1 hab (lt_of_le_of_ne h fun e => hcon (e ▸ subset_rfl))
  obtain ⟨j, hj, hjt, -, -⟩ := key _ hit (lt_of_le_of_lt hib hbc)
  exact hit.not_two_edges hF h1 (Finset.mem_insert_self i a) hj
    (by rw [Finset.erase_insert hi]; exact ha.1) hjt

/-- The only edge in a direction of `unc F ∩ unc (dual F)` lies in the trunk. -/
theorem trunk_of_single (hF : DiamondSaturated F) {i : Fin n} (hi : i ∈ single F)
    (hi' : i ∈ unc (dual F)) : i ∉ lowEnd F i ∧ Trunk F (lowEnd F i) ∧
      Trunk F (insert i (lowEnd F i)) ∧ insert i (lowEnd F i) ∈ tops F i := by
  have ho := one_lowEnd hi
  have hz : ∀ z ∈ maxM F, insert i (lowEnd F i) ⊆ z := fun z hz => by
    obtain ⟨S, hS, hBS, hiS, hS'⟩ := exists_edge hF.dual (fun B hB => notMem_of_unc hi' hB)
      (mem_maxM_iff.1 hz)
    have e : insert i (insert i S)ᶜ = Sᶜ := by
      ext x
      by_cases hx : x = i <;> simp [hx, hiS]
    have h2 := ho.2.2.2.2 (insert i S)ᶜ (mem_dual.1 hS') (by simp) (e ▸ mem_dual.1 hS)
    rw [← h2, e]
    simpa using compl_le_compl hBS
  exact ⟨ho.2.1, ⟨ho.2.2.1, fun A hA => ho.min_subset hF hA, fun z h =>
    (Finset.subset_insert i _).trans (hz z h)⟩, ⟨ho.2.2.2.1, fun A hA =>
    (ho.min_subset hF hA).trans (Finset.subset_insert i _), hz⟩, mem_tops.2 ⟨ho.2.2.2.1,
      Finset.mem_insert_self i _, by rw [Finset.erase_insert ho.2.1]; exact ho.2.2.1⟩⟩

/-- At most one point of `unc F ∩ unc (dual F)` is the direction of only one edge. -/
theorem eq_of_single (hF : DiamondSaturated F) (h1 : Finset.univ ∉ F) {i j : Fin n}
    (hi : i ∈ single F) (hi' : i ∈ unc (dual F)) (hj : j ∈ single F) (hj' : j ∈ unc (dual F)) :
    i = j := by
  obtain ⟨a1, a2, a3, a4⟩ := trunk_of_single hF hi hi'
  obtain ⟨b1, b2, b3, b4⟩ := trunk_of_single hF hj hj'
  have ha := Finset.ssubset_insert a1
  have hb := Finset.ssubset_insert b1
  by_cases e : insert i (lowEnd F i) = insert j (lowEnd F j)
  · exact eq_of_mem_tops hF (mem_single.1 hi).1 (mem_single.1 hj).1 a4 (e ▸ b4)
  · exfalso
    rcases a3.comparable hF b3.1 with h | h
    · exact a2.not_three hF h1 a3 b3 ha (lt_of_le_of_ne h e)
    · exact b2.not_three hF h1 b3 a3 hb (lt_of_le_of_ne h (Ne.symm e))

end DiamondSaturation
