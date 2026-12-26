module
public import ErdosResearch.DiamondInteriorTwin

/-!
# An interior diamond-saturated family has at least `3n/2 - 1` members

`F` is a diamond-saturated family of subsets of `[n]` without `∅` and `[n]`, `W = unc F` are the
points in no minimal member, `W' = unc (dual F)` those in all maximal members, `𝒵` the maximal
members.

* `three_mul_le_two_mul_add_two`: `2|F| + 2 ≥ 3n`.
* `card_add_card_le_mass`: the tree lemma with a gain. The points of `W ∩ W'` that two incomparable
  members above `f` miss are counted twice.
* `card_twin_le_cut`: the twins between `A` and `T` are at most `|F| - n - |𝒵| + 2`.

**Twins.** `exists_twins` gives `2n ≤ |F| + |𝒵| + t` with `t` twins between a minimal member `A` and
a maximal member `T`. Here `t ≤ |F| - n - |𝒵| + 2`, and the sum of the two is the bound.

Take a minimal member `A₀` and a maximal member `Z₀` with `A₀ ⊄ Z₀` (`exists_inA_not_subset`). Each
twin `x` has a point `π x` in the step above it. There are three cases.

1. Two incomparable members above `A` miss `π x`. Such points are counted twice above `A`.
2. Otherwise, if `x ⊆ Z₀`, then `A₀ ⊄ x`. The members above `A₀` pay for these points. A member
   `p ⊇ A₀` that misses `π x` does not contain `A`: it would be comparable to `x`, but `p ⊆ x` gives
   `A₀ ⊆ x`, and all members strictly above `x` contain `π x`.
3. Otherwise `x ⊄ Z₀`. The members below `Z₀` pay for these points
   (`exists_below_of_not_twice`), and they do not contain `A`.

No member is counted both in 2 and in 3, because it would lie between `A₀` and `Z₀`.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- Two incomparable members above `f` miss `v`. -/
def Twice (F : Finset (Finset (Fin n))) (f : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p ∈ F, ∃ q ∈ F, f ⊆ p ∧ f ⊆ q ∧ ¬ p ⊆ q ∧ ¬ q ⊆ p ∧ v ∉ p ∧ v ∉ q

theorem Twice.exists_children {f : Finset (Fin n)} {v : Fin n} (h : Twice F f v) :
    ∃ a b, Child F f a ∧ Child F f b ∧ v ∉ a ∧ v ∉ b ∧ (a = b → Twice F a v) := by
  obtain ⟨p, hp, q, hq, hfp, hfq, h1, h2, hvp, hvq⟩ := h
  have hp' : f ⊂ p := lt_of_le_of_ne hfp fun e => h1 (e ▸ hfq)
  have hq' : f ⊂ q := lt_of_le_of_ne hfq fun e => h2 (e ▸ hfp)
  obtain ⟨a, ha, hfa, hap, ha'⟩ := exists_child hp hp'
  obtain ⟨b, hb, hfb, hbq, hb'⟩ := exists_child hq hq'
  exact ⟨a, b, ⟨ha, hfa, ha'⟩, ⟨hb, hfb, hb'⟩, fun h => hvp (hap h), fun h => hvq (hbq h),
    fun e => ⟨p, hp, q, hq, hap, e ▸ hbq, h1, h2, hvp, hvq⟩⟩

/-- **The members above `f`, with a gain.** As `card_le_card_nodes`, and the points of `V` that lie
in all maximal members and are missed by two incomparable members above `f` are counted twice. -/
theorem card_add_card_le_mass (hF : DiamondSaturated F) (f : Finset (Fin n)) :
    ∀ V U z : Finset (Fin n), f ∈ F → z ∈ F → f ⊆ z → V ⊆ z → V ⊆ unc F → Disjoint V f →
      U ⊆ V → U ⊆ unc (dual F) → (∀ u ∈ U, Twice F f u) →
        V.card + U.card ≤ mass F (wtNode F) f := by
  classical
  induction f using WellFoundedGT.induction with
  | ind f ih =>
  intro V U z hf hz hfz hVz hVW hVf hUV hUW' hU
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [Finset.subset_empty.1 hUV]
    simp
  obtain ⟨g, S, ψ, -, -, hSV, hS1, -, hψ⟩ := exists_assign hF hf hz hfz hVz hVW hVf hV
  have hcardS := Finset.card_sdiff_add_card_eq_card hSV
  obtain ⟨v, hv⟩ := hV
  have hvf := Finset.disjoint_left.1 hVf hv
  have hWf : ¬ unc F ⊆ f := fun h => hvf (h (hVW hv))
  have hfx : f ∉ maxM F := fun h => hvf ((mem_maxM.1 h).2 z hz hfz ▸ hVz hv)
  have hch := fun u (hu : u ∈ U) => (hU u hu).exists_children
  choose! α β hα hβ hα' hβ' hαβ using hch
  set 𝒞 : Finset (Finset (Fin n)) := (V \ S).image ψ ∪ (U.image α ∪ U.image β) with h𝒞
  have hψ𝒞 : ∀ u ∈ V \ S, ψ u ∈ 𝒞 := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem ψ hu)
  have hα𝒞 : ∀ u ∈ U, α u ∈ 𝒞 := fun u hu =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem α hu))
  have hβ𝒞 : ∀ u ∈ U, β u ∈ 𝒞 := fun u hu =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem β hu))
  have hchild : ∀ c ∈ 𝒞, Child F f c := fun c hc => by
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      exact (hψ u hu).1
    · rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
        exact hα u hu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
        exact hβ u hu
  have b := sum_mass_le hF (wtNode F) hf hchild (R := {f}) fun x hx => by
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hf, subset_rfl, fun c hc h' => not_le_of_gt (hchild c hc).2.1 h'⟩
  have hwf : wtNode F f = 1 := by simp [wtNode, hWf, hfx]
  rw [Finset.sum_singleton, hwf] at b
  -- the points counted above `c`, and those counted there twice
  set V' : Finset (Fin n) → Finset (Fin n) := fun c =>
    V.filter fun v => (v ∉ S ∧ ψ v = c) ∨ (v ∈ U ∧ v ∉ c) with hV'
  set U' : Finset (Fin n) → Finset (Fin n) := fun c =>
    V.filter fun v => v ∈ U ∧ v ∉ c ∧ Twice F c v with hU'
  have hterm : ∀ c ∈ 𝒞, (V' c).card + (U' c).card ≤ mass F (wtNode F) c := fun c hc => by
    have hcf := hchild c hc
    obtain ⟨m, hm, hcm, hVm⟩ : ∃ m ∈ maxM F, c ⊆ m ∧ ∀ v ∈ V \ S, ψ v = c → v ∈ m := by
      by_cases h : ∃ v ∈ V \ S, ψ v = c
      · obtain ⟨v, hv, rfl⟩ := h
        obtain ⟨-, -, z', hz', h1, h2⟩ := hψ v hv
        obtain ⟨m, hm, h⟩ := exists_maxM hz'
        exact ⟨m, hm, h1.trans h, fun w hw e => h (h2 w hw e)⟩
      · obtain ⟨m, hm, h'⟩ := exists_maxM hcf.1
        exact ⟨m, hm, h', fun w hw e => absurd ⟨w, hw, e⟩ h⟩
    refine ih c hcf.2.1 (V' c) (U' c) m hcf.1 (mem_maxM.1 hm).1 hcm (fun x hx => ?_)
      ((Finset.filter_subset _ _).trans hVW) (Finset.disjoint_left.2 fun x hx hxc => ?_)
      (fun x hx => ?_) (fun x hx => hUW' (Finset.mem_filter.1 hx).2.1)
      fun x hx => (Finset.mem_filter.1 hx).2.2.2
    · obtain ⟨hxV, hx | hx⟩ := Finset.mem_filter.1 hx
      · exact hVm x (Finset.mem_sdiff.2 ⟨hxV, hx.1⟩) hx.2
      · exact unc_dual_subset hm (hUW' hx.1)
    · obtain ⟨hxV, hx | hx⟩ := Finset.mem_filter.1 hx
      · exact (hψ x (Finset.mem_sdiff.2 ⟨hxV, hx.1⟩)).2.1 (hx.2.symm ▸ hxc)
      · exact hx.2 hxc
    · obtain ⟨hxV, hx⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hxV, Or.inr ⟨hx.1, hx.2.1⟩⟩
  have hcount : (V \ S).card + U.card ≤ ∑ c ∈ 𝒞, ((V' c).card + (U' c).card) := by
    have e1 : (V \ S).card = ∑ v ∈ V, if v ∉ S then 1 else 0 := by
      rw [← Finset.card_filter, Finset.sdiff_eq_filter]
    have e2 : U.card = ∑ v ∈ V, if v ∈ U then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hUV]
    have e3 : ∀ c, (V' c).card + (U' c).card = ∑ v ∈ V,
        ((if (v ∉ S ∧ ψ v = c) ∨ (v ∈ U ∧ v ∉ c) then 1 else 0) +
          if v ∈ U ∧ v ∉ c ∧ Twice F c v then 1 else 0) := fun c => by
      rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    rw [e1, e2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ => e3 c, Finset.sum_comm]
    refine Finset.sum_le_sum fun v hv => ?_
    set t : Finset (Fin n) → ℕ := fun c =>
      (if (v ∉ S ∧ ψ v = c) ∨ (v ∈ U ∧ v ∉ c) then 1 else 0) +
        if v ∈ U ∧ v ∉ c ∧ Twice F c v then 1 else 0 with ht
    have hsingle : ∀ c ∈ 𝒞, t c ≤ ∑ c ∈ 𝒞, t c := fun c hc =>
      Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hc
    by_cases hvU : v ∈ U
    · have hle : (if v ∉ S then 1 else 0) + (if v ∈ U then 1 else 0) ≤ 2 := by
        split_ifs <;> omega
      refine hle.trans ?_
      by_cases e : α v = β v
      · refine le_trans ?_ (hsingle _ (hα𝒞 v hvU))
        simp [ht, hvU, hα' v hvU, hαβ v hvU e]
      · have h1 : ∑ c ∈ ({α v, β v} : Finset (Finset (Fin n))), t c ≤ ∑ c ∈ 𝒞, t c :=
          Finset.sum_le_sum_of_subset fun c hc => by
            rcases Finset.mem_insert.1 hc with rfl | hc
            · exact hα𝒞 v hvU
            · exact Finset.mem_singleton.1 hc ▸ hβ𝒞 v hvU
        rw [Finset.sum_pair e] at h1
        have h2 : 1 ≤ t (α v) := by simp [ht, hvU, hα' v hvU]
        have h3 : 1 ≤ t (β v) := by simp [ht, hvU, hβ' v hvU]
        exact (Nat.add_le_add h2 h3).trans h1
    · by_cases hvS : v ∈ S
      · simp [hvU, hvS]
      · refine le_trans ?_ (hsingle _ (hψ𝒞 v (Finset.mem_sdiff.2 ⟨hv, hvS⟩)))
        simp [ht, hvU, hvS]
  have := Finset.sum_le_sum hterm
  omega

/-- Some minimal member does not lie in some maximal member. -/
theorem exists_inA_not_subset (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    ∃ A Z, InA F A ∧ Z ∈ maxM F ∧ ¬ A ⊆ Z := by
  classical
  obtain ⟨Q, -, -, hQ, -⟩ := exists_pair_inM hF.dual (by simpa [mem_dual] using h1)
  obtain ⟨A, hA, hAQ⟩ := exists_inA (mem_dual.1 hQ.1)
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 fun e : A = ∅ => h0 (e ▸ hA.1)
  have haW : a ∉ unc (dual F) := fun h =>
    Finset.mem_compl.1 (hAQ ha) (unc_subset_of_inM hF.dual hQ h)
  simp only [unc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at haW
  obtain ⟨B, hB, haB⟩ := haW
  refine ⟨A, Bᶜ, hA, mem_maxM_iff.2 (by rwa [compl_compl, ← mem_famA]), fun h => ?_⟩
  exact Finset.mem_compl.1 (h ha) haB

/-- Points outside `x₀ ⊄ z` that are not missed twice above `A` are paid by members below `z` that
do not contain `A`. -/
theorem exists_below_of_not_twice (hF : DiamondSaturated F) {A x₀ z V : Finset (Fin n)}
    (hA : InA F A) (hx₀ : x₀ ∈ F) (hAx : A ⊆ x₀) (hz : z ∈ maxM F) (hxz : ¬ x₀ ⊆ z)
    (hVW : V ⊆ unc F) (hVW' : V ⊆ unc (dual F)) (hVx : Disjoint V x₀)
    (hV : ∀ v ∈ V, ¬ Twice F A v) :
    ∃ ℰ : Finset (Finset (Fin n)), V.card ≤ ℰ.card + 1 ∧
      ∀ p ∈ ℰ, p ∈ F ∧ p ∉ famA F ∧ p ∉ famM F ∧ p ∉ maxM F ∧ ¬ A ⊆ p ∧ p ⊆ z := by
  classical
  have hzF := (mem_maxM.1 hz).1
  by_cases hAz : A ⊆ z
  swap
  · obtain ⟨ℰ, h, hℰ⟩ := exists_below hF hzF (hVW'.trans (unc_dual_subset hz)) hVW hVW'
    refine ⟨ℰ, h, fun p hp => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := hℰ p hp
    exact ⟨a1, a2, a3, a4, fun h => hAz (h.trans a5.subset), a5.subset⟩
  -- the last member below `x₀` and `z`
  obtain ⟨f₀, -, hf₀⟩ := (F.filter fun f => A ⊆ f ∧ f ⊆ z ∧ f ⊆ x₀).exists_le_maximal
    (Finset.mem_filter.2 ⟨hA.1, subset_rfl, hAz, hAx⟩)
  obtain ⟨hf₀F, hAf, hfz, hfx⟩ := Finset.mem_filter.1 hf₀.prop
  have hlt : f₀ ⊂ z := lt_of_le_of_ne hfz fun e =>
    hxz ((mem_maxM.1 hz).2 x₀ hx₀ (e ▸ hfx)).subset
  obtain ⟨g, hg, hfg, hgz, hgn⟩ := exists_child hzF hlt
  have hgx : ¬ g ⊆ x₀ := fun h => not_le_of_gt hfg (hf₀.le_of_ge
    (Finset.mem_filter.2 ⟨hg, hAf.trans hfg.subset, hgz, h⟩) hfg.subset)
  have hVg : V ⊆ g := fun v hv => by
    by_contra hvg
    exact hV v hv ⟨g, hg, x₀, hx₀, hAf.trans hfg.subset, hAx, hgx, fun h => hxz (h.trans hgz), hvg,
      Finset.disjoint_left.1 hVx hv⟩
  obtain ⟨ℰ, h, hℰ⟩ := exists_below hF hg hVg hVW hVW'
  refine ⟨ℰ, h, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hℰ p hp
  refine ⟨a1, a2, a3, a4, fun h => a6 ?_, a5.subset.trans hgz⟩
  have hpf : p ⊆ f₀ := by
    rcases comparable hF hA.1 a1 hf₀F hg h hAf a5.subset hfg.subset with h' | h'
    · exact h'
    · by_contra hcon
      exact hgn p a1 (lt_of_le_of_ne h' fun e => hcon (e ▸ subset_rfl)) a5
  exact Finset.disjoint_of_subset_right (hpf.trans hfx) hVx

/-- **The number of twins**, all kinds together. -/
theorem card_twin_le_cut (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {A P T : Finset (Fin n)} (hA : InA F A)
    (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P) (hW : 0 < (unc F).card) (hT : T ∈ F)
    {𝒳 : Finset (Finset (Fin n))} (h𝒳 : ∀ x ∈ 𝒳, Twin F A T x) :
    n + (maxM F).card + 𝒳.card ≤ F.card + 2 := by
  classical
  have hxF : ∀ x ∈ 𝒳, x ∈ F := fun x hx => (h𝒳 x hx).1
  have hAx : ∀ x ∈ 𝒳, A ⊆ x := fun x hx => (h𝒳 x hx).2.1
  have h : ∀ x ∈ 𝒳, ∃ c, Child F x c ∧ c ⊆ T ∧ c \ x ⊆ unc F ∧ c \ x ⊆ unc (dual F) :=
    fun x hx => (h𝒳 x hx).2.2
  choose! γ hγ hγT hγW hγW' using h
  -- a point in each step
  obtain ⟨A₀, Z₀, hA₀, hZ₀, hAZ⟩ := exists_inA_not_subset hF h0 h1
  obtain ⟨a₀, -, -⟩ := Finset.not_subset.1 hAZ
  have : Nonempty (Fin n) := ⟨a₀⟩
  have hp : ∀ x ∈ 𝒳, ∃ p, p ∈ γ x ∧ p ∉ x := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := Finset.exists_of_ssubset (hγ x hx).2.1
    exact ⟨p, hp, hp'⟩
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
  have hπW : ∀ 𝒴 ⊆ 𝒳, 𝒴.image π ⊆ unc F := fun 𝒴 h𝒴 j hj => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    exact hγW x (h𝒴 hx) (hπs x (h𝒴 hx))
  have hπW' : ∀ 𝒴 ⊆ 𝒳, 𝒴.image π ⊆ unc (dual F) := fun 𝒴 h𝒴 j hj => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    exact hγW' x (h𝒴 hx) (hπs x (h𝒴 hx))
  -- the three cases
  set 𝒳₀ := 𝒳.filter fun x => Twice F A (π x) with h𝒳₀
  set 𝒳' := 𝒳.filter fun x => ¬ Twice F A (π x) with h𝒳'
  set 𝒳₁ := 𝒳'.filter fun x => x ⊆ Z₀ with h𝒳₁
  set 𝒳₂ := 𝒳'.filter fun x => ¬ x ⊆ Z₀ with h𝒳₂
  have hs' : 𝒳' ⊆ 𝒳 := Finset.filter_subset _ _
  have hs₀ : 𝒳₀ ⊆ 𝒳 := Finset.filter_subset _ _
  have hs₁ : 𝒳₁ ⊆ 𝒳 := (Finset.filter_subset _ _).trans hs'
  have hs₂ : 𝒳₂ ⊆ 𝒳 := (Finset.filter_subset _ _).trans hs'
  have hcard : 𝒳₀.card + (𝒳₁.card + 𝒳₂.card) = 𝒳.card := by
    rw [h𝒳₁, h𝒳₂, Finset.card_filter_add_card_filter_not, h𝒳₀, h𝒳',
      Finset.card_filter_add_card_filter_not]
  have hci : ∀ 𝒴 ⊆ 𝒳, (𝒴.image π).card = 𝒴.card := fun 𝒴 h𝒴 =>
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 h𝒴))
  -- case 1
  have c₀ := card_add_card_le_mass hF A (unc F) (𝒳₀.image π) P hA.1 hP hAP hWP subset_rfl
    (disjoint_unc hA subset_rfl) (hπW _ hs₀) (hπW' _ hs₀) fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact (Finset.mem_filter.1 hx).2
  rw [mass_wtNode] at c₀
  -- case 2
  obtain ⟨z', hz', hAz'⟩ := exists_maxM hA₀.1
  have c₁ := card_le_card_nodes hF A₀ (𝒳₁.image π) z' hA₀.1 (mem_maxM.1 hz').1 hAz'
    ((hπW' _ hs₁).trans (unc_dual_subset hz')) (hπW _ hs₁) (disjoint_unc hA₀ (hπW _ hs₁))
  have c₁' := Finset.pred_card_le_card_erase (s := nodes F A₀ (𝒳₁.image π)) (a := A₀)
  have d₁ : ∀ p ∈ (nodes F A₀ (𝒳₁.image π)).erase A₀,
      p ∈ F ∧ p ∉ famA F ∧ p ∉ famM F ∧ p ∉ maxM F ∧ ¬ A ⊆ p := fun p hp => by
    obtain ⟨hpA, hp⟩ := Finset.mem_erase.1 hp
    obtain ⟨a1, a2, a3, a4⟩ := mem_nodes.1 hp
    refine ⟨a1, fun h => hpA ((mem_famA.1 h).2 A₀ hA₀.1 a2).symm, fun h =>
      a3 ((hπW _ hs₁).trans (unc_subset_of_inM hF (mem_famM.1 h))), a4, fun hAp => ?_⟩
    obtain ⟨j, hj, hjp⟩ := Finset.not_subset.1 a3
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hx', hxZ⟩ := Finset.mem_filter.1 hx
    have hx := hs₁ hx
    have hpx : ¬ p ⊆ x := fun h => hAZ ((a2.trans h).trans hxZ)
    refine (Finset.mem_filter.1 hx').2 ⟨p, a1, x, hxF x hx, hAp, hAx x hx, hpx, fun h => ?_, hjp,
      hπ' x hx⟩
    exact hjp ((hγ x hx).subset_of_ssubset hF (hxF x hx) (hγW' x hx) a1
      (lt_of_le_of_ne h fun e => hpx (e ▸ subset_rfl)) (hπ x hx))
  -- case 3
  obtain ⟨ℰ, c₂, d₂⟩ : ∃ ℰ : Finset (Finset (Fin n)), 𝒳₂.card ≤ ℰ.card + 1 ∧
      ∀ p ∈ ℰ, p ∈ F ∧ p ∉ famA F ∧ p ∉ famM F ∧ p ∉ maxM F ∧ ¬ A ⊆ p ∧ p ⊆ Z₀ := by
    rcases 𝒳₂.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact ⟨∅, by simp [h], by simp⟩
    obtain ⟨x₀, -, hx₀⟩ := 𝒳₂.exists_le_minimal hy
    have hx₀' := hs₂ hx₀.prop
    rw [← hci _ hs₂]
    refine exists_below_of_not_twice hF hA (hxF x₀ hx₀') (hAx x₀ hx₀') hZ₀
      (Finset.mem_filter.1 hx₀.prop).2 (hπW _ hs₂) (hπW' _ hs₂)
      (Finset.disjoint_left.2 fun j hj hjx => ?_) fun j hj => ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      refine hπ' x (hs₂ hx) ?_
      rcases hcomp x₀ hx₀' x (hs₂ hx) with h | h
      · exact h hjx
      · exact hx₀.le_of_le hx h hjx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
  -- together
  have hdis : Disjoint ((nodes F A₀ (𝒳₁.image π)).erase A₀) ℰ :=
    Finset.disjoint_left.2 fun p hp hp' => hAZ
      ((mem_nodes.1 (Finset.mem_of_mem_erase hp)).2.1.trans (d₂ p hp').2.2.2.2.2)
  have := add_card_maxM_add_le' hF h0 hiso hA hW c₀
    (𝒢 := (nodes F A₀ (𝒳₁.image π)).erase A₀ ∪ ℰ) fun p hp => by
      rcases Finset.mem_union.1 hp with hp | hp
      · exact d₁ p hp
      · obtain ⟨a1, a2, a3, a4, a5, -⟩ := d₂ p hp
        exact ⟨a1, a2, a3, a4, a5⟩
  rw [Finset.card_union_of_disjoint hdis] at this
  rw [hci _ hs₀] at this
  rw [hci _ hs₁] at c₁
  omega

/-- If `Full F` fails, then `2|F| ≥ 3n - 2`. -/
theorem three_mul_le_of_not_full (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ)
    (hfull : ¬ Full F) : 3 * n ≤ 2 * F.card + 2 := by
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
    omega
  obtain ⟨𝒳, h𝒳, a⟩ := exists_twins hF h0 h1 hiso hdis hA hP.1 hAP hWP hT hq hqT hWT hW'
  have b := card_twin_le_cut hF h0 h1 hiso hA hP.1 hAP hWP hW (mem_maxM.1 hT).1 h𝒳
  omega

/-- **Three halves.** An interior diamond-saturated family has at least `3n/2 - 1` members. -/
theorem three_mul_le_two_mul_add_two (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (h1 : Finset.univ ∉ F) : 3 * n ≤ 2 * F.card + 2 := by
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
  · exact three_mul_le_of_not_full hF h0 h1 hiso hdis hfull
  by_cases hfull' : Full (dual F)
  · have := three_mul_le_of_full hF h0 h1 hiso hdis hfull hfull'
    omega
  have := three_mul_le_of_not_full hF.dual (by simpa [mem_dual] using h1)
    (by simpa [mem_dual] using h0) (fun A hA h => hiso Aᶜ (by rwa [dual_dual] at h)
      (by rwa [compl_compl])) (fun A hA h => hdis Aᶜ (by rwa [dual_dual] at h)
        (by rwa [compl_compl])) hfull'
  rwa [card_dual] at this

end DiamondSaturation
