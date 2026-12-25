module
public import ErdosResearch.DiamondInteriorHalf

/-!
# Weights on the members above one member of an interior diamond-saturated family

`F` is a diamond-saturated family of subsets of `[n]` without `∅` and `[n]`, `W = unc F` are the
points in no minimal member and `W' = unc (dual F)` those in all maximal members.
`card_le_card_nodes` says that the members above `f` pay for the points of `W`. Here the same proof
is written with a weight (`mass`), so that a member can be excused.

* `exists_assign`: all points of `V ⊆ W` but at most one get a next member of `f` that misses them.
  The member `f` itself is needed only if the step from `f` to the next member adds just points of
  `V`.
* `card_le_mass_up`: the members above `A` pay for `W`, where a member below `T` that meets `W'`
  pays only if its step towards `T` adds just points of `W` (`Step`).

`Top` and `Down` are the corresponding notions for the members below `T`. They are used in
`ErdosResearch.DiamondInteriorTwin`.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- `c` is a next member above `f`. -/
def Child (F : Finset (Finset (Fin n))) (f c : Finset (Fin n)) : Prop :=
  c ∈ F ∧ f ⊂ c ∧ ∀ q ∈ F, f ⊂ q → ¬ q ⊂ c

theorem Child.eq_of_subset (hF : DiamondSaturated F) {f c c' x : Finset (Fin n)} (hf : f ∈ F)
    (hc : Child F f c) (hc' : Child F f c') (hx : x ∈ F) (hcx : c ⊆ x) (hcx' : c' ⊆ x) :
    c = c' := by
  rcases comparable hF hf hc.1 hc'.1 hx hc.2.1.subset hc'.2.1.subset hcx hcx' with h | h
  · by_contra hne
    exact hc'.2.2 c hc.1 hc.2.1 (lt_of_le_of_ne h hne)
  · by_contra hne
    exact hc.2.2 c' hc'.1 hc'.2.1 (lt_of_le_of_ne h fun e => hne e.symm)

/-- **Points and branches.** Let `f ∪ U` lie strictly inside a next member `g` of `f`. Each `u ∈ U`
gets a next member `ψ u` of `f` that misses `u`, and the points with the same `ψ u` lie together
with it in a member. -/
theorem exists_branches (hF : DiamondSaturated F) {f g : Finset (Fin n)} (hf : f ∈ F)
    (hg : Child F f g) (U : Finset (Fin n)) :
    f ∪ U ⊂ g → U ⊆ unc F → Disjoint U f → ∃ ψ : Fin n → Finset (Fin n), ∀ u ∈ U,
      Child F f (ψ u) ∧ u ∉ ψ u ∧ ¬ U ⊆ ψ u ∧
        ∃ z ∈ F, ψ u ⊆ z ∧ ∀ v ∈ U, ψ v = ψ u → v ∈ z := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
  intro hUg hUW hUf
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨fun _ => ∅, by simp⟩
  have hfS : f ⊂ f ∪ U := lt_of_le_of_ne Finset.subset_union_left fun e =>
    Finset.disjoint_left.1 hUf hu (e ▸ Finset.mem_union_right f hu)
  have hS : f ∪ U ∉ F := fun h => hg.2.2 _ h hfS hUg
  obtain ⟨d, hd, z', hz', hfd, hdz, hSz, -, hSd⟩ := exists_incomparable_above hF hf hfS
    (fun x hx => hUW ((Finset.mem_union.1 (Finset.mem_sdiff.1 hx).1).resolve_left
      (Finset.mem_sdiff.1 hx).2)) hS hg.1 hUg.subset
  obtain ⟨c, hc, hfc, hcd, hchild⟩ := exists_child hd hfd
  have hUc : ¬ U ⊆ c := fun h => hSd (Finset.union_subset hfd.subset (h.trans hcd))
  obtain ⟨ψ, hψ⟩ := ih (U ∩ c) (lt_of_le_of_ne Finset.inter_subset_left fun e =>
      hUc (Finset.inter_eq_left.1 e))
    (lt_of_le_of_lt (Finset.union_subset_union_right Finset.inter_subset_left) hUg)
    (Finset.inter_subset_left.trans hUW)
    (Finset.disjoint_of_subset_left Finset.inter_subset_left hUf)
  have hne : ∀ v ∈ U, v ∈ c → ψ v ≠ c := fun v hv hvc e =>
    (hψ v (Finset.mem_inter.2 ⟨hv, hvc⟩)).2.2.1 (e ▸ Finset.inter_subset_right)
  refine ⟨fun v => if v ∈ c then ψ v else c, fun v hv => ?_⟩
  by_cases hvc : v ∈ c
  · obtain ⟨a, b, d', z, hz, hcz, h⟩ := hψ v (Finset.mem_inter.2 ⟨hv, hvc⟩)
    simp only [ite_eq_left hvc]
    refine ⟨a, b, fun h => d' (Finset.inter_subset_left.trans h), z, hz, hcz, fun v' hv' e => ?_⟩
    by_cases hvc' : v' ∈ c
    · rw [ite_eq_left hvc'] at e
      exact h v' (Finset.mem_inter.2 ⟨hv', hvc'⟩) e
    · rw [ite_eq_right hvc'] at e
      exact absurd e.symm (hne v hv hvc)
  · simp only [ite_eq_right hvc]
    refine ⟨⟨hc, hfc, hchild⟩, hvc, hUc, z', hz', hcd.trans hdz.subset, fun v' hv' _ =>
      hSz.subset (Finset.mem_union_right f hv')⟩

/-- **Distribution of the points of `V`.** All points of `V` but at most one get a next member of
`f`. If one is left out, then `g \ f ⊆ V`, where `g` is the next member on the way to `z`. -/
theorem exists_assign (hF : DiamondSaturated F) {f z V : Finset (Fin n)} (hf : f ∈ F)
    (hz : z ∈ F) (hfz : f ⊆ z) (hVz : V ⊆ z) (hVW : V ⊆ unc F) (hVf : Disjoint V f)
    (hV : V.Nonempty) : ∃ (g S : Finset (Fin n)) (ψ : Fin n → Finset (Fin n)),
      Child F f g ∧ g ⊆ z ∧ S ⊆ V ∧ S.card ≤ 1 ∧
      (S.Nonempty → g \ f ⊆ V) ∧ ∀ u ∈ V \ S, Child F f (ψ u) ∧ u ∉ ψ u ∧
        ∃ z' ∈ F, ψ u ⊆ z' ∧ ∀ v ∈ V \ S, ψ v = ψ u → v ∈ z' := by
  classical
  obtain ⟨v, hv⟩ := hV
  have hfz' : f ⊂ z := lt_of_le_of_ne hfz fun e => Finset.disjoint_left.1 hVf hv (e ▸ hVz hv)
  obtain ⟨g, hg, hfg, hgz, hchild⟩ := exists_child hz hfz'
  have hgc : Child F f g := ⟨hg, hfg, hchild⟩
  -- the points of `U ⊆ V ∩ g` go to other branches, the points outside `g` to `g`
  have key : ∀ S ⊆ V ∩ g, f ∪ ((V ∩ g) \ S) ⊂ g → ∃ ψ : Fin n → Finset (Fin n), ∀ u ∈ V \ S,
      Child F f (ψ u) ∧ u ∉ ψ u ∧ ∃ z' ∈ F, ψ u ⊆ z' ∧ ∀ v ∈ V \ S, ψ v = ψ u → v ∈ z' := by
    intro S hS hU
    obtain ⟨ψ, hψ⟩ := exists_branches hF hf hgc ((V ∩ g) \ S) hU
      (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans hVW))
      (Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.inter_subset_left) hVf)
    have hmem : ∀ u ∈ V \ S, u ∈ g → u ∈ (V ∩ g) \ S := fun u hu hug =>
      Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hu).1, hug⟩,
        (Finset.mem_sdiff.1 hu).2⟩
    have hne : ∀ u ∈ V \ S, u ∈ g → ψ u ≠ g := fun u hu hug e =>
      (hψ u (hmem u hu hug)).2.2.1 (e ▸ Finset.sdiff_subset.trans Finset.inter_subset_right)
    refine ⟨fun u => if u ∈ g then ψ u else g, fun u hu => ?_⟩
    by_cases hug : u ∈ g
    · obtain ⟨a, b, -, z', hz', hcz, h⟩ := hψ u (hmem u hu hug)
      simp only [ite_eq_left hug]
      refine ⟨a, b, z', hz', hcz, fun v' hv' e => ?_⟩
      by_cases hvg : v' ∈ g
      · rw [ite_eq_left hvg] at e
        exact h v' (hmem v' hv' hvg) e
      · rw [ite_eq_right hvg] at e
        exact absurd e.symm (hne u hu hug)
    · simp only [ite_eq_right hug]
      exact ⟨hgc, hug, z, hz, hgz, fun v' hv' _ => hVz (Finset.mem_sdiff.1 hv').1⟩
  have hsub : f ∪ (V ∩ g) ⊆ g := Finset.union_subset hfg.subset Finset.inter_subset_right
  by_cases he : f ∪ (V ∩ g) = g
  · have hgf : g \ f ⊆ V := fun x hx => by
      obtain ⟨hxg, hxf⟩ := Finset.mem_sdiff.1 hx
      rw [← he] at hxg
      exact (Finset.mem_inter.1 ((Finset.mem_union.1 hxg).resolve_left hxf)).1
    obtain ⟨j, hjg, hjf⟩ := Finset.exists_of_ssubset hfg
    have hjV : j ∈ V := hgf (Finset.mem_sdiff.2 ⟨hjg, hjf⟩)
    obtain ⟨ψ, hψ⟩ := key {j} (by simp [hjV, hjg]) (lt_of_le_of_ne
      (Finset.union_subset hfg.subset (Finset.sdiff_subset.trans Finset.inter_subset_right))
      fun e => by
        rw [← e] at hjg
        rcases Finset.mem_union.1 hjg with h | h
        · exact hjf h
        · exact (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self j))
    exact ⟨g, {j}, ψ, hgc, hgz, by simpa using hjV, by simp, fun _ => hgf, hψ⟩
  · obtain ⟨ψ, hψ⟩ := key ∅ (by simp) (by
      rw [Finset.sdiff_empty]
      exact lt_of_le_of_ne hsub he)
    exact ⟨g, ∅, ψ, hgc, hgz, by simp, by simp, by simp, hψ⟩

open Classical in
/-- The total weight of the members that contain `f`. -/
noncomputable def mass (F : Finset (Finset (Fin n))) (wt : Finset (Fin n) → ℕ)
    (f : Finset (Fin n)) : ℕ := ∑ x ∈ F.filter fun x => f ⊆ x, wt x

/-- The weights above different next members of `f` add up. `R` is a set of other members above `f`
that contain none of them. -/
theorem sum_mass_le (hF : DiamondSaturated F) (wt : Finset (Fin n) → ℕ) {f : Finset (Fin n)}
    (hf : f ∈ F) {𝒞 R : Finset (Finset (Fin n))} (h𝒞 : ∀ c ∈ 𝒞, Child F f c)
    (hR : ∀ x ∈ R, x ∈ F ∧ f ⊆ x ∧ ∀ c ∈ 𝒞, ¬ c ⊆ x) :
    ∑ c ∈ 𝒞, mass F wt c + ∑ x ∈ R, wt x ≤ mass F wt f := by
  classical
  unfold mass
  rw [← Finset.sum_biUnion, ← Finset.sum_union]
  · refine Finset.sum_le_sum_of_subset fun x hx => ?_
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 h
      obtain ⟨hxF, hcx⟩ := Finset.mem_filter.1 hxc
      exact Finset.mem_filter.2 ⟨hxF, (h𝒞 c hc).2.1.subset.trans hcx⟩
    · exact Finset.mem_filter.2 ⟨(hR x h).1, (hR x h).2.1⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
    exact (hR x hx').2.2 c hc (Finset.mem_filter.1 hxc).2
  · intro c hc c' hc' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨hxF, h1⟩ := Finset.mem_filter.1 hx
    exact (h𝒞 c hc).eq_of_subset hF hf (h𝒞 c' hc') hxF h1 (Finset.mem_filter.1 hx').2

/-- The points distributed among the next members are counted above them. `e c` is an extra gain at
the next member `c`. -/
theorem card_le_sum_mass {f V : Finset (Fin n)} {ψ : Fin n → Finset (Fin n)}
    (wt : Finset (Fin n) → ℕ) {𝒞 : Finset (Finset (Fin n))} (e : Finset (Fin n) → ℕ)
    (hVW : V ⊆ unc F) (hψ𝒞 : ∀ u ∈ V, ψ u ∈ 𝒞)
    (hψ : ∀ u ∈ V, Child F f (ψ u) ∧ u ∉ ψ u ∧
        ∃ z' ∈ F, ψ u ⊆ z' ∧ ∀ v ∈ V, ψ v = ψ u → v ∈ z')
    (h𝒞 : ∀ c ∈ 𝒞, Child F f c)
    (ih : ∀ c ∈ 𝒞, ∀ V' z : Finset (Fin n), z ∈ F → c ⊆ z → V' ⊆ z → V' ⊆ unc F →
      Disjoint V' c → V'.card + e c ≤ mass F wt c) :
    V.card + ∑ c ∈ 𝒞, e c ≤ ∑ c ∈ 𝒞, mass F wt c := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := ψ) (t := 𝒞) fun u hu => hψ𝒞 u hu,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  rcases (V.filter fun u => ψ u = c).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h]
    exact ih c hc ∅ c (h𝒞 c hc).1 subset_rfl (by simp) (by simp) (by simp)
  · obtain ⟨huV, rfl⟩ := Finset.mem_filter.1 hu
    obtain ⟨-, -, z', hz', h1, h2⟩ := hψ u huV
    refine ih (ψ u) hc _ z' hz' h1 (fun v hv => ?_) (fun v hv => hVW (Finset.mem_filter.1 hv).1)
      (Finset.disjoint_left.2 fun v hv hvc => ?_)
    · obtain ⟨hvV, hv⟩ := Finset.mem_filter.1 hv
      exact h2 v hvV hv
    · obtain ⟨hvV, hv⟩ := Finset.mem_filter.1 hv
      exact (hψ v hvV).2.1 (hv ▸ hvc)

/-- `x` is a member with `A ⊆ x ⊂ T`, meets `unc (dual F)`, and the next member of the way to `T`
adds only points of `unc F`. -/
def Step (F : Finset (Finset (Fin n))) (A T x : Finset (Fin n)) : Prop :=
  x ∈ F ∧ A ⊆ x ∧ ¬ Disjoint x (unc (dual F)) ∧ ∃ c, Child F x c ∧ c ⊆ T ∧ c \ x ⊆ unc F

/-- `x` counts for the tree above `A` and not for the tree below `T`. -/
def Up (F : Finset (Finset (Fin n))) (T x : Finset (Fin n)) : Prop :=
  ¬ unc F ⊆ x ∧ x ∉ maxM F ∧ ¬ InM (dual F) xᶜ ∧ (x ⊆ T → Disjoint x (unc (dual F)))

open Classical in
/-- The weights for the tree above `A`. -/
noncomputable def wtUp (F : Finset (Finset (Fin n))) (A T x : Finset (Fin n)) : ℕ :=
  (if Up F T x then 1 else 0) + (if x ∈ maxM F then 1 else 0) + if Step F A T x then 1 else 0

theorem one_le_mass {wt : Finset (Fin n) → ℕ} (hwt : ∀ z ∈ maxM F, 1 ≤ wt z)
    {f : Finset (Fin n)} (hf : f ∈ F) : 1 ≤ mass F wt f := by
  classical
  obtain ⟨z, hz, hfz⟩ := exists_maxM hf
  exact (hwt z hz).trans (Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨(mem_maxM.1 hz).1, hfz⟩))

theorem card_le_mass_up (hF : DiamondSaturated F) {A T : Finset (Fin n)} (hT : T ∈ maxM F)
    (f : Finset (Fin n)) : ∀ V z : Finset (Fin n), f ∈ F → A ⊆ f → z ∈ F → f ⊆ z → V ⊆ z →
      V ⊆ unc F → Disjoint V f → V.card ≤ mass F (wtUp F A T) f ∧
        ((∀ q, InM (dual F) qᶜ → ¬ f ⊆ q) → V.card + 1 ≤ mass F (wtUp F A T) f) := by
  classical
  have hleaf : ∀ z ∈ maxM F, 1 ≤ wtUp F A T z := fun z hz => by
    simp only [wtUp, hz, ite_true]
    omega
  induction f using WellFoundedGT.induction with
  | ind f ih =>
  intro V z hf hAf hz hfz hVz hVW hVf
  rcases V.eq_empty_or_nonempty with rfl | hV
  · exact ⟨by simp, fun _ => by simpa using one_le_mass hleaf hf⟩
  obtain ⟨g, S, ψ, hg, hgz, hSV, hS1, hSg, hψ⟩ := exists_assign hF hf hz hfz hVz hVW hVf hV
  have hcardS := Finset.card_sdiff_add_card_eq_card hSV
  obtain ⟨v, hv⟩ := hV
  have hvf := Finset.disjoint_left.1 hVf hv
  have hWf : ¬ unc F ⊆ f := fun h => hvf (h (hVW hv))
  have hfm : f ∉ maxM F := fun h => hvf ((mem_maxM.1 h).2 z hz hfz ▸ hVz hv)
  have hV₀W : V \ S ⊆ unc F := Finset.sdiff_subset.trans hVW
  set 𝒞 := insert g ((V \ S).image ψ) with h𝒞
  have hψ𝒞 : ∀ u ∈ V \ S, ψ u ∈ 𝒞 := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hu)
  have hchild : ∀ c ∈ 𝒞, Child F f c := fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hg
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      exact (hψ u hu).1
  have hself : ∀ 𝒞' : Finset (Finset (Fin n)), (∀ c ∈ 𝒞', Child F f c) → ∀ x ∈ ({f} : Finset _),
      x ∈ F ∧ f ⊆ x ∧ ∀ c ∈ 𝒞', ¬ c ⊆ x := fun 𝒞' h x hx => by
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hf, subset_rfl, fun c hc h' => not_le_of_gt (h c hc).2.1 h'⟩
  have ih1 : ∀ c, Child F f c → ∀ V' z : Finset (Fin n), z ∈ F → c ⊆ z → V' ⊆ z → V' ⊆ unc F →
      Disjoint V' c → V'.card ≤ mass F (wtUp F A T) c := fun c hc V' z' h1 h2 h3 h4 h5 =>
    (ih c hc.2.1 V' z' hc.1 (hAf.trans hc.2.1.subset) h1 h2 h3 h4 h5).1
  have ih2 : ∀ c, Child F f c → (∀ q, InM (dual F) qᶜ → ¬ c ⊆ q) → ∀ V' z : Finset (Fin n),
      z ∈ F → c ⊆ z → V' ⊆ z → V' ⊆ unc F → Disjoint V' c →
        V'.card + 1 ≤ mass F (wtUp F A T) c := fun c hc hno V' z' h1 h2 h3 h4 h5 =>
    (ih c hc.2.1 V' z' hc.1 (hAf.trans hc.2.1.subset) h1 h2 h3 h4 h5).2 hno
  by_cases hno : ∀ q, InM (dual F) qᶜ → ¬ f ⊆ q
  · -- no member of `ℋ` above `f`
    suffices V.card + 1 ≤ mass F (wtUp F A T) f from ⟨by omega, fun _ => this⟩
    have ih3 : ∀ c, Child F f c → ∀ V' z : Finset (Fin n), z ∈ F → c ⊆ z → V' ⊆ z →
        V' ⊆ unc F → Disjoint V' c → V'.card + 1 ≤ mass F (wtUp F A T) c := fun c hc =>
      ih2 c hc fun q hq h => hno q hq (hc.2.1.subset.trans h)
    by_cases hp : 1 ≤ wtUp F A T f
    · have a := card_le_sum_mass (wtUp F A T) (fun _ => 1) hV₀W hψ𝒞 hψ hchild
        fun c hc => ih3 c (hchild c hc)
      have b := sum_mass_le hF (wtUp F A T) hf hchild (hself 𝒞 hchild)
      have c : 0 < 𝒞.card := Finset.card_pos.2 ⟨g, Finset.mem_insert_self _ _⟩
      rw [← Finset.card_eq_sum_ones] at a
      rw [Finset.sum_singleton] at b
      omega
    -- `f` lies below `T` and meets `unc (dual F)`
    have hUp : ¬ Up F T f := fun h => hp (by simp only [wtUp, h, ite_true]; omega)
    have hStep : ¬ Step F A T f := fun h => hp (by simp only [wtUp, h, ite_true]; omega)
    obtain ⟨hfT, hfW⟩ : f ⊆ T ∧ ¬ Disjoint f (unc (dual F)) := by
      by_contra hcon
      exact hUp ⟨hWf, hfm, fun h => hno f h subset_rfl, fun h => by
        by_contra h'
        exact hcon ⟨h, h'⟩⟩
    obtain ⟨c, hcF, hfc, hcT, hcc⟩ := exists_child (mem_maxM.1 hT).1
      (lt_of_le_of_ne hfT fun e => hfm (e ▸ hT))
    have hc : Child F f c := ⟨hcF, hfc, hcc⟩
    have hchild' : ∀ c' ∈ insert c 𝒞, Child F f c' := fun c' h => by
      rcases Finset.mem_insert.1 h with rfl | h
      · exact hc
      · exact hchild c' h
    have a := card_le_sum_mass (wtUp F A T) (fun _ => 1) hV₀W
      (fun u hu => Finset.mem_insert_of_mem (hψ𝒞 u hu)) hψ hchild'
      fun c' h => ih3 c' (hchild' c' h)
    have b := sum_mass_le hF (wtUp F A T) hf hchild' (R := ∅) (by simp)
    rw [← Finset.card_eq_sum_ones] at a
    rw [Finset.sum_empty] at b
    by_cases hcg : c = g
    · have hS0 : S = ∅ := by
        by_contra h
        exact hStep ⟨hf, hAf, hfW, c, hc, hcT, hcg ▸
          (hSg (Finset.nonempty_iff_ne_empty.2 h)).trans hVW⟩
      have : 0 < (insert c 𝒞).card := Finset.card_pos.2 ⟨c, Finset.mem_insert_self _ _⟩
      rw [hS0, Finset.card_empty] at hcardS
      rw [hS0] at a
      omega
    · have : 1 < (insert c 𝒞).card := Finset.one_lt_card.2 ⟨c, Finset.mem_insert_self _ _, g,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hcg⟩
      omega
  -- some member `q` of `ℋ` lies above `f`
  refine ⟨?_, fun h => absurd h hno⟩
  push Not at hno
  obtain ⟨q, hq, hfq⟩ := hno
  have hfW : Disjoint f (unc (dual F)) := Finset.disjoint_left.2 fun x hx hx' =>
    Finset.mem_compl.1 (unc_subset_of_inM hF.dual hq hx') (hfq hx)
  by_cases hH : InM (dual F) fᶜ
  · by_cases hgq : ∃ q, InM (dual F) qᶜ ∧ g ⊆ q
    · obtain ⟨q', hq', hgq'⟩ := hgq
      have a := card_sdiff_le_leaves hF hH hq' hg.2.1.subset hgq'
      have b := sum_mass_le hF (wtUp F A T) hf (𝒞 := {g}) (R := leaves F f {g})
        (by simpa using hg) fun x hx => by
          obtain ⟨h1, h2, h3, -⟩ := mem_leaves.1 hx
          exact ⟨(mem_maxM.1 h1).1, h2, h3⟩
      have c : (leaves F f {g}).card ≤ ∑ x ∈ leaves F f {g}, wtUp F A T x := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun x hx => hleaf x (mem_leaves.1 hx).1
      have d := ih1 g hg (V \ g) z hz hgz (Finset.sdiff_subset.trans hVz)
        (Finset.sdiff_subset.trans hVW) Finset.sdiff_disjoint
      have e : V ∩ g ⊆ g \ f := fun x hx => Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).2,
        Finset.disjoint_left.1 hVf (Finset.mem_inter.1 hx).1⟩
      have e := Finset.card_le_card e
      have h5 := Finset.card_sdiff_add_card_inter V g
      rw [Finset.sum_singleton] at b
      omega
    · push Not at hgq
      have a := card_le_sum_mass (wtUp F A T) (fun c => if c = g then 1 else 0) hV₀W hψ𝒞 hψ hchild
        fun c hc V' z' h1 h2 h3 h4 h5 => by
          by_cases hcg : c = g
          · subst hcg
            simpa using ih2 c hg hgq V' z' h1 h2 h3 h4 h5
          · simpa [hcg] using ih1 c (hchild c hc) V' z' h1 h2 h3 h4 h5
      have b := sum_mass_le hF (wtUp F A T) hf hchild (R := ∅) (by simp)
      rw [Finset.sum_ite_eq' 𝒞 g, ite_eq_left (Finset.mem_insert_self _ _)] at a
      rw [Finset.sum_empty] at b
      omega
  · have hp : 1 ≤ wtUp F A T f := by
      have : Up F T f := ⟨hWf, hfm, hH, fun _ => hfW⟩
      simp only [wtUp, this, ite_true]
      omega
    have a := card_le_sum_mass (wtUp F A T) (fun _ => 0) hV₀W hψ𝒞 hψ hchild
      fun c hc => ih1 c (hchild c hc)
    have b := sum_mass_le hF (wtUp F A T) hf hchild (hself 𝒞 hchild)
    rw [Finset.sum_const_zero] at a
    rw [Finset.sum_singleton] at b
    omega

/-- `x` is a next member above a `Step`, reached by adding points of `unc F` that are not all in
`unc (dual F)`. -/
def Top (F : Finset (Finset (Fin n))) (A T x : Finset (Fin n)) : Prop :=
  ∃ x₀ ∈ F, A ⊆ x₀ ∧ ¬ Disjoint x₀ (unc (dual F)) ∧ Child F x₀ x ∧ x ⊆ T ∧ x \ x₀ ⊆ unc F ∧
    ¬ x \ x₀ ⊆ unc (dual F)

/-- The complement of `y` is a member that meets `unc (dual F)`, is not minimal and not a `Top`. -/
def Down (F : Finset (Finset (Fin n))) (A T y : Finset (Fin n)) : Prop :=
  ¬ unc (dual F) ⊆ y ∧ y ∉ maxM (dual F) ∧ ¬ Top F A T yᶜ

end DiamondSaturation
