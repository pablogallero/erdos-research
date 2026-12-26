module
public import ErdosResearch.DiamondInterior
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The members above one minimal member of an interior diamond-saturated family

`F` is a diamond-saturated family of subsets of `[n]` that contains neither `∅` nor `[n]`. Ivan and
Jaffe conjecture `|F| ≥ 2n - c`. This file proves bounds that give `3n/2` in part of the cases;
`ErdosResearch.DiamondInteriorCut` has the general bound.

Notation: `𝒜` are the minimal members, `𝒵` the maximal ones, `ℳ` the middle sets over the maximal
bottoms, `ℋ` the dual of `ℳ`, `W = unc F` the points in no minimal member, `W'` the points in all
maximal members, `w = |W|`, `w' = |W'|`.

* `card_le_card_nodes`: if `f ∈ F` and `V ⊆ W \ f` lie together in a member, at least `|V|` members
  contain `f`, do not contain `V` and are not maximal.
* `add_card_maxM_le`, `add_card_famA_le`: `|F| ≥ n + |𝒵|` and `|F| ≥ n + |𝒜|`, if no member is both
  minimal and maximal (otherwise `|F| ≥ 2n + 1`).
* `three_mul_add_two_le_of_inM_inM`: `|F| ≥ 3n/2 + 1` if `ℳ ∩ ℋ` is not empty.
* `card_le_card_nodesN`: the first statement without counting the members of `ℋ`. The maximal
  members above `f` that contain a member of `ℋ` make up for them.
* `three_mul_add_one_le`: `2|F| ≥ 3n + 1 - min w w'`, always.

**Idea.** The members above `f` form a tree: two of them inside one member are comparable
(`comparable`). Go from `f` to its next member `g` on the way to a member that contains `V`. The
points of `V` outside `g` are counted above `g`. For the points of `V` inside `g`, except one,
saturation gives other branches at `f`: if `f ∪ U` is strictly inside `g`, some member above `f` is
incomparable to it (`exists_incomparable_above`), so the branch of that member misses a point of
`U`. The point left out is counted by `f` itself.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

theorem notMem_of_unc {i : Fin n} (hi : i ∈ unc F) {A : Finset (Fin n)} (hA : InA F A) : i ∉ A := by
  classical
  exact fun h => (Finset.mem_filter.1 hi).2 ⟨A, mem_famA.2 hA, h⟩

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
/-- The maximal members. -/
noncomputable def maxM (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter fun z => ∀ z' ∈ F, z ⊆ z' → z' = z

theorem mem_maxM {z : Finset (Fin n)} : z ∈ maxM F ↔ z ∈ F ∧ ∀ z' ∈ F, z ⊆ z' → z' = z := by
  classical
  simp [maxM]

theorem unc_subset_of_inM (hF : DiamondSaturated F) {P : Finset (Fin n)} (hP : InM F P) :
    unc F ⊆ P := by
  obtain ⟨-, B, hB, q, -, r, -, h⟩ := hP
  exact (hB.unc_subset hF).trans h.1.subset

theorem mem_maxM_iff {z : Finset (Fin n)} : z ∈ maxM F ↔ InA (dual F) zᶜ := by
  rw [mem_maxM, InA, compl_mem_dual]
  refine and_congr_right fun _ => ⟨fun h X hX hXz => ?_, fun h z' hz' hzz => ?_⟩
  · have := h Xᶜ (mem_dual.1 hX) (by simpa using compl_le_compl hXz)
    rw [← this, compl_compl]
  · exact compl_injective (h z'ᶜ (compl_mem_dual.2 hz') (compl_le_compl hzz))

theorem card_maxM : (maxM F).card = (famA (dual F)).card := by
  rw [← card_dual (famA (dual F))]
  congr 1
  ext z
  rw [mem_maxM_iff, mem_dual, mem_famA]

theorem exists_maxM {p : Finset (Fin n)} (hp : p ∈ F) : ∃ z ∈ maxM F, p ⊆ z := by
  obtain ⟨z, hpz, hz⟩ := F.exists_le_maximal hp
  exact ⟨z, mem_maxM.2 ⟨hz.prop, fun z' h' hle => le_antisymm (hz.le_of_ge h' hle) hle⟩, hpz⟩

theorem notMem_of_maxM (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {z : Finset (Fin n)}
    (hz : z ∈ maxM F) : z ∈ F ∧ z ∉ famA F ∧ z ∉ famM F :=
  ⟨(mem_maxM.1 hz).1, fun h => hiso z (mem_famA.1 h) (mem_maxM_iff.1 hz),
    fun h => not_inA_dual_of_inM (mem_famM.1 h) (mem_maxM_iff.1 hz)⟩

/-- One more than `card_lower` when `unc F` is not empty. -/
theorem card_lower' (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    n + 1 ≤ (famA F ∪ famM F).card + max 1 (unc F).card := by
  classical
  by_cases hdis : Disjoint (famA F) (famM F)
  · obtain ⟨l, r, hp⟩ := exists_peel (famA F)
    have hne : (famM F).Nonempty := by
      obtain ⟨-, P, -, -, -, -, hP, -⟩ := exists_two_inA hF h0
      exact ⟨P, mem_famM.2 hP⟩
    have := count_all hp (unc F) (fun x hx => by simpa [unc] using hx)
      (fun x hx _ => hasPair hF hp hx) hne
    rw [Finset.card_union_of_disjoint hdis]
    omega
  · rw [Finset.disjoint_left] at hdis
    push Not at hdis
    obtain ⟨A, hA, hM⟩ := hdis
    have := card_of_inA_inM hF (mem_famA.1 hA) (mem_famM.1 hM)
    omega

open Classical in
/-- The members that contain `f`, do not contain `V`, and are not maximal. -/
noncomputable def nodes (F : Finset (Finset (Fin n))) (f V : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  F.filter fun p => f ⊆ p ∧ ¬ V ⊆ p ∧ p ∉ maxM F

theorem mem_nodes {f V p : Finset (Fin n)} :
    p ∈ nodes F f V ↔ p ∈ F ∧ f ⊆ p ∧ ¬ V ⊆ p ∧ p ∉ maxM F := by
  classical
  simp [nodes]

/-- Between a member and a larger one there is a next member. -/
theorem exists_child {f d : Finset (Fin n)} (hd : d ∈ F) (hfd : f ⊂ d) :
    ∃ g ∈ F, f ⊂ g ∧ g ⊆ d ∧ ∀ q ∈ F, f ⊂ q → ¬ q ⊂ g := by
  classical
  obtain ⟨g, hgd, hg⟩ := (F.filter fun g => f ⊂ g).exists_le_minimal
    (Finset.mem_filter.2 ⟨hd, hfd⟩)
  obtain ⟨hgF, hfg⟩ := Finset.mem_filter.1 hg.prop
  exact ⟨g, hgF, hfg, hgd, fun q hq hfq hqg =>
    not_le_of_gt hqg (hg.le_of_le (Finset.mem_filter.2 ⟨hq, hfq⟩) hqg.subset)⟩

/-- **The members above `f`.** Let `V` be a set of points of `unc F` outside `f`, such that `f` and
`V` lie together in a member. Then at least `|V|` members contain `f`, do not contain `V`, and are
not maximal. -/
theorem card_le_card_nodes (hF : DiamondSaturated F) (f : Finset (Fin n)) :
    ∀ V z : Finset (Fin n), f ∈ F → z ∈ F → f ⊆ z → V ⊆ z → V ⊆ unc F → Disjoint V f →
      V.card ≤ (nodes F f V).card := by
  classical
  induction f using WellFoundedGT.induction with
  | ind f ih =>
  -- the members above `f` outside the branch of one child `g` of `f`
  have inner : ∀ g ∈ F, f ∈ F → (∀ q ∈ F, f ⊂ q → ¬ q ⊂ g) → ∀ U : Finset (Fin n), f ∪ U ⊂ g →
      U ⊆ unc F → Disjoint U f → U.card ≤ ((nodes F f U).erase f).card := by
    intro g hg hf hchild U
    induction U using Finset.strongInduction with
    | H U ihU =>
    intro hUg hUW hUf
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    have hfS : f ⊂ f ∪ U := lt_of_le_of_ne Finset.subset_union_left fun e =>
      Finset.disjoint_left.1 hUf hu (e ▸ Finset.mem_union_right f hu)
    have hS : f ∪ U ∉ F := fun h => hchild _ h hfS hUg
    obtain ⟨d, hd, z', hz', hfd, hdz, hSz, -, hSd⟩ := exists_incomparable_above hF hf hfS
      (fun x hx => hUW ((Finset.mem_union.1 (Finset.mem_sdiff.1 hx).1).resolve_left
        (Finset.mem_sdiff.1 hx).2)) hS hg hUg.subset
    obtain ⟨g', hg', hfg', hgd', -⟩ := exists_child hd hfd
    have hUg' : ¬ U ⊆ g' := fun h => hSd (Finset.union_subset hfd.subset (h.trans hgd'))
    have h1 := ih g' hfg' (U \ g') z' hg' hz' (hgd'.trans hdz.subset)
      (Finset.sdiff_subset.trans (Finset.subset_union_right.trans hSz.subset))
      (Finset.sdiff_subset.trans hUW) Finset.sdiff_disjoint
    have h2 := ihU (U ∩ g') (lt_of_le_of_ne Finset.inter_subset_left fun e =>
        hUg' (Finset.inter_eq_left.1 e))
      (lt_of_le_of_lt (Finset.union_subset_union_right Finset.inter_subset_left) hUg)
      (Finset.inter_subset_left.trans hUW) (Finset.disjoint_of_subset_left Finset.inter_subset_left
        hUf)
    have h3 : Disjoint (nodes F g' (U \ g')) ((nodes F f (U ∩ g')).erase f) :=
      Finset.disjoint_left.2 fun p hp hp' => (mem_nodes.1 (Finset.mem_of_mem_erase hp')).2.2.1
        (Finset.inter_subset_right.trans (mem_nodes.1 hp).2.1)
    have h4 : nodes F g' (U \ g') ∪ (nodes F f (U ∩ g')).erase f ⊆ (nodes F f U).erase f := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
        exact Finset.mem_erase.2 ⟨(hfg'.trans_subset b).ne', mem_nodes.2 ⟨a, hfg'.subset.trans b,
          fun h => c (Finset.sdiff_subset.trans h), e⟩⟩
      · obtain ⟨hpf, hp⟩ := Finset.mem_erase.1 hp
        obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
        exact Finset.mem_erase.2 ⟨hpf, mem_nodes.2 ⟨a, b,
          fun h => c (Finset.inter_subset_left.trans h), e⟩⟩
    have h4 := Finset.card_le_card h4
    rw [Finset.card_union_of_disjoint h3] at h4
    have h5 := Finset.card_sdiff_add_card_inter U g'
    omega
  intro V z hf hz hfz hVz hVW hVf
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have hvf := Finset.disjoint_left.1 hVf hv
  have hfz' : f ⊂ z := lt_of_le_of_ne hfz fun e => hvf (e ▸ hVz hv)
  obtain ⟨g, hg, hfg, hgz, hchild⟩ := exists_child hz hfz'
  have h1 := ih g hfg (V \ g) z hg hz hgz (Finset.sdiff_subset.trans hVz)
    (Finset.sdiff_subset.trans hVW) Finset.sdiff_disjoint
  have hsub : nodes F g (V \ g) ⊆ nodes F f V := fun p hp => by
    obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
    exact mem_nodes.2 ⟨a, hfg.subset.trans b, fun h => c (Finset.sdiff_subset.trans h), e⟩
  have h5 := Finset.card_sdiff_add_card_inter V g
  rcases (V ∩ g).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · have := Finset.card_le_card hsub
    rw [he, Finset.card_empty] at h5
    omega
  set U := (V ∩ g).erase j with hU
  have hUV : U ⊆ V := (Finset.erase_subset _ _).trans Finset.inter_subset_left
  have hUg : U ⊆ g := (Finset.erase_subset _ _).trans Finset.inter_subset_right
  obtain ⟨hjV, hjg⟩ := Finset.mem_inter.1 hj
  have hjS : j ∉ f ∪ U := fun h => (Finset.mem_union.1 h).elim (Finset.disjoint_left.1 hVf hjV)
    (Finset.notMem_erase j _)
  have h2 := inner g hg hf hchild U
    (lt_of_le_of_ne (Finset.union_subset hfg.subset hUg) fun e => hjS (e ▸ hjg))
    (hUV.trans hVW) (Finset.disjoint_of_subset_left hUV hVf)
  have h6 : U.card + 1 = (V ∩ g).card := Finset.card_erase_add_one hj
  have hfV : f ∈ nodes F f V := mem_nodes.2 ⟨hf, subset_rfl, fun h => hvf (h hv), fun h =>
    hfz'.ne ((mem_maxM.1 h).2 z hz hfz).symm⟩
  have h3 : Disjoint (nodes F g (V \ g)) ((nodes F f U).erase f) :=
    Finset.disjoint_left.2 fun p hp hp' => (mem_nodes.1 (Finset.mem_of_mem_erase hp')).2.2.1
      (hUg.trans (mem_nodes.1 hp).2.1)
  have h4 : nodes F g (V \ g) ∪ (nodes F f U).erase f ⊆ (nodes F f V).erase f := by
    refine Finset.union_subset (fun p hp => Finset.mem_erase.2
      ⟨(hfg.trans_subset (mem_nodes.1 hp).2.1).ne', hsub hp⟩) fun p hp => ?_
    obtain ⟨hpf, hp⟩ := Finset.mem_erase.1 hp
    obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
    exact Finset.mem_erase.2 ⟨hpf, mem_nodes.2 ⟨a, b, fun h => c (hUV.trans h), e⟩⟩
  have h4 := Finset.card_le_card h4
  rw [Finset.card_union_of_disjoint h3] at h4
  have h7 := Finset.card_erase_add_one hfV
  omega

/-- **The number of maximal members.** If no member is both minimal and maximal, a family with
`n + k` members has at most `k` maximal ones. -/
theorem add_card_maxM_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) : n + (maxM F).card ≤ F.card := by
  classical
  obtain ⟨-, P, -, -, -, -, hP, -⟩ := exists_two_inA hF h0
  obtain ⟨A, hA, hAP⟩ := exists_inA hP.1
  have hWA : Disjoint (unc F) A := Finset.disjoint_left.2 fun x hx hxA =>
    (Finset.mem_filter.1 hx).2 ⟨A, mem_famA.2 hA, hxA⟩
  have h1 := card_le_card_nodes hF A (unc F) P hA.1 hP.1 hAP (unc_subset_of_inM hF hP) subset_rfl
    hWA
  have h2 := card_lower' hF h0
  have hd1 : Disjoint (famA F ∪ famM F) (maxM F) := Finset.disjoint_left.2 fun p hp hp' =>
    (Finset.mem_union.1 hp).elim (notMem_of_maxM hiso hp').2.1 (notMem_of_maxM hiso hp').2.2
  have hd2 : Disjoint ((famA F ∪ famM F) ∪ maxM F) ((nodes F A (unc F)).erase A) := by
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨hpA, hp'⟩ := Finset.mem_erase.1 hp'
    obtain ⟨-, hAp, hWp, hpm⟩ := mem_nodes.1 hp'
    rcases Finset.mem_union.1 hp with hp | hp
    · rcases Finset.mem_union.1 hp with hp | hp
      · exact hpA ((mem_famA.1 hp).2 A hA.1 hAp).symm
      · exact hWp (unc_subset_of_inM hF (mem_famM.1 hp))
    · exact hpm hp
  have h3 : ((famA F ∪ famM F) ∪ maxM F) ∪ (nodes F A (unc F)).erase A ⊆ F := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (fun p hp => (mem_famA.1 hp).1) fun p hp => (mem_famM.1 hp).1)
      fun p hp => (mem_maxM.1 hp).1) fun p hp => (mem_nodes.1 (Finset.mem_of_mem_erase hp)).1
  have h3 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at h3
  have h4 := Finset.pred_card_le_card_erase (s := nodes F A (unc F)) (a := A)
  omega

/-- The same for the minimal members. -/
theorem add_card_famA_le (hF : DiamondSaturated F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) : n + (famA F).card ≤ F.card := by
  have := add_card_maxM_le hF.dual (by simpa [mem_dual] using h1) fun A hA hA' =>
    hiso Aᶜ (by rwa [dual_dual] at hA') (by rwa [compl_compl])
  rwa [card_maxM, dual_dual, card_dual] at this

/-- **The case of a common middle set.** If some member is in `ℳ` and in `ℋ`, then
`|F| ≥ 3n/2 + 1`. -/
theorem three_mul_add_two_le_of_inM_inM (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (h1 : Finset.univ ∉ F) {P : Finset (Fin n)} (hP : InM F P) (hP' : InM (dual F) Pᶜ) :
    3 * n + 2 ≤ 2 * F.card := by
  classical
  by_cases hiso : ∃ A, InA F A ∧ InA (dual F) Aᶜ
  · obtain ⟨A, hA, hA'⟩ := hiso
    have := two_mul_add_one_le_of_isolated hF hA hA'
    have := hF.card_ge_add_two h0 h1
    omega
  push Not at hiso
  have a := add_card_maxM_le hF h0 hiso
  have b := add_card_famA_le hF h1 hiso
  have c := card_famA_add_card_famA hF hP hP'
  rw [card_maxM] at a
  omega

/-! ### Members outside `ℋ` -/

open Classical in
/-- The members of `nodes F f V` that are not in `ℋ`. -/
noncomputable def nodesN (F : Finset (Finset (Fin n))) (f V : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (nodes F f V).filter fun p => ¬ InM (dual F) pᶜ

theorem mem_nodesN {f V p : Finset (Fin n)} :
    p ∈ nodesN F f V ↔ p ∈ nodes F f V ∧ ¬ InM (dual F) pᶜ := by
  classical
  simp [nodesN]

open Classical in
/-- The maximal members that contain `f` and some member of `ℋ`, but no member of `𝒢`. -/
noncomputable def leaves (F : Finset (Finset (Fin n))) (f : Finset (Fin n))
    (𝒢 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (maxM F).filter fun z => f ⊆ z ∧ (∀ g ∈ 𝒢, ¬ g ⊆ z) ∧ ∃ q, InM (dual F) qᶜ ∧ q ⊆ z

theorem mem_leaves {f z : Finset (Fin n)} {𝒢 : Finset (Finset (Fin n))} :
    z ∈ leaves F f 𝒢 ↔
      z ∈ maxM F ∧ f ⊆ z ∧ (∀ g ∈ 𝒢, ¬ g ⊆ z) ∧ ∃ q, InM (dual F) qᶜ ∧ q ⊆ z := by
  classical
  simp [leaves]

/-- For a member `q` of `ℋ` there are different maximal members `ζ y`, one for each `y ∈ q`, that
contain all points of `q` except `y`. -/
theorem exists_miss (hF : DiamondSaturated F) {q : Finset (Fin n)} (hq : InM (dual F) qᶜ) :
    ∃ ζ : Fin n → Finset (Fin n), (∀ y ∈ q, ζ y ∈ maxM F ∧ y ∉ ζ y ∧ q.erase y ⊆ ζ y) ∧
      Set.InjOn ζ q := by
  classical
  obtain ⟨-, C, hC, _, -, _, -, h⟩ := hq
  have hqC : ∀ x ∈ q, x ∉ C := fun x hx hxC => Finset.mem_compl.1 (h.1.subset hxC) hx
  have key : ∀ y ∈ q, ∃ z, z ∈ maxM F ∧ y ∉ z ∧ q.erase y ⊆ z := fun y hy => by
    obtain ⟨A, hA, hyA, hAC⟩ := hC.exists_inA hF.dual (hqC y hy)
    refine ⟨Aᶜ, mem_maxM_iff.2 (by rwa [compl_compl]), by simpa using hyA, fun x hx => ?_⟩
    obtain ⟨hxy, hxq⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_compl.2 fun hxA => (Finset.mem_insert.1 (hAC hxA)).elim hxy (hqC x hxq)
  choose! ζ hζ using key
  refine ⟨ζ, hζ, fun y hy y' hy' e => ?_⟩
  by_contra hne
  exact (hζ y hy).2.1 (e ▸ (hζ y' hy').2.2 (Finset.mem_erase.2 ⟨hne, hy⟩))

/-- Below a member `q` of `ℋ`: if `f ⊆ g ⊆ q` and `f` is in `ℋ` too, each point of `g \ f` gives a
different maximal member that contains `f` and not `g`. -/
theorem card_sdiff_le_leaves (hF : DiamondSaturated F) {f g q : Finset (Fin n)}
    (hf : InM (dual F) fᶜ) (hq : InM (dual F) qᶜ) (hfg : f ⊆ g) (hgq : g ⊆ q) :
    (g \ f).card ≤ (leaves F f {g}).card := by
  classical
  obtain ⟨ζ, hζ, hinj⟩ := exists_miss hF hq
  refine Finset.card_le_card_of_injOn ζ (fun y hy => ?_) (hinj.mono fun y hy =>
    hgq (Finset.mem_sdiff.1 (Finset.mem_coe.1 hy)).1)
  obtain ⟨hyg, hyf⟩ := Finset.mem_sdiff.1 hy
  obtain ⟨h1, h2, h3⟩ := hζ y (hgq hyg)
  have h4 : f ⊆ ζ y := fun x hx => h3 (Finset.mem_erase.2 ⟨fun e => hyf (e ▸ hx), hgq (hfg hx)⟩)
  refine mem_leaves.2 ⟨h1, h4, fun g' hg' h => ?_, f, hf, h4⟩
  rw [Finset.mem_singleton] at hg'
  exact h2 (h (hg' ▸ hyg))

/-- **The members above `f` that are not in `ℋ`.** As `card_le_card_nodes`, but the members of `ℋ`
are not counted. The maximal members above `f` make up for them. -/
theorem card_le_card_nodesN (hF : DiamondSaturated F) (f : Finset (Fin n)) :
    ∀ V z : Finset (Fin n), f ∈ F → z ∈ F → f ⊆ z → V ⊆ z → V ⊆ unc F → Disjoint V f →
      V.card ≤ (nodesN F f V).card + (leaves F f ∅).card := by
  classical
  induction f using WellFoundedGT.induction with
  | ind f ih =>
  have inner : ∀ U : Finset (Fin n), ∀ 𝒢 : Finset (Finset (Fin n)), f ∈ F →
      (∀ g ∈ 𝒢, g ∈ F ∧ f ⊂ g ∧ U ⊆ g ∧ ∀ q ∈ F, f ⊂ q → ¬ q ⊂ g) → (∃ g ∈ 𝒢, f ∪ U ⊂ g) →
      U ⊆ unc F → Disjoint U f →
      U.card ≤ ((nodesN F f U).erase f).card + (leaves F f 𝒢).card := by
    intro U
    induction U using Finset.strongInduction with
    | H U ihU =>
    intro 𝒢 hf h𝒢 hex hUW hUf
    obtain ⟨g, hg𝒢, hUg⟩ := hex
    obtain ⟨hg, -, -, hchild⟩ := h𝒢 g hg𝒢
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    have hfS : f ⊂ f ∪ U := lt_of_le_of_ne Finset.subset_union_left fun e =>
      Finset.disjoint_left.1 hUf hu (e ▸ Finset.mem_union_right f hu)
    have hS : f ∪ U ∉ F := fun h => hchild _ h hfS hUg
    obtain ⟨d, hd, z', hz', hfd, hdz, hSz, -, hSd⟩ := exists_incomparable_above hF hf hfS
      (fun x hx => hUW ((Finset.mem_union.1 (Finset.mem_sdiff.1 hx).1).resolve_left
        (Finset.mem_sdiff.1 hx).2)) hS hg hUg.subset
    obtain ⟨g', hg', hfg', hgd', hchild'⟩ := exists_child hd hfd
    have hUg' : ¬ U ⊆ g' := fun h => hSd (Finset.union_subset hfd.subset (h.trans hgd'))
    -- no maximal member contains `g'` and a member of `𝒢`
    have hsep : ∀ g₁ ∈ 𝒢, ∀ z₁ ∈ F, g' ⊆ z₁ → ¬ g₁ ⊆ z₁ := fun g₁ h₁ z₁ hz₁ hgz hgz' => by
      obtain ⟨a, b, c, e⟩ := h𝒢 g₁ h₁
      rcases comparable hF hf hg' a hz₁ hfg'.subset b.subset hgz hgz' with h | h
      · rcases eq_or_ne g' g₁ with rfl | hne
        · exact hUg' c
        · exact e g' hg' hfg' (lt_of_le_of_ne h hne)
      · exact hUg' (c.trans h)
    have h1 := ih g' hfg' (U \ g') z' hg' hz' (hgd'.trans hdz.subset)
      (Finset.sdiff_subset.trans (Finset.subset_union_right.trans hSz.subset))
      (Finset.sdiff_subset.trans hUW) Finset.sdiff_disjoint
    have h2 := ihU (U ∩ g') (lt_of_le_of_ne Finset.inter_subset_left fun e =>
        hUg' (Finset.inter_eq_left.1 e)) (insert g' 𝒢) hf
      (fun g₁ h₁ => by
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact ⟨hg', hfg', Finset.inter_subset_right, hchild'⟩
        · obtain ⟨a, b, c, e⟩ := h𝒢 g₁ h₁
          exact ⟨a, b, Finset.inter_subset_left.trans c, e⟩)
      ⟨g, Finset.mem_insert_of_mem hg𝒢,
        lt_of_le_of_lt (Finset.union_subset_union_right Finset.inter_subset_left) hUg⟩
      (Finset.inter_subset_left.trans hUW) (Finset.disjoint_of_subset_left Finset.inter_subset_left
        hUf)
    have h3 : Disjoint (nodesN F g' (U \ g')) ((nodesN F f (U ∩ g')).erase f) :=
      Finset.disjoint_left.2 fun p hp hp' =>
        (mem_nodes.1 (mem_nodesN.1 (Finset.mem_of_mem_erase hp')).1).2.2.1
          (Finset.inter_subset_right.trans (mem_nodes.1 (mem_nodesN.1 hp).1).2.1)
    have h4 : nodesN F g' (U \ g') ∪ (nodesN F f (U ∩ g')).erase f ⊆ (nodesN F f U).erase f := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨hp, hpH⟩ := mem_nodesN.1 hp
        obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
        exact Finset.mem_erase.2 ⟨(hfg'.trans_subset b).ne', mem_nodesN.2 ⟨mem_nodes.2 ⟨a,
          hfg'.subset.trans b, fun h => c (Finset.sdiff_subset.trans h), e⟩, hpH⟩⟩
      · obtain ⟨hpf, hp⟩ := Finset.mem_erase.1 hp
        obtain ⟨hp, hpH⟩ := mem_nodesN.1 hp
        obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
        exact Finset.mem_erase.2 ⟨hpf, mem_nodesN.2 ⟨mem_nodes.2 ⟨a, b,
          fun h => c (Finset.inter_subset_left.trans h), e⟩, hpH⟩⟩
    have h4 := Finset.card_le_card h4
    rw [Finset.card_union_of_disjoint h3] at h4
    have h5 : Disjoint (leaves F g' ∅) (leaves F f (insert g' 𝒢)) :=
      Finset.disjoint_left.2 fun z₁ hz₁ hz₂ =>
        (mem_leaves.1 hz₂).2.2.1 g' (Finset.mem_insert_self _ _) (mem_leaves.1 hz₁).2.1
    have h6 : leaves F g' ∅ ∪ leaves F f (insert g' 𝒢) ⊆ leaves F f 𝒢 := by
      intro z₁ hz₁
      rcases Finset.mem_union.1 hz₁ with h | h
      · obtain ⟨a, b, -, e⟩ := mem_leaves.1 h
        exact mem_leaves.2 ⟨a, hfg'.subset.trans b, fun g₁ h₁ =>
          hsep g₁ h₁ z₁ (mem_maxM.1 a).1 b, e⟩
      · obtain ⟨a, b, c, e⟩ := mem_leaves.1 h
        exact mem_leaves.2 ⟨a, b, fun g₁ h₁ => c g₁ (Finset.mem_insert_of_mem h₁), e⟩
    have h6 := Finset.card_le_card h6
    rw [Finset.card_union_of_disjoint h5] at h6
    have h7 := Finset.card_sdiff_add_card_inter U g'
    omega
  intro V z hf hz hfz hVz hVW hVf
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have hvf := Finset.disjoint_left.1 hVf hv
  have hfz' : f ⊂ z := lt_of_le_of_ne hfz fun e => hvf (e ▸ hVz hv)
  obtain ⟨g, hg, hfg, hgz, hchild⟩ := exists_child hz hfz'
  have hVg : V \ g ⊆ unc F := Finset.sdiff_subset.trans hVW
  have h1 := ih g hfg (V \ g) z hg hz hgz (Finset.sdiff_subset.trans hVz) hVg
    Finset.sdiff_disjoint
  have hsub : nodesN F g (V \ g) ⊆ nodesN F f V := fun p hp => by
    obtain ⟨hp, hpH⟩ := mem_nodesN.1 hp
    obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
    exact mem_nodesN.2 ⟨mem_nodes.2 ⟨a, hfg.subset.trans b,
      fun h => c (Finset.sdiff_subset.trans h), e⟩, hpH⟩
  have h5 := Finset.card_sdiff_add_card_inter V g
  -- the maximal members above `g` and the others
  have l1 : Disjoint (leaves F g ∅) (leaves F f {g}) := Finset.disjoint_left.2 fun z₁ hz₁ hz₂ =>
    (mem_leaves.1 hz₂).2.2.1 g (Finset.mem_singleton_self g) (mem_leaves.1 hz₁).2.1
  have l2 : leaves F g ∅ ∪ leaves F f {g} ⊆ leaves F f ∅ := by
    intro z₁ hz₁
    rcases Finset.mem_union.1 hz₁ with h | h
    · obtain ⟨a, b, -, e⟩ := mem_leaves.1 h
      exact mem_leaves.2 ⟨a, hfg.subset.trans b, by simp, e⟩
    · obtain ⟨a, b, -, e⟩ := mem_leaves.1 h
      exact mem_leaves.2 ⟨a, b, by simp, e⟩
  have l2 := Finset.card_le_card l2
  rw [Finset.card_union_of_disjoint l1] at l2
  rcases (V ∩ g).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · have := Finset.card_le_card hsub
    rw [he, Finset.card_empty] at h5
    omega
  by_cases hH : InM (dual F) fᶜ ∧ ∃ q, InM (dual F) qᶜ ∧ g ⊆ q
  · obtain ⟨hfH, q, hq, hgq⟩ := hH
    have a1 := card_sdiff_le_leaves hF hfH hq hfg.subset hgq
    have a2 : V ∩ g ⊆ g \ f := fun x hx => Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).2,
      Finset.disjoint_left.1 hVf (Finset.mem_inter.1 hx).1⟩
    have a2 := Finset.card_le_card a2
    have a3 := Finset.card_le_card hsub
    omega
  set U := (V ∩ g).erase j with hU
  have hUV : U ⊆ V := (Finset.erase_subset _ _).trans Finset.inter_subset_left
  have hUg : U ⊆ g := (Finset.erase_subset _ _).trans Finset.inter_subset_right
  obtain ⟨hjV, hjg⟩ := Finset.mem_inter.1 hj
  have hjS : j ∉ f ∪ U := fun h => (Finset.mem_union.1 h).elim (Finset.disjoint_left.1 hVf hjV)
    (Finset.notMem_erase j _)
  have h2 := inner U {g} hf (fun g₁ h₁ => by
      rw [Finset.mem_singleton] at h₁
      subst h₁
      exact ⟨hg, hfg, hUg, hchild⟩)
    ⟨g, Finset.mem_singleton_self g,
      lt_of_le_of_ne (Finset.union_subset hfg.subset hUg) fun e => hjS (e ▸ hjg)⟩
    (hUV.trans hVW) (Finset.disjoint_of_subset_left hUV hVf)
  have h6 : U.card + 1 = (V ∩ g).card := Finset.card_erase_add_one hj
  have h3 : Disjoint (nodesN F g (V \ g)) ((nodesN F f U).erase f) :=
    Finset.disjoint_left.2 fun p hp hp' =>
      (mem_nodes.1 (mem_nodesN.1 (Finset.mem_of_mem_erase hp')).1).2.2.1
        (hUg.trans (mem_nodes.1 (mem_nodesN.1 hp).1).2.1)
  have h4 : nodesN F g (V \ g) ∪ (nodesN F f U).erase f ⊆ (nodesN F f V).erase f := by
    refine Finset.union_subset (fun p hp => Finset.mem_erase.2
      ⟨(hfg.trans_subset (mem_nodes.1 (mem_nodesN.1 hp).1).2.1).ne', hsub hp⟩) fun p hp => ?_
    obtain ⟨hpf, hp⟩ := Finset.mem_erase.1 hp
    obtain ⟨hp, hpH⟩ := mem_nodesN.1 hp
    obtain ⟨a, b, c, e⟩ := mem_nodes.1 hp
    exact Finset.mem_erase.2 ⟨hpf, mem_nodesN.2 ⟨mem_nodes.2 ⟨a, b,
      fun h => c (hUV.trans h), e⟩, hpH⟩⟩
  have h4 := Finset.card_le_card h4
  rw [Finset.card_union_of_disjoint h3] at h4
  by_cases hfH : InM (dual F) fᶜ
  · -- no member of `ℋ` above `g`: all members above `g` count, and one maximal member is left over
    have hno : ∀ q, InM (dual F) qᶜ → ¬ g ⊆ q := fun q hq hgq => hH ⟨hfH, q, hq, hgq⟩
    have b1 := card_le_card_nodes hF g (V \ g) z hg hz hgz (Finset.sdiff_subset.trans hVz) hVg
      Finset.sdiff_disjoint
    have b2 : nodes F g (V \ g) ⊆ nodesN F g (V \ g) := fun p hp =>
      mem_nodesN.2 ⟨hp, fun h => hno p h (mem_nodes.1 hp).2.1⟩
    have b2 := Finset.card_le_card b2
    obtain ⟨z₁, hz₁, hzz⟩ := exists_maxM hz
    have b3 : 0 < (leaves F g ∅).card :=
      Finset.card_pos.2 ⟨z₁, mem_leaves.2 ⟨hz₁, hgz.trans hzz, by simp, f, hfH,
        hfg.subset.trans (hgz.trans hzz)⟩⟩
    have b4 := Finset.card_le_card (Finset.erase_subset f (nodesN F f V))
    omega
  · have hfV : f ∈ nodesN F f V := mem_nodesN.2 ⟨mem_nodes.2 ⟨hf, subset_rfl,
      fun h => hvf (h hv), fun h => hfz'.ne ((mem_maxM.1 h).2 z hz hfz).symm⟩, hfH⟩
    have h7 := Finset.card_erase_add_one hfV
    omega

/-! ### The count -/

/-- Extra members. Let `A` be a minimal member that lies together with `V ⊆ unc F` in a member. Then
there are at least `|V| - 1 - ℓ` members above `A` that do not contain `V` and are not minimal, not
maximal, not in `ℳ` and not in `ℋ`, where `ℓ` counts the maximal members above `A` and above some
member of `ℋ`. -/
theorem exists_extra (hF : DiamondSaturated F) {A P V : Finset (Fin n)} (hA : InA F A) (hP : P ∈ F)
    (hAP : A ⊆ P) (hVP : V ⊆ P) (hVW : V ⊆ unc F) : ∃ 𝒩 ⊆ F,
      V.card ≤ 𝒩.card + 1 + (leaves F A ∅).card ∧
      ∀ p ∈ 𝒩, (A ⊆ p ∧ ¬ V ⊆ p) ∧
        p ∉ famA F ∪ famM F ∧ pᶜ ∉ famA (dual F) ∪ famM (dual F) := by
  classical
  have hWA : Disjoint (unc F) A := Finset.disjoint_left.2 fun x hx hxA =>
    (Finset.mem_filter.1 hx).2 ⟨A, mem_famA.2 hA, hxA⟩
  have h1 := card_le_card_nodesN hF A V P hA.1 hP hAP hVP hVW
    (Finset.disjoint_of_subset_left hVW hWA)
  have h2 := Finset.pred_card_le_card_erase (s := nodesN F A V) (a := A)
  refine ⟨(nodesN F A V).erase A,
    fun p hp => (mem_nodes.1 (mem_nodesN.1 (Finset.mem_of_mem_erase hp)).1).1, by omega,
    fun p hp => ?_⟩
  obtain ⟨hpA, hp⟩ := Finset.mem_erase.1 hp
  obtain ⟨hp, hpH⟩ := mem_nodesN.1 hp
  obtain ⟨-, hAp, hVp, hpm⟩ := mem_nodes.1 hp
  refine ⟨⟨hAp, hVp⟩, fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.1 h with h | h
    · exact hpA ((mem_famA.1 h).2 A hA.1 hAp).symm
    · exact hVp (hVW.trans (unc_subset_of_inM hF (mem_famM.1 h)))
  · rcases Finset.mem_union.1 h with h | h
    · exact hpm (mem_maxM_iff.2 (mem_famA.1 h))
    · exact hpH (mem_famM.1 h)

/-- Members outside the two halves are counted on top of them. -/
theorem card_halves_add (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ)
    (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ) {𝒩 : Finset (Finset (Fin n))} (h𝒩 : 𝒩 ⊆ F)
    (h : ∀ p ∈ 𝒩, p ∉ famA F ∪ famM F ∧ pᶜ ∉ famA (dual F) ∪ famM (dual F)) :
    (famA F ∪ famM F).card + (famA (dual F) ∪ famM (dual F)).card + 𝒩.card ≤ F.card := by
  classical
  have hd1 : Disjoint (famA F ∪ famM F) (dual (famA (dual F) ∪ famM (dual F))) := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    rcases Finset.mem_union.1 hX with h | h <;>
      rcases Finset.mem_union.1 (mem_dual.1 hX') with h' | h'
    · exact hiso X (mem_famA.1 h) (mem_famA.1 h')
    · exact not_inA_dual_of_inM (mem_famM.1 h')
        (by rw [dual_dual, compl_compl]; exact mem_famA.1 h)
    · exact not_inA_dual_of_inM (mem_famM.1 h) (mem_famA.1 h')
    · exact hdis X (mem_famM.1 h) (mem_famM.1 h')
  have hd2 : Disjoint ((famA F ∪ famM F) ∪ dual (famA (dual F) ∪ famM (dual F))) 𝒩 := by
    refine Finset.disjoint_left.2 fun X hX hX' => ?_
    rcases Finset.mem_union.1 hX with h' | h'
    · exact (h X hX').1 h'
    · exact (h X hX').2 (mem_dual.1 h')
  have h7 : ((famA F ∪ famM F) ∪ dual (famA (dual F) ∪ famM (dual F))) ∪ 𝒩 ⊆ F := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (fun X hX => (mem_famA.1 hX).1) fun X hX => (mem_famM.1 hX).1) fun X hX => ?_) h𝒩
    rcases Finset.mem_union.1 (mem_dual.1 hX) with h | h
    · exact compl_mem_dual.1 (mem_famA.1 h).1
    · exact compl_mem_dual.1 (mem_famM.1 h).1
  have h7 := Finset.card_le_card h7
  rwa [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, card_dual] at h7

theorem card_leaves_lt {A T : Finset (Fin n)} (hT : T ∈ maxM F) (hAT : ¬ A ⊆ T) :
    (leaves F A ∅).card + 1 ≤ (maxM F).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun _ hz => (mem_leaves.1 hz).1,
    fun e => hAT (mem_leaves.1 (e ▸ hT)).2.1⟩)

/-- `|F| ≥ 3n/2` up to half the number of points that lie in all maximal members. -/
theorem three_mul_add_one_le_unc_dual (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (h1 : Finset.univ ∉ F) : 3 * n + 1 ≤ 2 * F.card + (unc (dual F)).card := by
  classical
  by_cases hiso : ∃ A, InA F A ∧ InA (dual F) Aᶜ
  · obtain ⟨A, hA, hA'⟩ := hiso
    have := two_mul_add_one_le_of_isolated hF hA hA'
    have := hF.card_ge_add_two h0 h1
    omega
  push Not at hiso
  by_cases hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ
  swap
  · push Not at hdis
    obtain ⟨P, hP, hP'⟩ := hdis
    have := three_mul_add_two_le_of_inM_inM hF h0 h1 hP hP'
    omega
  obtain ⟨-, P, -, -, -, -, hP, -⟩ := exists_two_inA hF h0
  obtain ⟨A, hA, hAP⟩ := exists_inA hP.1
  obtain ⟨𝒩, h𝒩F, h2, h𝒩⟩ := exists_extra hF hA hP.1 hAP (unc_subset_of_inM hF hP) subset_rfl
  have h3 := card_halves_add hiso hdis h𝒩F fun p hp => (h𝒩 p hp).2
  have h4 := card_lower' hF h0
  have h5 := card_lower' hF.dual (by simpa [mem_dual] using h1)
  have h6 := add_card_maxM_le hF h0 hiso
  have h7 : (leaves F A ∅).card ≤ (maxM F).card :=
    Finset.card_le_card fun _ hz => (mem_leaves.1 hz).1
  obtain ⟨z, hz, -⟩ := exists_maxM hA.1
  have h8 : 0 < (maxM F).card := Finset.card_pos.2 ⟨z, hz⟩
  rcases (unc (dual F)).eq_empty_or_nonempty with he | hne
  · -- some maximal member does not contain `A`
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ hA.1)
    have hx' : x ∉ unc (dual F) := by simp [he]
    obtain ⟨T, hT, hxT⟩ : ∃ T ∈ famA (dual F), x ∈ T := by
      by_contra hcon
      exact hx' (Finset.mem_filter.2 ⟨Finset.mem_univ x, hcon⟩)
    have := card_leaves_lt (F := F) (A := A) (T := Tᶜ)
      (mem_maxM_iff.2 (by rw [compl_compl]; exact mem_famA.1 hT))
      fun h => Finset.mem_compl.1 (h hx) hxT
    rw [he, Finset.card_empty] at h5 ⊢
    omega
  · have := Finset.card_pos.2 hne
    omega

/-- **Interior families.** If neither `∅` nor `[n]` is a member, then `2|F| ≥ 3n + 1 - min w w'`,
where `w` counts the points in no minimal member and `w'` the points in all maximal members. This
improves `three_mul_le`, which has `w + w'`. -/
theorem three_mul_add_one_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    3 * n + 1 ≤ 2 * F.card + min (unc F).card (unc (dual F)).card := by
  have a := three_mul_add_one_le_unc_dual hF h0 h1
  have b := three_mul_add_one_le_unc_dual hF.dual (by simpa [mem_dual] using h1)
    (by simpa [mem_dual] using h0)
  rw [dual_dual, card_dual] at b
  omega

end DiamondSaturation
