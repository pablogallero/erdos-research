module
public import ErdosResearch.DiamondSaturation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Diamond-saturated families that contain neither `∅` nor `[n]`

Ivan and Jaffe conjecture that such an *interior* family has at least `2n - c` members, for some
constant `c`. This file proves part of it. Let `w` be the number of points that lie in no minimal
member of `F`, and `w'` the number of points that lie in all maximal members (`unc F` and
`unc (dual F)`).

* `three_mul_le`: `2|F| ≥ 3n + 2 - w - w'`;
* `two_mul_le_of_disjoint`: `|F| ≥ 2n - w - w'`, if no member is a middle set over a maximal bottom
  and also under a minimal top;
* `two_mul_add_one_le_of_isolated`: `|F| ≥ 2n + 1`, if some member is both minimal and maximal.

So `|F| ≥ 3n/2 + 1` when every point is in some minimal member and outside some maximal member.
For large `w + w'` the first bound alone says nothing. The other `DiamondInterior*` files treat that
case: `ErdosResearch/DiamondInteriorCut.lean` proves `2|F| ≥ 3n - 2` with no condition.

Two tools for the points counted by `w` and `w'`, not used in the bounds above:
`exists_incomparable_above`, and `add_card_not_above_le`: `|F| ≥ n +` (the number of maximal members
that do not contain `A`), for every minimal member `A`.

## The idea

Ivan and Jaffe bound `|𝒜 ∪ G(ℬ)|`, where `𝒜` is the family of minimal members and `ℬ` leaves out the
maximal bottoms that lie inside a minimal member. That costs them the size of the largest minimal
member. Here all the maximal bottoms are used (`famM`): a set that contains no minimal member is
always inside one of them (`exists_maxBot`), and the main step then needs no assumption on sizes
(`hasPair`). The price is that `𝒜` and `ℳ` can meet, and `card_of_inA_inM` treats that case. The
result is `card_lower`: `|𝒜 ∪ ℳ| ≥ n - w`. The same holds for the complements, and the two halves
overlap only in members that are middle sets on both sides (`three_mul_le`).

The first part of the paper is formalised in `ErdosResearch/DiamondSaturation.lean`, with the
sources.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- `B` is a maximal bottom: maximal among the sets that are the bottom of a diamond whose other
three sets are in `F`. -/
def MaxBot (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  IsBot F B ∧ ∀ X, IsBot F X → B ⊆ X → X = B

/-- `P` is a middle set of a diamond of `F` over a maximal bottom. -/
def InM (F : Finset (Finset (Fin n))) (P : Finset (Fin n)) : Prop :=
  P ∈ F ∧ ∃ B, MaxBot F B ∧ ∃ q ∈ F, ∃ r ∈ F, IsDiamond B P q r

open Classical in
/-- The family `ℳ` of middle sets over the maximal bottoms. -/
noncomputable def famM (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := F.filter (InM F)

open Classical in
/-- The points that lie in no minimal member. -/
noncomputable def unc (F : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun x => ¬ Cov (famA F) x

theorem mem_famM {P : Finset (Fin n)} : P ∈ famM F ↔ InM F P := by
  classical
  simp only [famM, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- A set that contains no minimal member lies in a maximal bottom. -/
theorem exists_maxBot (hF : DiamondSaturated F) {X : Finset (Fin n)}
    (hX : ∀ A, InA F A → ¬ A ⊆ X) : ∃ B, MaxBot F B ∧ X ⊆ B := by
  classical
  have hno : ∀ a ∈ F, ¬ a ⊆ X := fun a ha h => by
    obtain ⟨A, hA, hAa⟩ := exists_inA ha
    exact hX A hA (hAa.trans h)
  have hbot : IsBot F X := by
    rcases hF.cases (fun h => hno X h subset_rfl) with h | ⟨a, ha, c, -, d, -, h⟩ |
      ⟨a, ha, p, -, q, -, h⟩
    · exact h
    · exact absurd h.1.subset (hno a ha)
    · exact absurd (h.1.trans h.2.2.1).subset (hno a ha)
  obtain ⟨B, hXB, hB⟩ := (Finset.univ.filter (IsBot F)).exists_le_maximal
    (Finset.mem_filter.2 ⟨Finset.mem_univ X, hbot⟩)
  exact ⟨B, ⟨(Finset.mem_filter.1 hB.prop).2, fun Y hY hBY => le_antisymm
    (hB.le_of_ge (Finset.mem_filter.2 ⟨Finset.mem_univ Y, hY⟩) hBY) hBY⟩, hXB⟩

/-- A maximal bottom is the intersection of the two middle sets of a diamond. -/
theorem MaxBot.exists_pair {B : Finset (Fin n)} (hB : MaxBot F B) :
    ∃ P Q, InM F P ∧ InM F Q ∧ P ≠ Q ∧ B ⊆ P ∧ B ⊆ Q ∧ P ∩ Q = B := by
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := hB.1
  refine ⟨p, q, ⟨hp, B, hB, q, hq, r, hr, h⟩, ⟨hq, B, hB, p, hp, r, hr, h.swap⟩,
    fun e => h.2.2.2.2.1 (e ▸ subset_rfl), h.1.subset, h.2.1.subset, ?_⟩
  refine hB.2 _ ⟨p, hp, q, hq, r, hr, ?_, ?_, h.2.2⟩ (Finset.subset_inter h.1.subset h.2.1.subset)
  · exact lt_of_le_of_ne Finset.inter_subset_left
      fun e => h.2.2.2.2.1 (Finset.inter_eq_left.1 e)
  · exact lt_of_le_of_ne Finset.inter_subset_right
      fun e => h.2.2.2.2.2 (Finset.inter_eq_right.1 e)

/-- For a maximal bottom `B` and `i ∉ B` there is a minimal member inside `B ∪ {i}`, and it
contains `i`. -/
theorem MaxBot.exists_inA (hF : DiamondSaturated F) {B : Finset (Fin n)} (hB : MaxBot F B)
    {i : Fin n} (hi : i ∉ B) : ∃ A, InA F A ∧ i ∈ A ∧ A ⊆ insert i B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨B', hB', h⟩ := exists_maxBot hF (X := insert i B) fun A hA hAB => by
    refine hcon A hA ?_ hAB
    by_contra hiA
    exact not_subset_of_isBot hF hB.1 hA.1 fun x hx =>
      (Finset.mem_insert.1 (hAB hx)).resolve_left fun e => hiA (e ▸ hx)
  have := hB.2 B' hB'.1 ((Finset.subset_insert i B).trans h)
  exact hi (this ▸ h (Finset.mem_insert_self i B))

/-- The key step. Let `S` be a minimal member, `x ∈ S`, and let `X ⊇ S \ {x}` contain no minimal
member. Then two different members of `ℳ` contain `X`, and one of them misses `x`. -/
theorem exists_pair_missing (hF : DiamondSaturated F) {S X : Finset (Fin n)} {x : Fin n}
    (hS : InA F S) (hSX : S.erase x ⊆ X) (hX : ∀ A, InA F A → ¬ A ⊆ X) :
    ∃ P ∈ famM F, ∃ Q ∈ famM F, P ≠ Q ∧ x ∉ P ∧ X ⊆ P ∧ X ⊆ Q := by
  obtain ⟨B, hB, hXB⟩ := exists_maxBot hF hX
  have hxB : x ∉ B := fun hxB => not_subset_of_isBot hF hB.1 hS.1 fun z hz => by
    by_cases hzx : z = x
    · exact hzx ▸ hxB
    · exact hXB (hSX (Finset.mem_erase.2 ⟨hzx, hz⟩))
  obtain ⟨P, Q, hP, hQ, hPQ, hBP, hBQ, hint⟩ := hB.exists_pair
  have hor : x ∉ P ∨ x ∉ Q := by
    by_contra hcon
    push Not at hcon
    exact hxB (hint ▸ Finset.mem_inter.2 hcon)
  rcases hor with h | h
  · exact ⟨P, mem_famM.2 hP, Q, mem_famM.2 hQ, hPQ, h, hXB.trans hBP, hXB.trans hBQ⟩
  · exact ⟨Q, mem_famM.2 hQ, P, mem_famM.2 hP, hPQ.symm, h, hXB.trans hBQ, hXB.trans hBP⟩

/-- The main proposition of Ivan and Jaffe with `ℳ` in place of `G(ℬ)`. It needs no assumption on
the sizes. -/
theorem hasPair {l : Fin n → ℕ} {r : Fin n → Fin n} (hF : DiamondSaturated F)
    (hp : Peel (famA F) l r) {x : Fin n} (hx : Cov (famA F) x) :
    HasPair (famA F) (famM F) l r x := by
  classical
  obtain ⟨S, hS, hcl, hrS⟩ := hp.exists_mem x hx
  let X := Finset.univ.filter (zset (famA F) l r x S ∅)
  have hXmem : ∀ z, z ∈ X ↔ zset (famA F) l r x S ∅ z := fun z => by simp [X]
  obtain ⟨P, hP, Q, hQ, h1, h2, h3, h4⟩ := exists_pair_missing hF (mem_famA.1 hS) (X := X) (x := x)
    (fun z hz => (hXmem z).2 (Or.inl ⟨(Finset.mem_erase.1 hz).2, (Finset.mem_erase.1 hz).1⟩))
    fun A hA hAX => by
      obtain ⟨-, -, h3, h4⟩ := clean_of_subset hp hx (mem_famA.1 hS) hcl hrS (Y := ∅)
        (fun y hy => absurd hy (Finset.notMem_empty y))
        (fun y hy => absurd hy (Finset.notMem_empty y)) hA fun z hz => (hXmem z).1 (hAX hz)
      exact h3 fun z hz => (h4 z hz).resolve_right (Finset.notMem_empty z)
  have hab : ∀ y, Cov (famA F) y → l y ≤ l x → y ≠ x → (r y ≠ y ∨ l y = l x) → y ∈ X := by
    intro y hy hyx hne h
    rw [hXmem]
    rcases hyx.lt_or_eq with hlt | heq
    · exact Or.inr (Or.inl ⟨hy, hlt, h.resolve_right hlt.ne⟩)
    · exact Or.inl ⟨hp.mem_of_level hS hcl hx hrS hy heq, hne⟩
  exact ⟨P, hP, Q, hQ, h1, h2, fun y a b c d => h3 (hab y a b c d),
    fun y a b c d => h4 (hab y a b c d)⟩

/-- If a minimal member is also in `ℳ`, then `|𝒜 ∪ ℳ| ≥ n`. -/
theorem card_of_inA_inM (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A)
    (hM : InM F A) : n ≤ (famA F ∪ famM F).card := by
  classical
  obtain ⟨-, B, hB, q, -, r, -, h⟩ := hM
  obtain ⟨t, htA, htB⟩ := Finset.exists_of_ssubset h.1
  -- `A` is `B` with one more point `t`
  have hAt : A ⊆ insert t B := by
    obtain ⟨C, hC, -, hCB⟩ := hB.exists_inA hF htB
    rwa [hA.2 C hC.1 (hCB.trans (Finset.insert_subset htA h.1.subset))] at hCB
  have key : ∀ i : Fin n, ∃ Z ∈ famA F ∪ famM F, (i = t → Z = A) ∧
      (i ∉ A → i ∈ Z ∧ Z ⊆ insert i B) ∧ (i ∈ B → i ∉ Z ∧ A.erase i ⊆ Z) := by
    intro i
    by_cases hit : i = t
    · subst hit
      exact ⟨A, Finset.mem_union_left _ (mem_famA.2 hA), fun _ => rfl, fun h => absurd htA h,
        fun h => absurd h htB⟩
    by_cases hiA : i ∈ A
    · obtain ⟨P, hP, -, -, -, hiP, hAP, -⟩ := exists_pair_missing hF hA (x := i) subset_rfl
        fun C hC hCA => (Finset.mem_erase.1 (hCA (by
          rw [hA.2 C hC.1 (hCA.trans (Finset.erase_subset _ _))]; exact hiA))).1 rfl
      exact ⟨P, Finset.mem_union_right _ hP, fun e => absurd e hit, fun h => absurd hiA h,
        fun _ => ⟨hiP, hAP⟩⟩
    · obtain ⟨C, hC, hiC, hCB⟩ := hB.exists_inA hF fun hiB => hiA (h.1.subset hiB)
      exact ⟨C, Finset.mem_union_left _ (mem_famA.2 hC), fun e => absurd e hit,
        fun _ => ⟨hiC, hCB⟩, fun h' => absurd (h.1.subset h') hiA⟩
  choose φ hφ hφt hφA hφB using key
  have hcase : ∀ i, i = t ∨ i ∉ A ∨ i ∈ B := fun i => by
    by_cases hiA : i ∈ A
    · exact (Finset.mem_insert.1 (hAt hiA)).imp id Or.inr
    · exact Or.inr (Or.inl hiA)
  -- the three kinds of values differ
  have h12 : ∀ i j, i = t → j ∉ A → φ i ≠ φ j := fun i j hi hj e =>
    hj (hφt i hi ▸ e ▸ (hφA j hj).1)
  have h13 : ∀ i j, i = t → j ∈ B → φ i ≠ φ j := fun i j hi hj e =>
    (hφB j hj).1 (e ▸ (hφt i hi).symm ▸ h.1.subset hj)
  have h23 : ∀ i j, i ∉ A → j ∈ B → φ i ≠ φ j := fun i j hi hj e => by
    have h1 : t ∈ φ j := (hφB j hj).2 (Finset.mem_erase.2 ⟨fun e => htB (e ▸ hj), htA⟩)
    rcases Finset.mem_insert.1 ((hφA i hi).2 (e ▸ h1)) with e' | e'
    · exact hi (e' ▸ htA)
    · exact htB e'
  have hinj : Function.Injective φ := by
    intro i j e
    by_contra hij
    rcases hcase i with hi | hi | hi <;> rcases hcase j with hj | hj | hj
    · exact hij (hi.trans hj.symm)
    · exact h12 i j hi hj e
    · exact h13 i j hi hj e
    · exact h12 j i hj hi e.symm
    · rcases Finset.mem_insert.1 ((hφA j hj).2 (e ▸ (hφA i hi).1)) with e' | e'
      · exact hij e'
      · exact hi (h.1.subset e')
    · exact h23 i j hi hj e
    · exact h13 j i hj hi e.symm
    · exact h23 j i hj hi e.symm
    · exact (hφB i hi).1 (e ▸ (hφB j hj).2 (Finset.mem_erase.2 ⟨hij, h.1.subset hi⟩))
  have := Finset.card_le_card (Finset.image_subset_iff.2 fun i (_ : i ∈ Finset.univ) => hφ i)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this

/-- **The lower half.** The minimal members and `ℳ` have together at least as many members as there
are points in the minimal members. -/
theorem card_lower (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    n ≤ (famA F ∪ famM F).card + (unc F).card := by
  classical
  by_cases hdis : Disjoint (famA F) (famM F)
  · obtain ⟨l, r, hp⟩ := exists_peel (famA F)
    have hne : (famM F).Nonempty := by
      obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h =>
        h0 (Finset.subset_empty.1 h ▸ hA.1)
      obtain ⟨P, -, hP, -⟩ := hB.exists_pair
      exact ⟨P, mem_famM.2 hP⟩
    have := count_all hp (unc F) (fun x hx => by simpa [unc] using hx)
      (fun x hx _ => hasPair hF hp hx) hne
    rw [Finset.card_union_of_disjoint hdis]
    omega
  · rw [Finset.disjoint_left] at hdis
    push Not at hdis
    obtain ⟨A, hA, hM⟩ := hdis
    exact (card_of_inA_inM hF (mem_famA.1 hA) (mem_famM.1 hM)).trans (Nat.le_add_right _ _)

/-- Let `A` be a member that is both minimal and maximal, and `x ∈ A`. Three members contain
`A \ {x}`, miss `x`, and are at least as large as `A`. -/
theorem exists_three (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A)
    (hA' : InA (dual F) Aᶜ) {x : Fin n} (hx : x ∈ A) :
    ∃ G ⊆ F, G.card = 3 ∧ ∀ X ∈ G, x ∉ X ∧ A.erase x ⊆ X ∧ A.card ≤ X.card := by
  classical
  obtain ⟨p, hp, q, hq, R, hR, h⟩ := isBot_erase hF hA hx
  have hsize : ∀ X, A.erase x ⊂ X → A.card ≤ X.card := fun X hX => by
    have h1 := Finset.card_lt_card hX
    rw [Finset.card_erase_of_mem hx] at h1
    omega
  have hxR : x ∉ R := fun hxR => by
    have hAR : A ⊆ R := by
      rw [← Finset.insert_erase hx]
      exact Finset.insert_subset hxR (h.1.trans h.2.2.1).subset
    have : R = A := compl_inj_iff.1 (hA'.2 Rᶜ (compl_mem_dual.2 hR) (compl_le_compl_iff_le.2 hAR))
    have h1 := hsize p h.1
    have h2 := Finset.card_lt_card h.2.2.1
    rw [this] at h2
    omega
  have hpq : p ≠ q := fun e => h.2.2.2.2.1 (e ▸ subset_rfl)
  refine ⟨{p, q, R}, ?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.2.2.1.ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpq, h.2.2.1.ne⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨fun hx' => hxR (h.2.2.1.subset hx'), h.1.subset, hsize _ h.1⟩
    · exact ⟨fun hx' => hxR (h.2.2.2.1.subset hx'), h.2.1.subset, hsize _ h.2.1⟩
    · exact ⟨hxR, (h.1.trans h.2.2.1).subset, hsize _ (h.1.trans h.2.2.1)⟩

theorem card_isolated_ge (hF : DiamondSaturated F) {A : Finset (Fin n)} (hA : InA F A)
    (hA' : InA (dual F) Aᶜ) : n + 2 * A.card + 1 ≤ F.card := by
  classical
  have h : ∀ x ∈ A, ∃ G ⊆ F, G.card = 3 ∧ ∀ X ∈ G, x ∉ X ∧ A.erase x ⊆ X ∧ A.card ≤ X.card :=
    fun x hx => exists_three hF hA hA' hx
  choose! G hGF hG3 hG using h
  have hU : (A.biUnion G).card = A.card * 3 := by
    rw [Finset.card_biUnion, Finset.sum_const_nat hG3]
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro X hX hX'
    exact (hG x hx X hX).1 ((hG y hy X hX').2.1 (Finset.mem_erase.2 ⟨hxy, hx⟩))
  have hAU : A ∉ A.biUnion G := fun h => by
    obtain ⟨x, hx, hX⟩ := Finset.mem_biUnion.1 h
    exact (hG x hx A hX).1 hx
  have h1 : insert A (A.biUnion G) ⊆ F.filter fun X => A.card ≤ X.card := by
    refine Finset.insert_subset (Finset.mem_filter.2 ⟨hA.1, le_rfl⟩) fun X hX => ?_
    obtain ⟨x, hx, hX⟩ := Finset.mem_biUnion.1 hX
    exact Finset.mem_filter.2 ⟨hGF x hx hX, (hG x hx X hX).2.2⟩
  have h1 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem hAU, hU] at h1
  have h2 := (card_gt_of_isolated hF.dual hA' (by rw [dual_dual, compl_compl]; exact hA)).1
  rw [Finset.card_compl, Fintype.card_fin, card_filter_dual fun k => n - A.card < k] at h2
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
  have h3 := A.card_le_univ
  rw [Fintype.card_fin] at h3
  omega

/-- **A member that is both minimal and maximal** forces `2n + 1` members. -/
theorem two_mul_add_one_le_of_isolated (hF : DiamondSaturated F) {A : Finset (Fin n)}
    (hA : InA F A) (hA' : InA (dual F) Aᶜ) : 2 * n + 1 ≤ F.card := by
  have h1 := card_isolated_ge hF hA hA'
  have h2 := card_isolated_ge hF.dual hA' (by rw [dual_dual, compl_compl]; exact hA)
  rw [card_dual, Finset.card_compl, Fintype.card_fin] at h2
  have h3 := A.card_le_univ
  rw [Fintype.card_fin] at h3
  omega

theorem not_inA_dual_of_inM {P : Finset (Fin n)} (hP : InM F P) : ¬ InA (dual F) Pᶜ := by
  rintro hX
  obtain ⟨-, B, -, q, -, r, hr, h⟩ := hP
  have := hX.2 rᶜ (compl_mem_dual.2 hr) (compl_le_compl_iff_le.2 h.2.2.1.subset)
  exact h.2.2.1.ne (compl_inj_iff.1 this).symm

/-- The minimal members, `ℳ` and the maximal members are counted without overlap if no member is
both minimal and maximal. -/
theorem card_lower_add_max (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) :
    (famA F ∪ famM F).card + (famA (dual F)).card ≤ F.card := by
  classical
  rw [← card_dual (famA (dual F)), ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset (Finset.union_subset
      (fun X hX => (mem_famA.1 hX).1) fun X hX => (mem_famM.1 hX).1) fun X hX => ?_)
    exact compl_mem_dual.1 (mem_famA.1 (mem_dual.1 hX)).1
  · rw [Finset.disjoint_left]
    intro X hX hX'
    have hX' := mem_famA.1 (mem_dual.1 hX')
    rcases Finset.mem_union.1 hX with h | h
    · exact hiso X (mem_famA.1 h) hX'
    · exact not_inA_dual_of_inM (mem_famM.1 h) hX'

/-- A maximal bottom `B` gives a different minimal member for every point outside `B`. -/
theorem card_famA_of_maxBot (hF : DiamondSaturated F) {B : Finset (Fin n)} (hB : MaxBot F B) :
    n ≤ (famA F).card + B.card := by
  classical
  have h : ∀ i ∈ Bᶜ, ∃ A, InA F A ∧ i ∈ A ∧ A ⊆ insert i B := fun i hi =>
    hB.exists_inA hF (Finset.mem_compl.1 hi)
  choose! φ hφ hi hφB using h
  have := Finset.card_le_card_of_injOn φ (fun i hi => mem_famA.2 (hφ i hi)) fun i hi' j hj e =>
    (Finset.mem_insert.1 (hφB j hj (e ▸ hi i hi'))).resolve_right (Finset.mem_compl.1 hi')
  rw [Finset.card_compl, Fintype.card_fin] at this
  omega

/-- Sets above a member `f` that only add points of no minimal member. If such a set `S` lies inside
a member and is not in `F`, then some member `d ⊃ f` is incomparable to `S`, and one member contains
both. (The step in the proof of Lemma 6 of Ivan and Jaffe, `exists_edge`, is the case of one added
point.) -/
theorem exists_incomparable_above (hF : DiamondSaturated F) {f S z : Finset (Fin n)} (hf : f ∈ F)
    (hfS : f ⊂ S) (hSu : S \ f ⊆ unc F) (hS : S ∉ F) (hz : z ∈ F) (hSz : S ⊆ z) :
    ∃ d ∈ F, ∃ z' ∈ F, f ⊂ d ∧ d ⊂ z' ∧ S ⊂ z' ∧ ¬ d ⊆ S ∧ ¬ S ⊆ d := by
  classical
  rcases hF.cases hS with h | ⟨a, ha, d, hd, z', hz', h⟩ | ⟨a, ha, p, hp, q, hq, h⟩
  · exact absurd hfS.subset (not_subset_of_isBot hF h hf)
  · refine ⟨d, hd, z', hz', ?_, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
    by_cases hfd : f ⊆ d
    · exact lt_of_le_of_ne hfd fun e => h.2.2.2.2.2 (e ▸ hfS.subset)
    exfalso
    obtain ⟨A, hA, hAa⟩ := exists_inA ha
    have hAf : A ⊆ f := fun x hx => by
      by_contra hxf
      have hxu := hSu (Finset.mem_sdiff.2 ⟨h.1.subset (hAa hx), hxf⟩)
      exact (Finset.mem_filter.1 hxu).2 ⟨A, mem_famA.2 hA, hx⟩
    have hAd : A ⊂ d := lt_of_le_of_lt hAa h.2.1
    exact hF.1 ⟨A, hA.1, f, hf, d, hd, z', hz',
      lt_of_le_of_ne hAf fun e => hfd (e ▸ hAd.subset), hAd, hfS.trans h.2.2.1, h.2.2.2.1, hfd,
      fun hdf => h.2.2.2.2.2 (hdf.trans hfS.subset)⟩
  · have hSz' : S ⊂ z := lt_of_le_of_ne hSz fun e => hS (e ▸ hz)
    exact absurd ⟨a, ha, p, hp, q, hq, z, hz, h.1, h.2.1, h.2.2.1.trans hSz', h.2.2.2.1.trans hSz',
      h.2.2.2.2⟩ hF.1

/-- A maximal bottom contains every point that lies in no minimal member. -/
theorem MaxBot.unc_subset (hF : DiamondSaturated F) {B : Finset (Fin n)} (hB : MaxBot F B) :
    unc F ⊆ B := by
  classical
  obtain ⟨B', hB', h⟩ := exists_maxBot hF (X := B ∪ unc F) fun A hA hAB =>
    not_subset_of_isBot hF hB.1 hA.1 fun x hx => (Finset.mem_union.1 (hAB hx)).resolve_right
      fun hxu => (Finset.mem_filter.1 hxu).2 ⟨A, mem_famA.2 hA, hx⟩
  have := hB.2 B' hB'.1 (Finset.subset_union_left.trans h)
  exact this ▸ Finset.subset_union_right.trans h

/-- `|F| ≥ n +` (the number of maximal members that do not contain `A`), for every minimal member
`A`. No assumption on `unc F`. The hypothesis `hiso` only leaves out families with at least `2n + 1`
members (`two_mul_add_one_le_of_isolated`). -/
theorem add_card_not_above_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {A : Finset (Fin n)} (hA : InA F A) :
    n + ((dual (famA (dual F))).filter fun X => ¬ A ⊆ X).card ≤ F.card := by
  classical
  set 𝒵 := (dual (famA (dual F))).filter fun X => ¬ A ⊆ X with h𝒵
  have hZ : ∀ X ∈ 𝒵, InA (dual F) Xᶜ ∧ ¬ A ⊆ X := fun X hX =>
    ⟨mem_famA.1 (mem_dual.1 (Finset.mem_filter.1 hX).1), (Finset.mem_filter.1 hX).2⟩
  rcases (unc F).eq_empty_or_nonempty with hW | ⟨u, hu⟩
  · have h1 := card_lower hF h0
    have h2 := card_lower_add_max hiso
    have h3 : 𝒵.card ≤ (dual (famA (dual F))).card := Finset.card_filter_le _ _
    rw [card_dual] at h3
    rw [hW, Finset.card_empty] at h1
    omega
  have hMu : ∀ P ∈ famM F, unc F ⊆ P := fun P hP => by
    obtain ⟨-, B, hB, q, -, r, -, h⟩ := mem_famM.1 hP
    exact (hB.unc_subset hF).trans h.1.subset
  have hAu : ∀ C, InA F C → ∀ x ∈ unc F, x ∉ C := fun C hC x hx hxC =>
    (Finset.mem_filter.1 hx).2 ⟨C, mem_famA.2 hC, hxC⟩
  -- the members above `A` and `ℳ`: one edge in each direction of `unc F`
  set V := (F.filter fun X => A ⊆ X) ∪ famM F with hV
  have hVF : V ⊆ F := Finset.union_subset (Finset.filter_subset _ _) fun X hX => (mem_famM.1 hX).1
  have h1 := cube_trace (unc F) V fun i hi => by
    obtain ⟨S, hS, hAS, hiS, hS'⟩ := exists_edge hF (i := i) (fun C hC => hAu C hC i hi) hA
    exact ⟨S, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS, hAS⟩), hiS,
      Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS', hAS.trans (Finset.subset_insert _ _)⟩)⟩
  have h2 : (famM F).card ≤ (V.image (· \ unc F)).card := by
    rw [← Finset.card_image_of_injOn (s := famM F) (f := (· \ unc F))]
    · exact Finset.card_le_card (Finset.image_subset_image Finset.subset_union_right)
    · intro P hP Q hQ e
      have e : P \ unc F = Q \ unc F := e
      rw [← Finset.sdiff_union_of_subset (hMu P hP), e, Finset.sdiff_union_of_subset (hMu Q hQ)]
  have h3 : n + 1 ≤ (famA F).card + (famM F).card + (unc F).card := by
    obtain ⟨l, r, hp⟩ := exists_peel (famA F)
    refine count_all hp (unc F) (fun x hx => by simpa [unc] using hx)
      (fun x hx _ => hasPair hF hp hx) ?_
    obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h =>
      h0 (Finset.subset_empty.1 h ▸ hA.1)
    obtain ⟨P, -, hP, -⟩ := hB.exists_pair
    exact ⟨P, mem_famM.2 hP⟩
  have h4 := Finset.card_erase_add_one (mem_famA.2 hA)
  have hd1 : Disjoint ((famA F).erase A) V := by
    rw [Finset.disjoint_left]
    intro C hC hCV
    obtain ⟨hCA, hC⟩ := Finset.mem_erase.1 hC
    have hC := mem_famA.1 hC
    rcases Finset.mem_union.1 hCV with h | h
    · exact hCA (hC.2 A hA.1 (Finset.mem_filter.1 h).2).symm
    · exact hAu C hC u hu (hMu C h hu)
  have hd2 : Disjoint ((famA F).erase A ∪ V) 𝒵 := by
    rw [Finset.disjoint_left]
    intro C hC hCZ
    obtain ⟨hZ1, hZ2⟩ := hZ C hCZ
    rcases Finset.mem_union.1 hC with h | h
    · exact hiso C (mem_famA.1 (Finset.mem_erase.1 h).2) hZ1
    · rcases Finset.mem_union.1 h with h | h
      · exact hZ2 (Finset.mem_filter.1 h).2
      · exact not_inA_dual_of_inM (mem_famM.1 h) hZ1
  have hAF : (famA F).erase A ⊆ F := fun X hX => (mem_famA.1 (Finset.mem_erase.1 hX).2).1
  have hZF : 𝒵 ⊆ F := fun X hX => compl_mem_dual.1 (hZ X hX).1.1
  have h5 := Finset.card_le_card (Finset.union_subset (Finset.union_subset hAF hVF) hZF)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at h5
  omega

/-- If no member is both minimal and maximal, or a middle set on both sides, the two halves are
counted without overlap. -/
theorem card_lower_add_upper (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ)
    (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ) :
    (famA F ∪ famM F).card + (famA (dual F) ∪ famM (dual F)).card ≤ F.card := by
  classical
  rw [← card_dual (famA (dual F) ∪ famM (dual F)), ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset (Finset.union_subset
      (fun X hX => (mem_famA.1 hX).1) fun X hX => (mem_famM.1 hX).1) fun X hX => ?_)
    rcases Finset.mem_union.1 (mem_dual.1 hX) with h | h
    · exact compl_mem_dual.1 (mem_famA.1 h).1
    · exact compl_mem_dual.1 (mem_famM.1 h).1
  · rw [Finset.disjoint_left]
    intro X hX hX'
    rcases Finset.mem_union.1 hX with h | h <;>
      rcases Finset.mem_union.1 (mem_dual.1 hX') with h' | h'
    · exact hiso X (mem_famA.1 h) (mem_famA.1 h')
    · exact not_inA_dual_of_inM (mem_famM.1 h')
        (by rw [dual_dual, compl_compl]; exact mem_famA.1 h)
    · exact not_inA_dual_of_inM (mem_famM.1 h) (mem_famA.1 h')
    · exact hdis X (mem_famM.1 h) (mem_famM.1 h')

/-- A common middle set `B ⊂ P ⊂ Cᶜ` of the two sides gives `|𝒜| + |𝒵| ≥ n + 2`, where `𝒜` are the
minimal members and `𝒵` the maximal ones. -/
theorem card_famA_add_card_famA (hF : DiamondSaturated F) {P : Finset (Fin n)} (hP : InM F P)
    (hP' : InM (dual F) Pᶜ) : n + 2 ≤ (famA F).card + (famA (dual F)).card := by
  obtain ⟨-, B, hB, _, -, _, -, h⟩ := hP
  obtain ⟨-, C, hC, _, -, _, -, h'⟩ := hP'
  have h2 := card_famA_of_maxBot hF hB
  have h3 := card_famA_of_maxBot hF.dual hC
  have h4 := Finset.card_lt_card h.1
  have h5 := Finset.card_lt_card h'.1
  rw [Finset.card_compl, Fintype.card_fin] at h5
  omega

section Main

variable (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
include hF h0 h1

/-- If no member is a middle set over a maximal bottom and also under a minimal top, then
`|F| ≥ 2n - w - w'`, where `w` counts the points in no minimal member and `w'` the points in all
maximal members. -/
theorem two_mul_le_of_disjoint (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ) :
    2 * n ≤ F.card + (unc F).card + (unc (dual F)).card := by
  classical
  by_cases hiso : ∃ A, InA F A ∧ InA (dual F) Aᶜ
  · obtain ⟨A, hA, hA'⟩ := hiso
    have := two_mul_add_one_le_of_isolated hF hA hA'
    omega
  push Not at hiso
  have h2 := card_lower hF h0
  have h3 := card_lower hF.dual (by simpa [mem_dual] using h1)
  have h4 := card_lower_add_upper hiso hdis
  omega

/-- **Interior families.** If neither `∅` nor `[n]` is a member, then `2|F| ≥ 3n + 2 - w - w'`,
where `w` counts the points in no minimal member and `w'` the points in all maximal members. -/
theorem three_mul_le : 3 * n + 2 ≤ 2 * F.card + (unc F).card + (unc (dual F)).card := by
  classical
  have hn2 := hF.card_ge_add_two h0 h1
  by_cases hiso : ∃ A, InA F A ∧ InA (dual F) Aᶜ
  · obtain ⟨A, hA, hA'⟩ := hiso
    have := two_mul_add_one_le_of_isolated hF hA hA'
    omega
  push Not at hiso
  by_cases hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ
  · have := two_mul_le_of_disjoint hF h0 h1 hdis
    omega
  push Not at hdis
  obtain ⟨P, hP, hP'⟩ := hdis
  have h2 := card_famA_add_card_famA hF hP hP'
  have h6 := card_lower hF h0
  have h7 := card_lower hF.dual (by simpa [mem_dual] using h1)
  have h8 := card_lower_add_max hiso
  have h9 := card_lower_add_max (F := dual F) fun A hA hA' =>
    hiso Aᶜ (by rwa [dual_dual] at hA') (by rwa [compl_compl])
  rw [dual_dual, card_dual] at h9
  omega

end Main

end DiamondSaturation
