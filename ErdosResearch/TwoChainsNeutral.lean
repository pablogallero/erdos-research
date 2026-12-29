module
public import ErdosResearch.TwoChainsSystem
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Neutral pairs: what a system with too few members looks like

Let `(U, D)` be a system on `{1, …, n}` (`ErdosResearch.TwoChainsSystem`) with at most `n - 2`
members. The conjecture says that there is none; it is **not proved here**. Two things are proved
about such a system.

* `IsSystem.exists_balanced`: some members cover every point with the same total weight. So the
  conjecture holds for all systems in which the indicator functions of the members and of
  `{1, …, n}` have rank at least `n - 1` (`IsSystem.le_card_of_finrank`).
* `IsSystem.exists_block`: there are `p < q` and at least `q - p` members, each of which either
  contains `p` and `q` and has its first gap strictly between them, or misses `p` and `q` and has
  its last point strictly between them.

Steps:

* `card_vars_lt` is Tarsi's lemma: a minimal unsatisfiable family of clauses has more clauses
  than variables. The proof is the usual one, by Hall's theorem.
* `exists_neutral`: fewer than `|A| - 1` subsets of `A` leave a pair of disjoint non-empty sets
  `T`, `B` such that every member contains both, misses both, or cuts both.
* `IsSystem.exists_unsat`: between two consecutive points of `T ∪ B` the clauses are unsatisfiable.
* `IsSystem.exists_whole_block`, `IsSystem.ends_of_whole_block`: the same for the whole set outside
  `T ∪ B`, and what this says about the ends of the members with both roles.
* `IsSystem.card_add_card_le`: how many members there are besides those of such a block, if the
  conjecture holds for the points on each side of it.

See `notes/two-chains-neutral.md`.
-/

@[expose] public section

namespace TwoChains

section Tarsi

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- The set `Y` satisfies the clause with variables `V i` and signs `s i`. -/
def Sat (V : ι → Finset β) (s : ι → β → Prop) (Y : Finset β) (i : ι) : Prop :=
  ∃ y ∈ V i, (y ∈ Y ↔ s i y)

/-- **Tarsi's lemma.** A minimal unsatisfiable family of clauses has more clauses than variables. -/
theorem card_vars_lt (F : Finset ι) (V : ι → Finset β) (s : ι → β → Prop)
    (hF : ∀ Y, ∃ i ∈ F, ¬ Sat V s Y i) (hmin : ∀ G ⊂ F, ∃ Y, ∀ i ∈ G, Sat V s Y i) :
    (F.biUnion V).card < F.card := by
  classical
  -- a subfamily of the greatest deficiency
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image F.powerset
    (fun G => (G.card : ℤ) - (G.biUnion V).card) ⟨∅, by simp⟩
  rw [Finset.mem_powerset] at hG
  by_cases hGF : G = F
  · subst hGF
    by_contra hle
    -- then Hall's condition holds for the whole family
    have hall : ∀ H : Finset {i // i ∈ G}, H.card ≤ (H.biUnion fun i => V i.1).card := by
      intro H
      have h := hmax (H.map (Function.Embedding.subtype _)) (by
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.2)
      have hb : (H.map (Function.Embedding.subtype _)).biUnion V = H.biUnion fun i => V i.1 := by
        ext x; simp
      simp only [hb, Finset.card_map] at h
      omega
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    obtain ⟨i, hi, hn⟩ := hF ((Finset.univ.filter fun i : {i // i ∈ G} => s i.1 (f i)).image f)
    refine hn ⟨f ⟨i, hi⟩, hf ⟨i, hi⟩, ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, he⟩ => by rw [hinj he] at hj; exact hj, fun h => ⟨_, h, rfl⟩⟩
  · exfalso
    obtain ⟨Y, hY⟩ := hmin G (lt_of_le_of_ne hG hGF)
    have hall : ∀ H : Finset {i // i ∈ F \ G},
        H.card ≤ (H.biUnion fun i => V i.1 \ G.biUnion V).card := by
      intro H
      have hsub : ∀ x ∈ H.map (Function.Embedding.subtype _), x ∈ F \ G := by
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.2
      have hd : Disjoint G (H.map (Function.Embedding.subtype _)) :=
        Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 (hsub x hx')).2 hx
      have h := hmax (G ∪ H.map (Function.Embedding.subtype _)) (by
        rw [Finset.mem_powerset]
        exact Finset.union_subset hG fun x hx => (Finset.mem_sdiff.1 (hsub x hx)).1)
      have hb : (G ∪ H.map (Function.Embedding.subtype _)).biUnion V
          = G.biUnion V ∪ H.biUnion fun i => V i.1 \ G.biUnion V := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, Finset.mem_sdiff,
          Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨i, hi | ⟨j, hj, rfl⟩, hx⟩
          · exact .inl ⟨i, hi, hx⟩
          · by_cases h' : ∃ a ∈ G, x ∈ V a
            · exact .inl h'
            · exact .inr ⟨j, hj, hx, h'⟩
        · rintro (⟨i, hi, hx⟩ | ⟨j, hj, hx, -⟩)
          · exact ⟨i, .inl hi, hx⟩
          · exact ⟨j.1, .inr ⟨j, hj, rfl⟩, hx⟩
      have hc := Finset.card_union_le (G.biUnion V) (H.biUnion fun i => V i.1 \ G.biUnion V)
      simp only [hb, Finset.card_union_of_disjoint hd, Finset.card_map] at h
      push_cast at h
      omega
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    obtain ⟨i, hi, hn⟩ := hF ((Y ∩ G.biUnion V) ∪
      (Finset.univ.filter fun i : {i // i ∈ F \ G} => s i.1 (f i)).image f)
    have hout : ∀ j, f j ∉ G.biUnion V := fun j => (Finset.mem_sdiff.1 (hf j)).2
    by_cases hiG : i ∈ G
    · obtain ⟨y, hy, he⟩ := hY i hiG
      have hyG : y ∈ G.biUnion V := Finset.mem_biUnion.2 ⟨i, hiG, hy⟩
      refine hn ⟨y, hy, ?_⟩
      rw [← he]
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro (h | ⟨j, -, rfl⟩)
        · exact h.1
        · exact absurd hyG (hout j)
      · exact fun h => .inl ⟨h, hyG⟩
    · have hi' : i ∈ F \ G := Finset.mem_sdiff.2 ⟨hi, hiG⟩
      refine hn ⟨f ⟨i, hi'⟩, (Finset.mem_sdiff.1 (hf ⟨i, hi'⟩)).1, ?_⟩
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨j, hj, he⟩)
        · exact absurd h.2 (hout _)
        · rw [hinj he] at hj; exact hj
      · exact fun h => .inr ⟨_, h, rfl⟩

/-- An unsatisfiable family of clauses contains an unsatisfiable one with more clauses than
variables. -/
theorem exists_card_vars_lt (F : Finset ι) (V : ι → Finset β) (s : ι → β → Prop)
    (hF : ∀ Y, ∃ i ∈ F, ¬ Sat V s Y i) :
    ∃ G ⊆ F, (∀ Y, ∃ i ∈ G, ¬ Sat V s Y i) ∧ (G.biUnion V).card < G.card := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ G ⊂ F, ∃ Y, ∀ i ∈ G, Sat V s Y i
    · exact ⟨F, subset_rfl, hF, card_vars_lt F V s hF hmin⟩
    · push Not at hmin
      obtain ⟨G, hG, h⟩ := hmin
      obtain ⟨H, hH, h'⟩ := ih G hG h
      exact ⟨H, hH.trans hG.subset, h'⟩

end Tarsi

section Neutral

/-- Few subsets of `A` leave a neutral pair: two disjoint non-empty sets such that every member
contains both, misses both or cuts both. -/
theorem exists_neutral {A : Finset ℕ} {C : Finset (Finset ℕ)} (hC : ∀ G ∈ C, G ⊆ A)
    (h : C.card + 1 < A.card) :
    ∃ T B : Finset ℕ, T ⊆ A ∧ B ⊆ A ∧ T.Nonempty ∧ B.Nonempty ∧ Disjoint T B ∧
      ∀ G ∈ C, (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G) ∨
        (¬ T ⊆ G ∧ ¬ B ⊆ G ∧ ¬ Disjoint T G ∧ ¬ Disjoint B G) := by
  classical
  -- a weight that vanishes on `A` and on every member
  obtain ⟨w, ⟨a, ha, hwa⟩, hA, hw⟩ : ∃ w : ℕ → ℚ, (∃ a ∈ A, w a ≠ 0) ∧ ∑ x ∈ A, w x = 0 ∧
      ∀ G ∈ C, ∑ x ∈ G, w x = 0 := by
    let L : (A → ℚ) →ₗ[ℚ] ({G // G ∈ insert A C} → ℚ) :=
      { toFun := fun v G => ∑ x : A, if x.1 ∈ G.1 then v x else 0
        map_add' := fun v v' => by
          ext G
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        map_smul' := fun c v => by
          ext G
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp }
    have hlt : Module.finrank ℚ ({G // G ∈ insert A C} → ℚ)
        < Module.finrank ℚ (A → ℚ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_coe]
      exact (Finset.card_insert_le _ _).trans_lt h
    obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hlt)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have key : ∀ G ∈ insert A C, G ⊆ A →
        ∑ x ∈ G, (if hx : x ∈ A then v ⟨x, hx⟩ else 0) = 0 := fun G hG hGA => by
      have h0 : L v = 0 := LinearMap.mem_ker.1 hv
      have h1 : ∑ x : A, (if x.1 ∈ G then v x else 0) = 0 := congrFun h0 ⟨G, hG⟩
      rw [← Finset.inter_eq_right.2 hGA, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
        ← Finset.sum_coe_sort A]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h1
      simp
    refine ⟨fun x => if hx : x ∈ A then v ⟨x, hx⟩ else 0, ⟨a.1, a.2, ?_⟩,
      key A (Finset.mem_insert_self _ _) subset_rfl,
      fun G hG => key G (Finset.mem_insert_of_mem hG) (hC G hG)⟩
    simpa using ha
  -- the sum over `G` is a sum over its positive and its negative part
  have split : ∀ G ⊆ A, ∑ x ∈ G, w x = 0 →
      ∑ x ∈ G.filter (0 < w ·), w x = ∑ x ∈ G.filter (w · < 0), - w x := fun G _ h0 => by
    have h1 : ∑ x ∈ G.filter (0 < w ·), w x + ∑ x ∈ G.filter (w · < 0), w x = ∑ x ∈ G, w x := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases lt_trichotomy (w x) 0 with hx | hx | hx
      · simp [hx, hx.not_gt]
      · simp [hx]
      · simp [hx, hx.not_gt]
    rw [Finset.sum_neg_distrib]
    linarith
  have hpos : ∀ G : Finset ℕ, (G.filter (0 < w ·)).Nonempty →
      0 < ∑ x ∈ G.filter (0 < w ·), w x := fun G hG =>
    Finset.sum_pos (fun x hx => (Finset.mem_filter.1 hx).2) hG
  have hneg : ∀ G : Finset ℕ, (G.filter (w · < 0)).Nonempty →
      0 < ∑ x ∈ G.filter (w · < 0), - w x := fun G hG =>
    Finset.sum_pos (fun x hx => neg_pos.2 (Finset.mem_filter.1 hx).2) hG
  -- for a set of sum 0 one part is empty when the other is
  have both : ∀ G ⊆ A, ∑ x ∈ G, w x = 0 →
      ((G.filter (0 < w ·)).Nonempty ↔ (G.filter (w · < 0)).Nonempty) := fun G hG h0 => by
    have hs := split G hG h0
    constructor
    · intro h1
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      have := hpos G h1
      rw [hs, h2] at this
      simp at this
    · intro h1
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      have := hneg G h1
      rw [← hs, h2] at this
      simp at this
  have hTB : (A.filter (0 < w ·)).Nonempty ∧ (A.filter (w · < 0)).Nonempty := by
    rcases lt_or_gt_of_ne hwa with h1 | h1
    · have : (A.filter (w · < 0)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, h1⟩⟩
      exact ⟨(both A subset_rfl hA).2 this, this⟩
    · have : (A.filter (0 < w ·)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, h1⟩⟩
      exact ⟨this, (both A subset_rfl hA).1 this⟩
  refine ⟨A.filter (0 < w ·), A.filter (w · < 0), Finset.filter_subset _ _,
    Finset.filter_subset _ _, hTB.1, hTB.2, ?_, fun G hG => ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact lt_asymm (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
  have hGA := hC G hG
  have h1 := both G hGA (hw G hG)
  have h2 := both (A \ G) Finset.sdiff_subset (by
    have := Finset.sum_sdiff (f := w) hGA
    rw [hw G hG, hA] at this
    linarith)
  have e1 : ∀ p : ℕ → Prop, ∀ [DecidablePred p],
      (G.filter p).Nonempty ↔ ¬ Disjoint (A.filter p) G := fun p _ => by
    rw [Finset.not_disjoint_iff]
    simp only [Finset.Nonempty, Finset.mem_filter]
    exact ⟨fun ⟨x, h, h'⟩ => ⟨x, ⟨hGA h, h'⟩, h⟩, fun ⟨x, h, h'⟩ => ⟨x, h', h.2⟩⟩
  have e2 : ∀ p : ℕ → Prop, ∀ [DecidablePred p],
      ((A \ G).filter p).Nonempty ↔ ¬ A.filter p ⊆ G := fun p _ => by
    rw [Finset.not_subset]
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨x, h, h'⟩ => ⟨x, ⟨h.1, h'⟩, h.2⟩, fun ⟨x, h, h'⟩ => ⟨x, ⟨h.1, h'⟩, h.2⟩⟩
  rw [e1, e1] at h1
  rw [e2, e2] at h2
  have e3 : ¬ A.filter (0 < w ·) ⊆ G ∨ ¬ Disjoint (A.filter (0 < w ·)) G := by
    by_contra h3
    push Not at h3
    obtain ⟨x, hx⟩ := hTB.1
    exact Finset.disjoint_left.1 h3.2 hx (h3.1 hx)
  tauto

end Neutral

section Block

variable {n p q : ℕ} {U D : Finset (Finset ℕ)}

/-- The members of `U` that contain `p` and `q` and have the first gap strictly between them, and
the members of `D` that miss `p` and `q` and have the last point strictly between them, block every
choice of points strictly between `p` and `q`. -/
def GapUnsat (U D : Finset (Finset ℕ)) (p q : ℕ) : Prop :=
  ∀ Y : Finset ℕ,
    (∃ W ∈ U, p ∈ W ∧ q ∈ W ∧ p < mn W ∧ mn W < q ∧ ∀ y ∈ Y, p < y → y < q → y ∈ W) ∨
    ∃ E ∈ D, p ∉ E ∧ q ∉ E ∧ p < mx E ∧ mx E < q ∧ ∀ y ∈ E, p < y → y < q → y ∈ Y

theorem exists_of_not_gapUnsat (h : ¬ GapUnsat U D p q) : ∃ Y : Finset ℕ,
    (∀ W ∈ U, p ∈ W → q ∈ W → p < mn W → mn W < q → ¬ ∀ y ∈ Y, p < y → y < q → y ∈ W) ∧
    ∀ E ∈ D, p ∉ E → q ∉ E → p < mx E → mx E < q → ¬ ∀ y ∈ E, p < y → y < q → y ∈ Y := by
  unfold GapUnsat at h
  rw [not_forall] at h
  obtain ⟨Y, hY⟩ := h
  rw [not_or] at hY
  exact ⟨Y, fun W hW h1 h2 h3 h4 h5 => hY.1 ⟨W, hW, h1, h2, h3, h4, h5⟩,
    fun E hE h1 h2 h3 h4 h5 => hY.2 ⟨E, hE, h1, h2, h3, h4, h5⟩⟩

theorem exists_consecutive {S : Finset ℕ} {m : ℕ} (hm : m ∉ S) (h1 : ∃ s ∈ S, s < m)
    (h2 : ∃ s ∈ S, m < s) :
    ∃ p ∈ S, ∃ q ∈ S, p < m ∧ m < q ∧ ∀ s ∈ S, s ≤ p ∨ q ≤ s := by
  obtain ⟨a, ha, ha'⟩ := h1
  obtain ⟨b, hb, hb'⟩ := h2
  obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image (S.filter (· < m)) id
    ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩
  obtain ⟨q, hq, hqm⟩ := Finset.exists_min_image (S.filter (m < ·)) id
    ⟨b, Finset.mem_filter.2 ⟨hb, hb'⟩⟩
  rw [Finset.mem_filter] at hp hq
  refine ⟨p, hp.1, q, hq.1, hp.2, hq.2, fun s hs => ?_⟩
  rcases lt_trichotomy s m with h | rfl | h
  · exact .inl (hpm s (Finset.mem_filter.2 ⟨hs, h⟩))
  · exact absurd hs hm
  · exact .inr (hqm s (Finset.mem_filter.2 ⟨hs, h⟩))

/-- A neutral pair gives two points between which the clauses are unsatisfiable. -/
theorem IsSystem.exists_unsat_of_neutral (h : IsSystem (Finset.Icc 1 n) U D) {T B : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 n) (hB : B ⊆ Finset.Icc 1 n) (hBn : B.Nonempty) (hTB : Disjoint T B)
    (hN : ∀ G ∈ U ∪ D, (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G) ∨
      (¬ T ⊆ G ∧ ¬ B ⊆ G ∧ ¬ Disjoint T G ∧ ¬ Disjoint B G))
    (hlast : ∃ t ∈ T, ∀ b ∈ B, b < t) :
    ∃ p q, 1 ≤ p ∧ q ≤ n ∧ p < q ∧ GapUnsat U D p q := by
  classical
  by_contra hno
  have hY : ∀ p q, ∃ Y : Finset ℕ, 1 ≤ p → q ≤ n → p < q →
      (∀ W ∈ U, p ∈ W → q ∈ W → p < mn W → mn W < q → ¬ ∀ y ∈ Y, p < y → y < q → y ∈ W) ∧
      ∀ E ∈ D, p ∉ E → q ∉ E → p < mx E → mx E < q → ¬ ∀ y ∈ E, p < y → y < q → y ∈ Y := by
    intro p q
    by_cases hpq : 1 ≤ p ∧ q ≤ n ∧ p < q
    · obtain ⟨Y, hY⟩ := exists_of_not_gapUnsat
        (fun hg => hno ⟨p, q, hpq.1, hpq.2.1, hpq.2.2, hg⟩)
      exact ⟨Y, fun _ _ _ => hY⟩
    · exact ⟨∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hpq⟩
  choose Y hY using hY
  obtain ⟨t, ht, htB⟩ := hlast
  obtain ⟨b, hb⟩ := hBn
  let S := T ∪ B
  have hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n := fun s hs =>
    Finset.mem_Icc.1 ((Finset.mem_union.1 hs).elim (fun h => hT h) fun h => hB h)
  have htS : t ∈ S := Finset.mem_union_left _ ht
  have hTS : ∀ x ∈ T, x ∈ S := fun x hx => Finset.mem_union_left _ hx
  have hBS : ∀ x ∈ B, x ∈ S := fun x hx => Finset.mem_union_right _ hx
  let X := (Finset.Icc 1 n).filter fun x => x ∈ T ∨ (∀ s ∈ S, x < s) ∨
    ∃ p ∈ S, ∃ q ∈ S, p < x ∧ x < q ∧ (∀ s ∈ S, s ≤ p ∨ q ≤ s) ∧ x ∈ Y p q
  have hXsub : X ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hTX : T ⊆ X := fun x hx => Finset.mem_filter.2 ⟨hT hx, .inl hx⟩
  have hBX : ∀ x ∈ B, x ∉ X := by
    intro x hx hxX
    rcases (Finset.mem_filter.1 hxX).2 with h1 | h1 | ⟨p, hp, q, hq, h1, h2, h3, -⟩
    · exact Finset.disjoint_left.1 hTB h1 hx
    · exact (h1 x (hBS x hx)).false
    · have := h3 x (hBS x hx)
      omega
  -- between consecutive points of `S` the set `X` is the chosen one
  have hXY : ∀ p ∈ S, ∀ q ∈ S, (∀ s ∈ S, s ≤ p ∨ q ≤ s) → ∀ x, p < x → x < q →
      (x ∈ X ↔ x ∈ Y p q) := by
    intro p hp q hq hpq x hpx hxq
    constructor
    · intro hx
      rcases (Finset.mem_filter.1 hx).2 with h1 | h1 | ⟨p', hp', q', hq', h1, h2, h3, h4⟩
      · have := hpq x (hTS x h1)
        omega
      · have := h1 p hp
        omega
      · have e1 := hpq p' hp'
        have e2 := hpq q' hq'
        have e3 := h3 p hp
        have e4 := h3 q hq
        obtain rfl : p = p' := by omega
        obtain rfl : q = q' := by omega
        exact h4
    · intro hx
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩,
        .inr (.inr ⟨p, hp, q, hq, hpx, hxq, hpq, hx⟩)⟩
      have := (hS q hq).2
      omega
  have hXl : ¬ Low (Finset.Icc 1 n) X X := fun hl =>
    lt_asymm (htB b hb) (hl t (hTX ht) b (hB hb) (hBX b hb))
  rcases h.cover X hXsub hXl with ⟨W, hW, hXW, hl⟩ | ⟨E, hE, hEX, hl⟩
  · rw [low_iff hXsub, not_lt] at hl
    have hm := mn_spec W
    have hSW : ∀ s ∈ S, s ∈ W := by
      rcases hN W (Finset.mem_union_left _ hW) with h1 | h1 | h1
      · exact fun s hs => (Finset.mem_union.1 hs).elim (fun h => h1.1 h) fun h => h1.2 h
      · exact absurd (hXW (hTX ht)) (Finset.disjoint_left.1 h1.1 ht)
      · exact absurd (hTX.trans hXW) h1.1
    have hmS : mn W ∉ S := fun h1 => hm.2 (hSW _ h1)
    have hmn : mn W ≤ n := hl.trans (mx_le fun x hx => (Finset.mem_Icc.1 (hXsub hx)).2)
    by_cases h1 : ∃ s ∈ S, s < mn W
    · by_cases h2 : ∃ s ∈ S, mn W < s
      · obtain ⟨p, hp, q, hq, hpm, hmq, hpq⟩ := exists_consecutive hmS h1 h2
        refine (hY p q (hS p hp).1 (hS q hq).2 (hpm.trans hmq)).1 W hW (hSW p hp) (hSW q hq)
          hpm hmq fun y hy h3 h4 => hXW ((hXY p hp q hq hpq y h3 h4).2 hy)
      · -- the first gap is after `S`, and so is after `X`
        push Not at h2
        have : mx X ≤ mn W - 1 := by
          refine mx_le fun x hx => ?_
          have hlt : ∀ s ∈ S, s < mn W := fun s hs =>
            lt_of_le_of_ne (h2 s hs) fun he => hmS (he ▸ hs)
          rcases (Finset.mem_filter.1 hx).2 with h3 | h3 | ⟨p, hp, q, hq, h3, h4, -⟩
          · have := hlt x (hTS x h3)
            omega
          · have := h3 t htS
            have := hlt t htS
            omega
          · have := hlt q hq
            omega
        omega
    · push Not at h1
      refine hm.2 (hXW (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm.1, hmn⟩, .inr (.inl ?_)⟩))
      exact fun s hs => lt_of_le_of_ne (h1 s hs) fun he => hmS (he ▸ hs)
  · rw [low_iff (hEX.trans hXsub), not_lt] at hl
    have hx1 := mn_spec X
    have hm := mx_mem (G := E) (by omega)
    have hSE : ∀ s ∈ S, s ∉ E := by
      rcases hN E (Finset.mem_union_right _ hE) with h1 | h1 | h1
      · exact absurd (hEX (h1.2 hb)) (hBX b hb)
      · exact fun s hs => (Finset.mem_union.1 hs).elim (Finset.disjoint_left.1 h1.1 ·)
          (Finset.disjoint_left.1 h1.2 ·)
      · exact absurd (Finset.disjoint_left.2 fun x hx hx' => hBX x hx (hEX hx')) h1.2.2.2
    have hmS : mx E ∉ S := fun h1 => hSE _ h1 hm
    by_cases h1 : ∃ s ∈ S, s < mx E
    · by_cases h2 : ∃ s ∈ S, mx E < s
      · obtain ⟨p, hp, q, hq, hpm, hmq, hpq⟩ := exists_consecutive hmS h1 h2
        exact (hY p q (hS p hp).1 (hS q hq).2 (hpm.trans hmq)).2 E hE (hSE p hp) (hSE q hq)
          hpm hmq fun y hy h3 h4 => (hXY p hp q hq hpq y h3 h4).1 (hEX hy)
      · push Not at h2
        rcases (Finset.mem_filter.1 (hEX hm)).2 with h3 | h3 | ⟨p, hp, q, hq, h3, h4, -⟩
        · exact hmS (hTS _ h3)
        · exact (h3 t htS).not_ge (h2 t htS)
        · exact h4.not_ge (h2 q hq)
    · push Not at h1
      refine hx1.2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx1.1, ?_⟩, .inr (.inl ?_)⟩)
      · exact hl.trans (Finset.mem_Icc.1 (hXsub (hEX hm))).2
      · exact fun s hs => hl.trans_lt
          (lt_of_le_of_ne (h1 s hs) fun he => hmS (he ▸ hs))

/-- A system with at most `n - 2` members has two points between which the clauses are
unsatisfiable. -/
theorem IsSystem.exists_unsat (h : IsSystem (Finset.Icc 1 n) U D) (hc : (U ∪ D).card + 2 ≤ n) :
    ∃ p q, 1 ≤ p ∧ q ≤ n ∧ p < q ∧ GapUnsat U D p q := by
  obtain ⟨T, B, hT, hB, hTn, hBn, hTB, hN⟩ := exists_neutral (A := Finset.Icc 1 n) (C := U ∪ D)
    (fun G hG => (Finset.mem_union.1 hG).elim (h.up_sub G) (h.dn_sub G))
    (by rw [Nat.card_Icc]; omega)
  obtain ⟨t, ht, ht'⟩ := Finset.exists_max_image T id hTn
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image B id hBn
  simp only [id] at ht' hb'
  rcases lt_trichotomy t b with h1 | h1 | h1
  · refine h.exists_unsat_of_neutral hB hT hTn hTB.symm (fun G hG => ?_)
      ⟨b, hb, fun x hx => (ht' x hx).trans_lt h1⟩
    have := hN G hG
    tauto
  · exact absurd hb (Finset.disjoint_left.1 hTB (h1 ▸ ht))
  · exact h.exists_unsat_of_neutral hT hB hBn hTB hN ⟨t, ht, fun x hx => (hb' x hx).trans_lt h1⟩

/-- Unsatisfiable clauses between `p` and `q` contain a block of at least `q' - p'` of them that
belong to a shorter (or the same) interval. -/
theorem GapUnsat.exists_block (hg : GapUnsat U D p q) (hpq : p < q) :
    ∃ p' q', p ≤ p' ∧ q' ≤ q ∧ p' < q' ∧ ∃ F ⊆ U ∪ D, q' ≤ F.card + p' ∧ ∀ G ∈ F,
      (G ∈ U ∧ p' ∈ G ∧ q' ∈ G ∧ p' < mn G ∧ mn G < q') ∨
      (G ∈ D ∧ p' ∉ G ∧ q' ∉ G ∧ p' < mx G ∧ mx G < q') := by
  classical
  induction hk : q - p using Nat.strong_induction_on generalizing p q with
  | _ k ih =>
    subst hk
    let V : Finset ℕ → Finset ℕ := fun G =>
      if p ∈ G then Finset.Ioo p q \ G else Finset.Ioo p q ∩ G
    let F₀ := (U ∪ D).filter fun G =>
      (G ∈ U ∧ p ∈ G ∧ q ∈ G ∧ p < mn G ∧ mn G < q) ∨
      (G ∈ D ∧ p ∉ G ∧ q ∉ G ∧ p < mx G ∧ mx G < q)
    obtain ⟨F, hF, hun, hcard⟩ := exists_card_vars_lt F₀ V (fun G _ => p ∈ G) (by
      intro Y
      rcases hg Y with ⟨W, hW, h1, h2, h3, h4, h5⟩ | ⟨E, hE, h1, h2, h3, h4, h5⟩
      · refine ⟨W, Finset.mem_filter.2 ⟨Finset.mem_union_left _ hW, .inl ⟨hW, h1, h2, h3, h4⟩⟩, ?_⟩
        rintro ⟨y, hy, he⟩
        simp only [V, ite_eq_left h1, Finset.mem_sdiff, Finset.mem_Ioo] at hy
        exact hy.2 (h5 y (he.2 h1) hy.1.1 hy.1.2)
      · refine ⟨E, Finset.mem_filter.2 ⟨Finset.mem_union_right _ hE, .inr ⟨hE, h1, h2, h3, h4⟩⟩, ?_⟩
        rintro ⟨y, hy, he⟩
        simp only [V, ite_eq_right h1, Finset.mem_inter, Finset.mem_Ioo] at hy
        exact h1 (he.1 (h5 y hy.2 hy.1.1 hy.1.2)))
    have hF' : ∀ G ∈ F, (G ∈ U ∧ p ∈ G ∧ q ∈ G ∧ p < mn G ∧ mn G < q) ∨
        (G ∈ D ∧ p ∉ G ∧ q ∉ G ∧ p < mx G ∧ mx G < q) := fun G hG =>
      (Finset.mem_filter.1 (hF hG)).2
    by_cases hall : Finset.Ioo p q ⊆ F.biUnion V
    · refine ⟨p, q, le_rfl, le_rfl, hpq, F, hF.trans (Finset.filter_subset _ _), ?_, hF'⟩
      have := Finset.card_le_card hall
      rw [Nat.card_Ioo] at this
      omega
    · -- a point that no clause of `F` uses cuts the interval
      obtain ⟨z, hz, hzV⟩ := Finset.not_subset.1 hall
      rw [Finset.mem_Ioo] at hz
      have hzF : ∀ G ∈ F, (p ∈ G → z ∈ G) ∧ (p ∉ G → z ∉ G) := by
        intro G hG
        have hzG : z ∉ V G := fun h' => hzV (Finset.mem_biUnion.2 ⟨G, hG, h'⟩)
        constructor
        · intro hp
          by_contra hzn
          exact hzG (by simp only [V, ite_eq_left hp]; simp [hz, hzn])
        · intro hp hzn
          exact hzG (by simp only [V, ite_eq_right hp]; simp [hz, hzn])
      have hcut : GapUnsat U D p z ∨ GapUnsat U D z q := by
        by_contra hcut
        rw [not_or] at hcut
        obtain ⟨Y₁, h1, h1'⟩ := exists_of_not_gapUnsat hcut.1
        obtain ⟨Y₂, h2, h2'⟩ := exists_of_not_gapUnsat hcut.2
        obtain ⟨G, hG, hs⟩ := hun (Y₁.filter (· < z) ∪ Y₂.filter (z < ·))
        have mem : ∀ y, y ∈ Y₁.filter (· < z) ∪ Y₂.filter (z < ·) ↔
            (y ∈ Y₁ ∧ y < z) ∨ (y ∈ Y₂ ∧ z < y) := fun y => by simp
        rcases hF' G hG with ⟨hGU, hp, hq, h3, h4⟩ | ⟨hGD, hp, hq, h3, h4⟩
        · have hzG := (hzF G hG).1 hp
          have hin : ∀ y, (y ∈ Y₁ ∧ y < z) ∨ (y ∈ Y₂ ∧ z < y) → p < y → y < q → y ∈ G := by
            intro y hy h5 h6
            by_contra hyG
            refine hs ⟨y, ?_, by rw [mem]; exact ⟨fun _ => hp, fun _ => hy⟩⟩
            simp only [V, ite_eq_left hp]
            simp [h5, h6, hyG]
          rcases lt_trichotomy (mn G) z with h5 | h5 | h5
          · exact h1 G hGU hp hzG h3 h5 fun y hy h6 h7 => hin y (.inl ⟨hy, h7⟩) h6 (h7.trans hz.2)
          · exact (mn_spec G).2 (h5 ▸ hzG)
          · exact h2 G hGU hzG hq h5 h4 fun y hy h6 h7 => hin y (.inr ⟨hy, h6⟩) (hz.1.trans h6) h7
        · have hzG := (hzF G hG).2 hp
          have hin : ∀ y ∈ G, p < y → y < q → (y ∈ Y₁ ∧ y < z) ∨ (y ∈ Y₂ ∧ z < y) := by
            intro y hyG h5 h6
            by_contra hy
            refine hs ⟨y, ?_, by rw [mem]; exact ⟨fun h' => absurd h' hy, fun h' => absurd h' hp⟩⟩
            simp only [V, ite_eq_right hp]
            simp [h5, h6, hyG]
          rcases lt_trichotomy (mx G) z with h5 | h5 | h5
          · refine h1' G hGD hp hzG h3 h5 fun y hy h6 h7 => ?_
            rcases hin y hy h6 (h7.trans hz.2) with h8 | h8
            · exact h8.1
            · exact absurd h7 h8.2.not_gt
          · exact hzG (h5 ▸ mx_mem (by omega))
          · refine h2' G hGD hzG hq h5 h4 fun y hy h6 h7 => ?_
            rcases hin y hy (hz.1.trans h6) h7 with h8 | h8
            · exact absurd h6 h8.2.not_gt
            · exact h8.1
      rcases hcut with h' | h'
      · obtain ⟨p', q', h1, h2, h3⟩ := ih (z - p) (by omega) h' hz.1 rfl
        exact ⟨p', q', h1, h2.trans hz.2.le, h3⟩
      · obtain ⟨p', q', h1, h2, h3⟩ := ih (q - z) (by omega) h' hz.2 rfl
        exact ⟨p', q', hz.1.le.trans h1, h2, h3⟩

/-- **A small system has a tight block.** If a system on `{1, …, n}` has at most `n - 2` members,
there are `p < q` and at least `q - p` members, each of which contains `p` and `q` and has the first
gap strictly between them, or misses `p` and `q` and has the last point strictly between them. -/
theorem IsSystem.exists_block (h : IsSystem (Finset.Icc 1 n) U D) (hc : (U ∪ D).card + 2 ≤ n) :
    ∃ p q, 1 ≤ p ∧ q ≤ n ∧ p < q ∧ ∃ F ⊆ U ∪ D, q ≤ F.card + p ∧ ∀ G ∈ F,
      (G ∈ U ∧ p ∈ G ∧ q ∈ G ∧ p < mn G ∧ mn G < q) ∨
      (G ∈ D ∧ p ∉ G ∧ q ∉ G ∧ p < mx G ∧ mx G < q) := by
  obtain ⟨p, q, hp, hq, hpq, hg⟩ := h.exists_unsat hc
  obtain ⟨p', q', h1, h2, h3, h4⟩ := hg.exists_block hpq
  exact ⟨p', q', hp.trans h1, h2.trans hq, h3, h4⟩

end Block

section Balanced

variable {n : ℕ} {U D : Finset (Finset ℕ)}

/-- Between a neutral pair there is no second weight that is negative on every member which the pair
does not cut. -/
theorem IsSystem.false_of_weight (h : IsSystem (Finset.Icc 1 n) U D) {T B : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 n) (hB : B ⊆ Finset.Icc 1 n) (hBn : B.Nonempty) (hTB : Disjoint T B)
    (hN : ∀ G ∈ U ∪ D, (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G) ∨
      (¬ T ⊆ G ∧ ¬ B ⊆ G ∧ ¬ Disjoint T G ∧ ¬ Disjoint B G))
    (hlast : ∃ t ∈ T, ∀ b ∈ B, b < t) {w : ℕ → ℝ} (hw : ∑ x ∈ Finset.Icc 1 n, w x = 0)
    (hneg : ∀ G ∈ U ∪ D, (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G) → ∑ x ∈ G, w x < 0) :
    False := by
  classical
  obtain ⟨t, ht, htB⟩ := hlast
  obtain ⟨b, hb⟩ := hBn
  let X := (Finset.Icc 1 n).filter fun x => x ∈ T ∨ (x ∉ B ∧ 0 < w x)
  have hXsub : X ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hTX : T ⊆ X := fun x hx => Finset.mem_filter.2 ⟨hT hx, .inl hx⟩
  have hBX : ∀ x ∈ B, x ∉ X := fun x hx hxX =>
    (Finset.mem_filter.1 hxX).2.elim (fun h1 => Finset.disjoint_left.1 hTB h1 hx) fun h1 => h1.1 hx
  have hXl : ¬ Low (Finset.Icc 1 n) X X := fun hl =>
    lt_asymm (htB b hb) (hl t (hTX ht) b (hB hb) (hBX b hb))
  rcases h.cover X hXsub hXl with ⟨W, hW, hXW, -⟩ | ⟨E, hE, hEX, -⟩
  · have hWn := Finset.mem_union_left D hW
    have h1 : T ⊆ W ∧ B ⊆ W := by
      rcases hN W hWn with h1 | h1 | h1
      · exact h1
      · exact absurd (hXW (hTX ht)) (Finset.disjoint_left.1 h1.1 ht)
      · exact absurd (hTX.trans hXW) h1.1
    have h2 := hneg W hWn (.inl h1)
    have h3 := Finset.sum_sdiff (f := w) (h.up_sub W hW)
    have h4 : ∑ x ∈ Finset.Icc 1 n \ W, w x ≤ 0 := Finset.sum_nonpos fun x hx => by
      rw [Finset.mem_sdiff] at hx
      by_contra h5
      exact hx.2 (hXW (Finset.mem_filter.2 ⟨hx.1, .inr ⟨fun h6 => hx.2 (h1.2 h6), not_le.1 h5⟩⟩))
    linarith
  · have hEn := Finset.mem_union_right U hE
    have h0 : Disjoint B E := Finset.disjoint_left.2 fun x hx hx' => hBX x hx (hEX hx')
    have h1 : Disjoint T E := by
      rcases hN E hEn with h1 | h1 | h1
      · exact absurd (h1.2 hb) (Finset.disjoint_left.1 h0 hb)
      · exact h1.1
      · exact absurd h0 h1.2.2.2
    refine (hneg E hEn (.inr ⟨h1, h0⟩)).not_ge (Finset.sum_nonneg fun x hx => ?_)
    rcases (Finset.mem_filter.1 (hEX hx)).2 with h2 | h2
    · exact absurd hx (Finset.disjoint_left.1 h1 h2)
    · exact h2.2.le

/-- **A small system contains a balanced family.** If a system on `{1, …, n}` has at most `n - 2`
members, there are a neutral pair `T`, `B` and weights `a ≥ 0`, positive only on members that the
pair does not cut, such that every point is covered with the same positive total weight. -/
theorem IsSystem.exists_balanced (h : IsSystem (Finset.Icc 1 n) U D) (hc : (U ∪ D).card + 2 ≤ n) :
    ∃ T B : Finset ℕ, T ⊆ Finset.Icc 1 n ∧ B ⊆ Finset.Icc 1 n ∧ T.Nonempty ∧ B.Nonempty ∧
      Disjoint T B ∧ ∃ a : Finset ℕ → ℝ, (∀ G, 0 ≤ a G) ∧
      (∀ G, a G ≠ 0 → G ∈ U ∪ D ∧ ((T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G))) ∧
      ∃ c, 0 < c ∧ ∀ x ∈ Finset.Icc 1 n, ∑ G ∈ (U ∪ D).filter (x ∈ ·), a G = c := by
  classical
  have hsub : ∀ G ∈ U ∪ D, G ⊆ Finset.Icc 1 n := fun G hG =>
    (Finset.mem_union.1 hG).elim (h.up_sub G) (h.dn_sub G)
  obtain ⟨T, B, hT, hB, hTn, hBn, hTB, hN⟩ := exists_neutral (A := Finset.Icc 1 n) (C := U ∪ D)
    hsub (by rw [Nat.card_Icc]; omega)
  refine ⟨T, B, hT, hB, hTn, hBn, hTB, ?_⟩
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  let K := (U ∪ D).filter fun G => (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G)
  let e : ℕ → ℕ → ℝ := fun x => Pi.single x 1
  let v : Finset ℕ → ℕ → ℝ := fun G =>
    ∑ x ∈ G, e x - ((G.card : ℝ) / n) • ∑ x ∈ Finset.Icc 1 n, e x
  by_cases h0 : (0 : ℕ → ℝ) ∈ convexHull ℝ ((K.image v : Finset (ℕ → ℝ)) : Set (ℕ → ℝ))
  · obtain ⟨q, hq, hq1, hq0⟩ := Finset.mem_convexHull'.1 h0
    -- one member for each vector
    have hsec : ∀ y ∈ K.image v, ∃ G ∈ K, v G = y := fun y hy => Finset.mem_image.1 hy
    choose! s hsK hsv using hsec
    let a : Finset ℕ → ℝ := fun G => if G ∈ K ∧ s (v G) = G then q (v G) else 0
    have ha : ∀ g : Finset ℕ → ℝ, ∑ G ∈ U ∪ D, a G * g G = ∑ y ∈ K.image v, q y * g (s y) := by
      intro g
      have h1 : ∑ G ∈ U ∪ D, a G * g G
          = ∑ G ∈ (U ∪ D).filter (fun G => G ∈ K ∧ s (v G) = G), q (v G) * g G := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun G _ => by simp only [a]; split_ifs <;> simp
      rw [h1]
      refine Finset.sum_nbij' v s ?_ ?_ ?_ ?_ ?_
      · exact fun G hG => Finset.mem_image_of_mem v (Finset.mem_filter.1 hG).2.1
      · exact fun y hy => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 (hsK y hy)).1, hsK y hy, by rw [hsv y hy]⟩
      · exact fun G hG => (Finset.mem_filter.1 hG).2.2
      · exact fun y hy => hsv y hy
      · exact fun G hG => by rw [(Finset.mem_filter.1 hG).2.2]
    have hvx : ∀ G, ∀ x ∈ Finset.Icc 1 n, v G x = (if x ∈ G then 1 else 0) - (G.card : ℝ) / n := by
      intro G x hx
      simp only [v, e, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply,
        Finset.sum_ite_eq, smul_eq_mul]
      rw [ite_eq_left hx, mul_one]
    refine ⟨a, fun G => ?_, fun G hG => ?_, ∑ G ∈ U ∪ D, a G * ((G.card : ℝ) / n), ?_, ?_⟩
    · simp only [a]
      split_ifs with h1
      · exact hq _ (Finset.mem_image_of_mem v h1.1)
      · exact le_rfl
    · have h1 : G ∈ K := by
        by_contra h1
        exact hG (by simp [a, h1])
      exact Finset.mem_filter.1 h1
    · rw [ha]
      have hpos : ∀ y ∈ K.image v, (1 : ℝ) / n ≤ ((s y).card : ℝ) / n := by
        intro y hy
        have hG := (Finset.mem_filter.1 (hsK y hy)).1
        have hne : (s y).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          rw [he] at hG
          exact (Finset.mem_union.1 hG).elim (fun h1 => h.up_gap _ h1 (by simp [Low]))
            fun h1 => h.dn_gap _ h1 (by simp [Low])
        have : (1 : ℝ) ≤ (s y).card := by exact_mod_cast hne.card_pos
        gcongr
      calc (0 : ℝ) < 1 / n := by positivity
        _ = ∑ y ∈ K.image v, q y * (1 / n) := by rw [← Finset.sum_mul, hq1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hpos y hy) (hq y hy)
    · intro x hx
      have h1 : ∑ G ∈ U ∪ D, a G * v G x = 0 := by
        rw [ha fun G => v G x]
        have := congrFun hq0 x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun y hy => by rw [hsv y hy]
      have h2 : ∑ G ∈ U ∪ D, a G * v G x
          = ∑ G ∈ (U ∪ D).filter (x ∈ ·), a G - ∑ G ∈ U ∪ D, a G * ((G.card : ℝ) / n) := by
        rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [hvx G x hx]
        split_ifs <;> ring
      linarith
  · -- otherwise a functional is positive on all the vectors, and gives the second weight
    exfalso
    obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((K.image v).finite_toSet.isClosed_convexHull ℝ) h0
    rw [map_zero] at hf0
    let F : ℝ := ∑ x ∈ Finset.Icc 1 n, f (e x)
    let w : ℕ → ℝ := fun x => F / n - f (e x)
    have hwG : ∀ G : Finset ℕ, ∑ x ∈ G, w x = - f (v G) := by
      intro G
      simp only [w, v, F, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, map_sub, map_sum,
        map_smul, smul_eq_mul]
      ring
    have hw : ∑ x ∈ Finset.Icc 1 n, w x = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      rw [mul_div_cancel₀ _ hn]
      exact sub_self _
    have hneg : ∀ G ∈ U ∪ D, (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G) →
        ∑ x ∈ G, w x < 0 := by
      intro G hG hK
      have h1 : v G ∈ convexHull ℝ ((K.image v : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.2
          (Finset.mem_image_of_mem v (Finset.mem_filter.2 ⟨hG, hK⟩)))
      have := hfu _ h1
      rw [hwG]
      linarith
    obtain ⟨t, ht, ht'⟩ := Finset.exists_max_image T id hTn
    obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image B id hBn
    simp only [id] at ht' hb'
    rcases lt_trichotomy t b with h1 | h1 | h1
    · refine h.false_of_weight hB hT hTn hTB.symm (fun G hG => ?_)
        ⟨b, hb, fun x hx => (ht' x hx).trans_lt h1⟩ hw fun G hG hK => hneg G hG ?_
      · have := hN G hG
        tauto
      · tauto
    · exact Finset.disjoint_left.1 hTB (h1 ▸ ht) hb
    · exact h.false_of_weight hT hB hBn hTB hN ⟨t, ht, fun x hx => (hb' x hx).trans_lt h1⟩ hw hneg

/-- **The conjecture holds without a linear relation.** If the indicator functions of the members
satisfy no relation with a constant on the right, there are at least `n - 1` members. -/
theorem IsSystem.le_card_of_independent (h : IsSystem (Finset.Icc 1 n) U D)
    (hli : ∀ (a : Finset ℕ → ℝ) (c : ℝ), (∀ G, 0 ≤ a G) →
      (∀ x ∈ Finset.Icc 1 n, ∑ G ∈ (U ∪ D).filter (x ∈ ·), a G = c) → c = 0) :
    n ≤ (U ∪ D).card + 1 := by
  by_contra hc
  obtain ⟨T, B, -, -, -, -, -, a, ha, -, c, hc0, hac⟩ := h.exists_balanced (by omega)
  exact hc0.ne' (hli a c ha hac)

/-- The indicator function of `G`. -/
noncomputable def ind (G : Finset ℕ) : ℕ → ℝ := fun x => if x ∈ G then 1 else 0

open scoped Classical in
/-- **The conjecture holds if the rank is at least `n - 1`.** If the indicator functions of the
members and of `{1, …, n}` span a space of dimension at least `n - 1`, there are at least `n - 1`
members. -/
theorem IsSystem.le_card_of_finrank (h : IsSystem (Finset.Icc 1 n) U D)
    (hr : n ≤ Module.finrank ℝ
      (Submodule.span ℝ (insert (ind (Finset.Icc 1 n)) ((U ∪ D).image ind : Set (ℕ → ℝ)))) + 1) :
    n ≤ (U ∪ D).card + 1 := by
  by_contra hc
  obtain ⟨T, B, -, -, -, -, -, a, -, -, c, hc0, hac⟩ := h.exists_balanced (by omega)
  have hsub : ∀ G ∈ U ∪ D, G ⊆ Finset.Icc 1 n := fun G hG =>
    (Finset.mem_union.1 hG).elim (h.up_sub G) (h.dn_sub G)
  have h1 : ind (Finset.Icc 1 n) = c⁻¹ • ∑ G ∈ U ∪ D, a G • ind G := by
    ext x
    simp only [ind, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hx : x ∈ Finset.Icc 1 n
    · rw [← Finset.sum_filter, hac x hx, ite_eq_left hx, inv_mul_cancel₀ hc0.ne']
    · rw [ite_eq_right hx, Finset.sum_eq_zero fun G hG => ite_eq_right fun h' => hx (hsub G hG h'),
        mul_zero]
  have h2 : ind (Finset.Icc 1 n) ∈ Submodule.span ℝ ((U ∪ D).image ind : Set (ℕ → ℝ)) := by
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun G hG => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem ind hG))
  rw [Submodule.span_insert_eq_span h2] at hr
  have h3 : Module.finrank ℝ (Submodule.span ℝ ((U ∪ D).image ind : Set (ℕ → ℝ)))
      ≤ ((U ∪ D).image ind).card := finrank_span_finset_le_card _
  have h4 := Finset.card_image_le (s := U ∪ D) (f := ind)
  omega

end Balanced

section Whole

variable {n : ℕ} {U D : Finset (Finset ℕ)}

/-- A small system has a non-empty set `S` such that every `Y` lies in a member of `U` that contains
`S`, or contains a member of `D` that misses `S`. -/
theorem IsSystem.exists_whole_block (h : IsSystem (Finset.Icc 1 n) U D)
    (hc : (U ∪ D).card + 2 ≤ n) :
    ∃ S ⊆ Finset.Icc 1 n, S.Nonempty ∧ ∀ Y ⊆ Finset.Icc 1 n,
      (∃ W ∈ U, S ⊆ W ∧ Y ⊆ W) ∨ ∃ E ∈ D, Disjoint S E ∧ E ⊆ Y := by
  classical
  obtain ⟨T, B, hT, hB, hTn, hBn, hTB, hN⟩ := exists_neutral (A := Finset.Icc 1 n) (C := U ∪ D)
    (fun G hG => (Finset.mem_union.1 hG).elim (h.up_sub G) (h.dn_sub G))
    (by rw [Nat.card_Icc]; omega)
  refine ⟨T ∪ B, Finset.union_subset hT hB, hTn.mono Finset.subset_union_left, ?_⟩
  -- one of the two sets has the last point of the union
  have key : ∀ T B : Finset ℕ, T ⊆ Finset.Icc 1 n → B ⊆ Finset.Icc 1 n → B.Nonempty →
      Disjoint T B → (∀ G ∈ U ∪ D, (T ⊆ G ∧ B ⊆ G) ∨ (Disjoint T G ∧ Disjoint B G) ∨
        (¬ T ⊆ G ∧ ¬ B ⊆ G ∧ ¬ Disjoint T G ∧ ¬ Disjoint B G)) → (∃ t ∈ T, ∀ b ∈ B, b < t) →
      ∀ Y ⊆ Finset.Icc 1 n,
        (∃ W ∈ U, T ∪ B ⊆ W ∧ Y ⊆ W) ∨ ∃ E ∈ D, Disjoint (T ∪ B) E ∧ E ⊆ Y := by
    intro T B hT hB ⟨b, hb⟩ hTB hN ⟨t, ht, htB⟩ Y hY
    have hbX : b ∉ T ∪ (Y \ (T ∪ B)) := fun h1 => (Finset.mem_union.1 h1).elim
      (fun h1 => Finset.disjoint_left.1 hTB h1 hb)
      fun h1 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_right _ hb)
    rcases h.cover (T ∪ (Y \ (T ∪ B))) (Finset.union_subset hT (Finset.sdiff_subset.trans hY))
      (fun hl => lt_asymm (htB b hb) (hl t (Finset.mem_union_left _ ht) b (hB hb) hbX)) with
      ⟨W, hW, hXW, -⟩ | ⟨E, hE, hEX, -⟩
    · have hTW := Finset.union_subset_left hXW
      have hBW : B ⊆ W := by
        rcases hN W (Finset.mem_union_left _ hW) with h1 | h1 | h1
        · exact h1.2
        · exact absurd (hTW ht) (Finset.disjoint_left.1 h1.1 ht)
        · exact absurd hTW h1.1
      refine .inl ⟨W, hW, Finset.union_subset hTW hBW, fun y hy => ?_⟩
      by_cases hyS : y ∈ T ∪ B
      · exact Finset.union_subset hTW hBW hyS
      · exact hXW (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hy, hyS⟩))
    · have hBE : Disjoint B E := Finset.disjoint_left.2 fun x hx hx' =>
        (Finset.mem_union.1 (hEX hx')).elim (fun h1 => Finset.disjoint_left.1 hTB h1 hx)
          fun h1 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_right _ hx)
      have hTE : Disjoint T E := by
        rcases hN E (Finset.mem_union_right _ hE) with h1 | h1 | h1
        · exact absurd (h1.2 hb) (Finset.disjoint_left.1 hBE hb)
        · exact h1.1
        · exact absurd hBE h1.2.2.2
      refine .inr ⟨E, hE, Finset.disjoint_union_left.2 ⟨hTE, hBE⟩, fun x hx => ?_⟩
      exact (Finset.mem_union.1 (hEX hx)).elim
        (fun h1 => absurd hx (Finset.disjoint_left.1 hTE h1)) fun h1 => (Finset.mem_sdiff.1 h1).1
  obtain ⟨t, ht, ht'⟩ := Finset.exists_max_image T id hTn
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image B id hBn
  simp only [id] at ht' hb'
  rcases lt_trichotomy t b with h1 | h1 | h1
  · rw [Finset.union_comm]
    exact key B T hB hT hTn hTB.symm (fun G hG => by have := hN G hG; tauto)
      ⟨b, hb, fun x hx => (ht' x hx).trans_lt h1⟩
  · exact absurd hb (Finset.disjoint_left.1 hTB (h1 ▸ ht))
  · exact key T B hT hB hBn hTB hN ⟨t, ht, fun x hx => (hb' x hx).trans_lt h1⟩

/-- In such a block every member with both roles begins after the end of a lower set of the block,
or ends before the first gap of an upper one, or is itself in the block. -/
theorem IsSystem.ends_of_whole_block (h : IsSystem (Finset.Icc 1 n) U D) {S G : Finset ℕ}
    (hS : ∀ Y ⊆ Finset.Icc 1 n, (∃ W ∈ U, S ⊆ W ∧ Y ⊆ W) ∨ ∃ E ∈ D, Disjoint S E ∧ E ⊆ Y)
    (hU : G ∈ U) (hD : G ∈ D) :
    (∃ W ∈ U, S ⊆ W ∧ G ⊆ W ∧ (G = W ∨ mx G < mn W)) ∨
      ∃ E ∈ D, Disjoint S E ∧ E ⊆ G ∧ (E = G ∨ mx E < mn G) := by
  rcases hS G (h.up_sub G hU) with ⟨W, hW, h1, h2⟩ | ⟨E, hE, h1, h2⟩
  · exact .inl ⟨W, hW, h1, h2, h2.eq_or_ssubset.imp_right fun h3 =>
      (low_iff (h.dn_sub G hD)).1 (h.low G hD W hW h3)⟩
  · exact .inr ⟨E, hE, h1, h2, h2.eq_or_ssubset.imp_right fun h3 =>
      (low_iff (h.dn_sub E hE)).1 (h.low E hE G hU h3)⟩

end Whole

section Count

variable {α : Type*} [LinearOrder α] {S G : Finset α} {U D F : Finset (Finset α)} {p q : α}

/-- The members that block a set inside `{s ∈ S | s ≤ p}` are at least as many as in a system on
these points. -/
theorem IsSystem.card_lower [DecidableEq (Finset α)] (h : IsSystem S U D)
    (hb : ∀ U' D', IsSystem (S.filter (· ≤ p)) U' D' →
      (S.filter (· ≤ p)).card ≤ (U' ∪ D').card + 1) :
    (S.filter (· ≤ p)).card ≤ ((U ∪ D).filter fun G =>
      (G ∈ U ∧ ∃ a ∈ G, a ≤ p ∧ ∃ m ∈ S, m ∉ G ∧ m ≤ a) ∨ (G ∈ D ∧ ∀ s ∈ G, s ≤ p)).card + 1 := by
  classical
  let P := S.filter (· ≤ p)
  have hP : ∀ x, x ∈ P ↔ x ∈ S ∧ x ≤ p := fun x => Finset.mem_filter
  have hsys : IsSystem P ((U.image (· ∩ P)).filter fun W => ¬ Low P W W) (D.filter (· ⊆ P)) := by
    refine ⟨fun W hW => ?_, fun W hW => (Finset.mem_filter.1 hW).2,
      fun T hT => (Finset.mem_filter.1 hT).2, fun T hT => ?_, fun T hT W hW hTW => ?_,
      fun X hX hl => ?_⟩
    · obtain ⟨W₀, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hW).1
      exact Finset.inter_subset_right
    · rw [Finset.mem_filter] at hT
      obtain ⟨a, ha, m, hm, hmT, hma⟩ := not_low_iff.1 (h.dn_gap T hT.1)
      exact not_low_iff.2 ⟨a, ha, m, (hP m).2 ⟨hm, hma.trans ((hP a).1 (hT.2 ha)).2⟩, hmT, hma⟩
    · rw [Finset.mem_filter] at hT
      obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hW).1
      have hne : T ≠ W₀ := by
        rintro rfl
        exact hTW.ne (Finset.inter_eq_left.2 hT.2).symm
      have := h.low T hT.1 W₀ hW₀ ((hTW.subset.trans Finset.inter_subset_left).ssubset_of_ne hne)
      exact fun t ht m hm hmW => this t ht m ((hP m).1 hm).1
        fun h' => hmW (Finset.mem_inter.2 ⟨h', hm⟩)
    · obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hl
      rcases h.cover X (hX.trans (Finset.filter_subset _ _))
        (not_low_iff.2 ⟨a, ha, m, ((hP m).1 hm).1, hmX, hma⟩) with
        ⟨W, hW, hXW, hl'⟩ | ⟨T, hT, hTX, hl'⟩
      · obtain ⟨b, hb', k, hk, hkW, hkb⟩ := not_low_iff.1 hl'
        have hkP : k ∈ P := (hP k).2 ⟨hk, hkb.trans ((hP b).1 (hX hb')).2⟩
        have hXW' : X ⊆ W ∩ P := Finset.subset_inter hXW hX
        have hkW' : k ∉ W ∩ P := fun h' => hkW (Finset.mem_inter.1 h').1
        exact .inl ⟨W ∩ P, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hW,
          not_low_iff.2 ⟨b, hXW' hb', k, hkP, hkW', hkb⟩⟩, hXW',
          not_low_iff.2 ⟨b, hb', k, hkP, hkW', hkb⟩⟩
      · obtain ⟨b, hb', k, hk, hkX, hkb⟩ := not_low_iff.1 hl'
        exact .inr ⟨T, Finset.mem_filter.2 ⟨hT, hTX.trans hX⟩, hTX, not_low_iff.2
          ⟨b, hb', k, (hP k).2 ⟨hk, hkb.trans ((hP b).1 (hX (hTX hb'))).2⟩, hkX, hkb⟩⟩
  refine (hb _ _ hsys).trans (Nat.add_le_add_right ?_ 1)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := (· ∩ P)))
  intro X hX
  rcases Finset.mem_union.1 hX with hX | hX <;> rw [Finset.mem_filter] at hX
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hX.1
    obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hX.2
    refine Finset.mem_image.2 ⟨W, Finset.mem_filter.2 ⟨Finset.mem_union_left _ hW, .inl ⟨hW, a,
      (Finset.mem_inter.1 ha).1, ((hP a).1 (Finset.mem_inter.1 ha).2).2, m, ((hP m).1 hm).1,
      fun h' => hmX (Finset.mem_inter.2 ⟨h', hm⟩), hma⟩⟩, rfl⟩
  · exact Finset.mem_image.2 ⟨X, Finset.mem_filter.2 ⟨Finset.mem_union_right _ hX.1,
      .inr ⟨hX.1, fun s hs => ((hP s).1 (hX.2 hs)).2⟩⟩, Finset.inter_eq_left.2 hX.2⟩

/-- The members that block a set containing all points before `q` are at least as many as in a system
on the points from `q` on. -/
theorem IsSystem.card_upper [DecidableEq (Finset α)] (h : IsSystem S U D)
    (hb : ∀ U' D', IsSystem (S.filter (q ≤ ·)) U' D' →
      (S.filter (q ≤ ·)).card ≤ (U' ∪ D').card + 1) :
    (S.filter (q ≤ ·)).card ≤ ((U ∪ D).filter fun G =>
      (G ∈ U ∧ ∀ s ∈ S, s < q → s ∈ G) ∨
      (G ∈ D ∧ ∃ a ∈ G, ∃ m ∈ S, m ∉ G ∧ q ≤ m ∧ m ≤ a)).card + 1 := by
  let Q := S.filter (q ≤ ·)
  have : ∀ T, Decidable (Low Q T T) := fun _ => Classical.propDecidable _
  have hQ : ∀ x, x ∈ Q ↔ x ∈ S ∧ q ≤ x := fun x => Finset.mem_filter
  have hsys : IsSystem Q ((U.filter fun W => ∀ s ∈ S, s < q → s ∈ W).image (· ∩ Q))
      ((D.image (· ∩ Q)).filter fun T => ¬ Low Q T T) := by
    refine ⟨fun W hW => ?_, fun W hW => ?_, fun T hT => ?_,
      fun T hT => (Finset.mem_filter.1 hT).2, fun T hT W hW hTW => ?_, fun X hX hl => ?_⟩
    · obtain ⟨W₀, -, rfl⟩ := Finset.mem_image.1 hW
      exact Finset.inter_subset_right
    · obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.1 hW
      rw [Finset.mem_filter] at hW₀
      obtain ⟨a, ha, m, hm, hmW, hma⟩ := not_low_iff.1 (h.up_gap W₀ hW₀.1)
      have hqm : q ≤ m := not_lt.1 fun h' => hmW (hW₀.2 m hm h')
      exact not_low_iff.2 ⟨a, Finset.mem_inter.2 ⟨ha, (hQ a).2 ⟨h.up_sub W₀ hW₀.1 ha, hqm.trans hma⟩⟩,
        m, (hQ m).2 ⟨hm, hqm⟩, fun h' => hmW (Finset.mem_inter.1 h').1, hma⟩
    · obtain ⟨T₀, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hT).1
      exact Finset.inter_subset_right
    · obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hT).1
      obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.1 hW
      rw [Finset.mem_filter] at hW₀
      have hsub : T₀ ⊆ W₀ := by
        intro x hx
        have hxS := h.dn_sub T₀ hT₀ hx
        by_cases hxq : x < q
        · exact hW₀.2 x hxS hxq
        · exact (Finset.mem_inter.1 (hTW.subset (Finset.mem_inter.2
            ⟨hx, (hQ x).2 ⟨hxS, not_lt.1 hxq⟩⟩))).1
      have hne : T₀ ≠ W₀ := by
        rintro rfl
        exact hTW.ne rfl
      have := h.low T₀ hT₀ W₀ hW₀.1 (hsub.ssubset_of_ne hne)
      exact fun t ht m hm hmW => this t (Finset.mem_inter.1 ht).1 m ((hQ m).1 hm).1
        fun h' => hmW (Finset.mem_inter.2 ⟨h', hm⟩)
    · obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hl
      -- add all the points before `q`
      let X₀ := X ∪ S.filter (· < q)
      have hX₀ : ∀ x, x ∈ X₀ ↔ x ∈ X ∨ (x ∈ S ∧ x < q) := fun x => by
        simp only [X₀, Finset.mem_union, Finset.mem_filter]
      have hX₀S : X₀ ⊆ S := fun x hx =>
        ((hX₀ x).1 hx).elim (fun h' => ((hQ x).1 (hX h')).1) fun h' => h'.1
      have out : ∀ k ∈ S, k ∉ X₀ → q ≤ k ∧ k ∉ X := fun k hk h' =>
        ⟨not_lt.1 fun h'' => h' ((hX₀ k).2 (.inr ⟨hk, h''⟩)), fun h'' => h' ((hX₀ k).2 (.inl h''))⟩
      have big : ∀ x ∈ X₀, q ≤ x → x ∈ X := fun x hx hqx =>
        ((hX₀ x).1 hx).elim id fun h' => absurd h'.2 hqx.not_gt
      have hmX₀ : m ∉ X₀ := fun h' => hmX (big m h' ((hQ m).1 hm).2)
      rcases h.cover X₀ hX₀S (not_low_iff.2
        ⟨a, (hX₀ a).2 (.inl ha), m, ((hQ m).1 hm).1, hmX₀, hma⟩) with
        ⟨W, hW, hXW, hl'⟩ | ⟨T, hT, hTX, hl'⟩
      · obtain ⟨b, hb', k, hk, hkW, hkb⟩ := not_low_iff.1 hl'
        have hqk := (out k hk fun h' => hkW (hXW h')).1
        exact .inl ⟨W ∩ Q, Finset.mem_image_of_mem _ (Finset.mem_filter.2
          ⟨hW, fun s hs hsq => hXW ((hX₀ s).2 (.inr ⟨hs, hsq⟩))⟩),
          fun x hx => Finset.mem_inter.2 ⟨hXW ((hX₀ x).2 (.inl hx)), hX hx⟩,
          not_low_iff.2 ⟨b, big b hb' (hqk.trans hkb), k, (hQ k).2 ⟨hk, hqk⟩,
            fun h' => hkW (Finset.mem_inter.1 h').1, hkb⟩⟩
      · obtain ⟨b, hb', k, hk, hkX, hkb⟩ := not_low_iff.1 hl'
        obtain ⟨hqk, hkX'⟩ := out k hk hkX
        have hbT : b ∈ T ∩ Q := Finset.mem_inter.2
          ⟨hb', (hQ b).2 ⟨h.dn_sub T hT hb', hqk.trans hkb⟩⟩
        exact .inr ⟨T ∩ Q, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hT, not_low_iff.2
          ⟨b, hbT, k, (hQ k).2 ⟨hk, hqk⟩, fun h' => hkX (hTX (Finset.mem_inter.1 h').1), hkb⟩⟩,
          fun x hx => big x (hTX (Finset.mem_inter.1 hx).1) ((hQ x).1 (Finset.mem_inter.1 hx).2).2,
          not_low_iff.2 ⟨b, hbT, k, (hQ k).2 ⟨hk, hqk⟩, hkX', hkb⟩⟩
  refine (hb _ _ hsys).trans (Nat.add_le_add_right ?_ 1)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := (· ∩ Q)))
  intro X hX
  rcases Finset.mem_union.1 hX with hX | hX
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hX
    rw [Finset.mem_filter] at hW
    exact Finset.mem_image.2 ⟨W, Finset.mem_filter.2 ⟨Finset.mem_union_left _ hW.1, .inl hW⟩, rfl⟩
  · rw [Finset.mem_filter] at hX
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hX.1
    obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hX.2
    exact Finset.mem_image.2 ⟨T, Finset.mem_filter.2 ⟨Finset.mem_union_right _ hT, .inr ⟨hT, a,
      (Finset.mem_inter.1 ha).1, m, ((hQ m).1 hm).1,
      fun h' => hmX (Finset.mem_inter.2 ⟨h', hm⟩), ((hQ m).1 hm).2, hma⟩⟩, rfl⟩

/-- **The members outside a whole block.** Let `F` be members, the upper ones containing all points
up to `p` and from `q` on, the lower ones strictly between `p` and `q`, such that every set lies in
one of the upper ones or contains one of the lower ones. If the conjecture holds on the points up to
`p` and on the points from `q` on, then besides `F` there are as many members as it gives for both
sides together. -/
theorem IsSystem.card_add_card_le [DecidableEq (Finset α)] (h : IsSystem S U D)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p < q)
    (hlow : ∀ U' D', IsSystem (S.filter (· ≤ p)) U' D' →
      (S.filter (· ≤ p)).card ≤ (U' ∪ D').card + 1)
    (hupp : ∀ U' D', IsSystem (S.filter (q ≤ ·)) U' D' →
      (S.filter (q ≤ ·)).card ≤ (U' ∪ D').card + 1)
    (hF : ∀ G ∈ F, (G ∈ U ∧ ∀ s ∈ S, s ≤ p ∨ q ≤ s → s ∈ G) ∨ (G ∈ D ∧ ∀ s ∈ G, p < s ∧ s < q))
    (hun : ∀ Y ⊆ S, (∃ W ∈ U, (∀ s ∈ S, s ≤ p ∨ q ≤ s → s ∈ W) ∧ Y ⊆ W) ∨
      ∃ E ∈ D, (∀ s ∈ E, p < s ∧ s < q) ∧ E ⊆ Y) :
    (S.filter (· ≤ p)).card + (S.filter (q ≤ ·)).card + F.card ≤ (U ∪ D).card + 2 := by
  classical
  have h1 := h.card_lower hlow
  have h2 := h.card_upper hupp
  set L := (U ∪ D).filter fun G =>
    (G ∈ U ∧ ∃ a ∈ G, a ≤ p ∧ ∃ m ∈ S, m ∉ G ∧ m ≤ a) ∨ (G ∈ D ∧ ∀ s ∈ G, s ≤ p) with hL
  set R := (U ∪ D).filter fun G => (G ∈ U ∧ ∀ s ∈ S, s < q → s ∈ G) ∨
    (G ∈ D ∧ ∃ a ∈ G, ∃ m ∈ S, m ∉ G ∧ q ≤ m ∧ m ≤ a) with hR
  have hLR : Disjoint L R := by
    refine Finset.disjoint_left.2 fun G hG hG' => ?_
    rcases (Finset.mem_filter.1 hG).2 with ⟨hGU, a, ha, hap, m, hm, hmG, hma⟩ | ⟨hGD, hGp⟩ <;>
      rcases (Finset.mem_filter.1 hG').2 with ⟨hGU', hGq⟩ | ⟨hGD', b, hb, k, hk, hkG, hqk, hkb⟩
    · exact hmG (hGq m hm ((hma.trans hap).trans_lt hpq))
    · -- a member with both roles: the block forbids it
      rcases hun G (h.up_sub G hGU) with ⟨W, hW, hWf, hGW⟩ | ⟨E, hE, hEf, hEG⟩
      · have hne : G ≠ W := fun he => hmG (he ▸ hWf m hm (.inl (hma.trans hap)))
        obtain ⟨-, -, c, hc, hcW, -⟩ := not_low_iff.1 (h.up_gap W hW)
        have hcq : c < q := not_le.1 fun h' => hcW (hWf c hc (.inr h'))
        exact ((h.low G hGD' W hW (hGW.ssubset_of_ne hne) b hb c hc hcW).trans hcq).not_ge
          (hqk.trans hkb)
      · have hne : E ≠ G := fun he => ((hEf a (he ▸ ha)).1).not_ge hap
        obtain ⟨c, hc, -⟩ := not_low_iff.1 (h.dn_gap E hE)
        exact ((hEf c hc).1.trans (h.low E hE G hGU (hEG.ssubset_of_ne hne) c hc m hm hmG)).not_ge
          (hma.trans hap)
    · obtain ⟨a, ha, m, hm, hmG, hma⟩ := not_low_iff.1 (h.up_gap G hGU')
      exact hmG (hGq m hm ((hma.trans (hGp a ha)).trans_lt hpq))
    · exact ((hqk.trans hkb).trans (hGp b hb)).not_gt hpq
  have hFL : Disjoint F L := by
    refine Finset.disjoint_left.2 fun G hG hG' => ?_
    rcases hF G hG with ⟨hGU, hGf⟩ | ⟨hGD, hGf⟩ <;>
      rcases (Finset.mem_filter.1 hG').2 with ⟨-, a, ha, hap, m, hm, hmG, hma⟩ | ⟨-, hGp⟩
    · exact hmG (hGf m hm (.inl (hma.trans hap)))
    · exact (hGp q (hGf q hq (.inr le_rfl))).not_gt hpq
    · exact (hGf a ha).1.not_ge hap
    · obtain ⟨a, ha, -⟩ := not_low_iff.1 (h.dn_gap G hGD)
      exact (hGf a ha).1.not_ge (hGp a ha)
  have hFR : Disjoint F R := by
    refine Finset.disjoint_left.2 fun G hG hG' => ?_
    rcases hF G hG with ⟨hGU, hGf⟩ | ⟨hGD, hGf⟩ <;>
      rcases (Finset.mem_filter.1 hG').2 with ⟨-, hGq⟩ | ⟨-, b, hb, k, hk, hkG, hqk, hkb⟩
    · obtain ⟨a, ha, m, hm, hmG, hma⟩ := not_low_iff.1 (h.up_gap G hGU)
      exact hmG ((lt_or_ge m q).elim (hGq m hm) fun h' => hGf m hm (.inr h'))
    · exact hkG (hGf k hk (.inr hqk))
    · exact (hGf p (hGq p hp hpq)).1.false
    · exact (hGf b hb).2.not_ge (hqk.trans hkb)
  have hFs : F ⊆ U ∪ D := fun G hG => (hF G hG).elim (fun h' => Finset.mem_union_left _ h'.1)
    fun h' => Finset.mem_union_right _ h'.1
  have h3 : (F ∪ (L ∪ R)).card ≤ (U ∪ D).card := Finset.card_le_card
    (Finset.union_subset hFs (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hFL, hFR⟩),
    Finset.card_union_of_disjoint hLR] at h3
  omega

end Count

end TwoChains
