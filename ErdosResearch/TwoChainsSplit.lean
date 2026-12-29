module
public import ErdosResearch.TwoChainsNeutral
public import Mathlib.Logic.Relation

/-!
# The ends of the members of a system: a component, a split at a point, intervals

Notation as in `ErdosResearch.TwoChainsSystem` and `ErdosResearch.TwoChainsEnds`, for the ground set
`{1, …, n}`: `mn G` is the least missing point, `mx G` the greatest point. The conjecture
`|U ∪ D| ≥ n - 1` for systems is **not proved here**.

* `IsSystem.eqvGen_one`: in the graph on `{1, …, n}` with one edge `{mn G, mx G}` for each member,
  the points `1` and `n` are in the same component.
* `not_blocks_both`: no member blocks both a set with greatest point `z` and a set with least missing
  point `z`. So `z` divides the members into two parts that solve separate problems.
* `le_card_of_split`: a point `z` gives every member at most one of the numbers `mn G`, `mx G - 1`:
  `mn G` if `mn G < z` and `z ∈ G`, or if `z < mn G`; `mx G - 1` if `mx G < z`, or if `z < mx G` and
  `z ∉ G`. If all of `1, …, n - 1` are given for some `z`, there are at least `n - 1` members.
* `IsSystem.gapUnsat_or`: for `p < q`, the members strictly between `p` and `q` block every choice
  there (`GapUnsat`, `ErdosResearch.TwoChainsNeutral`), or some `W ∈ U` with `mn W = p` contains
  `q`, or some `T ∈ D` with `mx T = q` misses `p`.
* `IsSystem.exists_gapUnsat_of_card`: so in a system with at most `n - 2` members every `z` that is
  no `mn W`, `W ∈ U`, and no `mx T`, `T ∈ D`, is an end of an interval with `GapUnsat`.
* `IsSystem.le_card_of_separated`: there are at least `n - 1` members if `mn W < z` for all `W ∈ U`
  and `z < mx T` for all `T ∈ D`. So the conjecture holds for these systems, and
  `IsMaximal.two_mul_le_of_separated` gives the bound `2 n` for the families.
* `IsSystem.exists_of_not_end`: a point `y + 1` that is no end of a member, in a system where every
  member has both roles, forces two members `W ∌ y` and `T ∋ y` with `T ⊆ W ∪ {y}`; so `2 ≤ y` and
  `{y}` is not a member (`IsSystem.singleton_notMem_of_not_end`).

See `notes/two-chains-split.md`.
-/

@[expose] public section

namespace TwoChains

open Finset

variable {n z : ℕ} {U D F : Finset (Finset ℕ)} {G T W X R : Finset ℕ}

/-- `mn W ≤ mx T` is strict if `T ⊆ W`. -/
theorem lt_of_not_low (hT : T ⊆ Icc 1 n) (hTW : T ⊆ W) (h : ¬ Low (Icc 1 n) T W) :
    mn W < mx T := by
  rw [low_iff hT, not_lt] at h
  refine lt_of_le_of_ne h fun he => (mn_spec W).2 (hTW (he ▸ mx_mem ?_))
  have := mn_spec W
  omega

theorem IsSystem.up_lt (h : IsSystem (Icc 1 n) U D) (hW : W ∈ U) : mn W < mx W :=
  lt_of_not_low (h.up_sub W hW) subset_rfl (h.up_gap W hW)

theorem IsSystem.dn_lt (h : IsSystem (Icc 1 n) U D) (hT : T ∈ D) : mn T < mx T :=
  lt_of_not_low (h.dn_sub T hT) subset_rfl (h.dn_gap T hT)

/-- The second condition of a system in terms of the ends. -/
theorem IsSystem.cover_ends (h : IsSystem (Icc 1 n) U D) (hX : X ⊆ Icc 1 n) (hl : mn X < mx X) :
    (∃ W ∈ U, X ⊆ W ∧ mn W < mx X) ∨ ∃ T ∈ D, T ⊆ X ∧ mn X < mx T := by
  have hl' : ¬ Low (Icc 1 n) X X := by
    rw [low_iff hX]
    omega
  obtain ⟨W, hW, hXW, hn⟩ | ⟨T, hT, hTX, hn⟩ := h.cover X hX hl'
  · exact .inl ⟨W, hW, hXW, lt_of_not_low hX hXW hn⟩
  · exact .inr ⟨T, hT, hTX, lt_of_not_low (h.dn_sub T hT) hTX hn⟩

/-- A set of points with `n` and without `1` contains exactly one end of some member. -/
theorem IsSystem.exists_crossing (h : IsSystem (Icc 1 n) U D) (hR : R ⊆ Icc 1 n) (h1 : 1 ∉ R)
    (hn : n ∈ R) : ∃ G ∈ U ∪ D, ¬ (mn G ∈ R ↔ mx G ∈ R) := by
  have hn1 := (mem_Icc.1 (hR hn)).1
  have hne : n ≠ 1 := fun he => h1 (he ▸ hn)
  have hmn : mn R ≤ 1 := mn_le le_rfl h1
  have hmx : n ≤ mx R := le_mx hn
  obtain ⟨W, hW, hRW, -⟩ | ⟨T, hT, hTR, -⟩ := h.cover_ends hR (by omega)
  · refine ⟨W, mem_union_left _ hW, fun hi => (mn_spec W).2 (hRW (hi.2 ?_))⟩
    have h2 : mx W ≤ n := mx_le fun x hx => (mem_Icc.1 (h.up_sub W hW hx)).2
    have h3 : n ≤ mx W := le_mx (hRW hn)
    exact (le_antisymm h2 h3) ▸ hn
  · refine ⟨T, mem_union_right _ hT, fun hi => ?_⟩
    have h2 : mn T = 1 := le_antisymm (mn_le le_rfl fun h' => h1 (hTR h')) (mn_spec T).1
    refine h1 (h2 ▸ hi.2 (hTR (mx_mem ?_)))
    have := h.dn_lt hT
    omega

/-- The points `1` and `n` are connected by edges `{mn G, mx G}`. -/
theorem IsSystem.eqvGen_one (h : IsSystem (Icc 1 n) U D) (hn : 1 ≤ n) :
    Relation.EqvGen (fun x y => ∃ G ∈ U ∪ D, mn G = x ∧ mx G = y) 1 n := by
  classical
  by_contra hc
  set r : ℕ → ℕ → Prop := fun x y => ∃ G ∈ U ∪ D, mn G = x ∧ mx G = y with hr
  have hm : ∀ G ∈ U ∪ D, mn G ∈ Icc 1 n ∧ mx G ∈ Icc 1 n := by
    intro G hG
    have hs : G ⊆ Icc 1 n := (mem_union.1 hG).elim (h.up_sub G) (h.dn_sub G)
    have hl : mn G < mx G := (mem_union.1 hG).elim h.up_lt h.dn_lt
    have h1 := (mn_spec G).1
    have h2 := (mem_Icc.1 (hs (mx_mem (by omega)))).2
    exact ⟨mem_Icc.2 (by omega), mem_Icc.2 (by omega)⟩
  obtain ⟨G, hG, hG'⟩ := h.exists_crossing (R := (Icc 1 n).filter fun x => Relation.EqvGen r x n)
    (filter_subset _ _) (fun h' => hc (mem_filter.1 h').2)
    (mem_filter.2 ⟨mem_Icc.2 ⟨hn, le_rfl⟩, .refl _⟩)
  have he : Relation.EqvGen r (mn G) (mx G) := .rel _ _ ⟨G, hG, rfl, rfl⟩
  refine hG' ⟨fun h' => ?_, fun h' => ?_⟩
  · exact mem_filter.2 ⟨(hm G hG).2, .trans _ _ _ (.symm _ _ he) (mem_filter.1 h').2⟩
  · exact mem_filter.2 ⟨(hm G hG).1, .trans _ _ _ he (mem_filter.1 h').2⟩

/-- No `G` blocks both a set `X` with greatest point `z` and a set `Y` with least missing point `z`. -/
theorem not_blocks_both {Y : Finset ℕ} (hz : 1 ≤ z) (hG : mn G < mx G) (hX : mx X = z)
    (hY : mn Y = z) (h1 : (X ⊆ G ∧ mn G < mx X) ∨ (G ⊆ X ∧ mn X < mx G)) :
    ¬ ((Y ⊆ G ∧ mn G < mx Y) ∨ (G ⊆ Y ∧ mn Y < mx G)) := by
  have hzX : z ∈ X := hX ▸ mx_mem (by omega)
  have hsub : G ⊆ X → mx G ≤ z := fun h => hX ▸ mx_le fun x hx => le_mx (h hx)
  have hlow : Y ⊆ G → z ≤ mn G := fun h => by
    by_contra hlt
    exact (mn_spec G).2 (h (mem_of_lt_mn (mn_spec G).1 (by omega)))
  rintro (⟨h2, -⟩ | ⟨h2, h3⟩)
  · have := hlow h2
    rcases h1 with ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · have := hsub h
      omega
  · rcases h1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact (mn_spec Y).2 (hY ▸ h2 (h hzX))
    · have := hsub h
      omega

/-- If a point `z` gives each of `1, …, n - 1` to some member, there are at least `n - 1` members,
because `z` gives at most one number to each member. -/
theorem le_card_of_split (hU : ∀ W ∈ U, mn W < mx W) (hD : ∀ T ∈ D, mn T < mx T)
    (hz : 1 ≤ z)
    (h1 : ∀ v, 1 ≤ v → v < z → v < n →
      (∃ W ∈ U, mn W = v ∧ z ∈ W) ∨ (v + 1 < z ∧ ∃ T ∈ D, mx T = v + 1))
    (h2 : ∀ v, z ≤ v → v < n →
      (∃ T ∈ D, mx T = v + 1 ∧ z ∉ T) ∨ (z < v ∧ ∃ W ∈ U, mn W = v)) :
    n ≤ (U ∪ D).card + 1 := by
  classical
  have key : ∀ v, ∃ G, v ∈ Icc 1 (n - 1) → G ∈ U ∪ D ∧ mn G < mx G ∧
      ((v < z ∧ ((mn G = v ∧ z ∈ G) ∨ (v + 1 < z ∧ mx G = v + 1))) ∨
        (z ≤ v ∧ ((mx G = v + 1 ∧ z ∉ G) ∨ (z < v ∧ mn G = v)))) := by
    intro v
    by_cases hv : v ∈ Icc 1 (n - 1)
    · obtain ⟨hv1, hv2⟩ := mem_Icc.1 hv
      by_cases hvz : v < z
      · obtain ⟨W, hW, h3, h4⟩ | ⟨h3, T, hT, h4⟩ := h1 v hv1 hvz (by omega)
        · exact ⟨W, fun _ => ⟨mem_union_left _ hW, hU W hW, .inl ⟨hvz, .inl ⟨h3, h4⟩⟩⟩⟩
        · exact ⟨T, fun _ => ⟨mem_union_right _ hT, hD T hT, .inl ⟨hvz, .inr ⟨h3, h4⟩⟩⟩⟩
      · obtain ⟨T, hT, h3, h4⟩ | ⟨h3, W, hW, h4⟩ := h2 v (by omega) (by omega)
        · exact ⟨T, fun _ => ⟨mem_union_right _ hT, hD T hT, .inr ⟨by omega, .inl ⟨h3, h4⟩⟩⟩⟩
        · exact ⟨W, fun _ => ⟨mem_union_left _ hW, hU W hW, .inr ⟨by omega, .inr ⟨h3, h4⟩⟩⟩⟩
    · exact ⟨∅, fun h => absurd h hv⟩
  choose E hE using key
  have hcard : (Icc 1 (n - 1)).card ≤ (U ∪ D).card := by
    refine card_le_card_of_injOn E (fun v hv => (hE v hv).1) ?_
    intro v hv w hw hvw
    obtain ⟨-, hl, hv'⟩ := hE v hv
    obtain ⟨-, -, hw'⟩ := hE w hw
    rw [← hvw] at hw'
    have hin : z ∈ E v → z ≤ mx (E v) := le_mx
    have hout : z ∉ E v → mn (E v) ≤ z := mn_le hz
    by_cases hzE : z ∈ E v
    · have := hin hzE
      simp only [hzE, and_true, not_true, and_false, false_or] at hv' hw'
      omega
    · have := hout hzE
      simp only [hzE, and_false, not_false_eq_true, and_true, false_or] at hv' hw'
      omega
  rw [Nat.card_Icc] at hcard
  omega

/-- For `p < q`: either the members strictly between `p` and `q` block every choice of points there,
or one member with the end `p` or `q` is there for the reason stated. -/
theorem IsSystem.gapUnsat_or {p q : ℕ} (h : IsSystem (Icc 1 n) U D) (hp : 1 ≤ p) (hpq : p < q)
    (hq : q ≤ n) : GapUnsat U D p q ∨ (∃ W ∈ U, mn W = p ∧ q ∈ W) ∨ ∃ T ∈ D, mx T = q ∧ p ∉ T := by
  classical
  by_contra hno
  rw [not_or, not_or] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  refine h1 fun Y => ?_
  set X := (Icc 1 q).filter fun x => x < p ∨ x = q ∨ (p < x ∧ x ∈ Y) with hX
  have memX : ∀ {u}, u ∈ X ↔ (1 ≤ u ∧ u ≤ q) ∧ (u < p ∨ u = q ∨ (p < u ∧ u ∈ Y)) := by simp [hX]
  have hqX : q ∈ X := memX.2 ⟨by omega, .inr (.inl rfl)⟩
  have hpX : p ∉ X := fun h' => by
    rcases (memX.1 h').2 with h' | h' | h' <;> omega
  have hmx : mx X = q := le_antisymm (mx_le fun u hu => (memX.1 hu).1.2) (le_mx hqX)
  have hmn : mn X = p := by
    refine le_antisymm (mn_le hp hpX) (not_lt.1 fun hlt => ?_)
    have hs := mn_spec X
    exact hs.2 (memX.2 ⟨by omega, .inl hlt⟩)
  obtain ⟨W, hW, hXW, hlt⟩ | ⟨T, hT, hTX, hlt⟩ := h.cover_ends (X := X)
    (fun u hu => by have := (memX.1 hu).1; exact mem_Icc.2 (by omega)) (by omega)
  · have hs := mn_spec W
    have hle : p ≤ mn W := not_lt.1 fun hlt' => hs.2 (hXW (memX.2 ⟨by omega, .inl hlt'⟩))
    have hne : mn W ≠ p := fun he => h2 ⟨W, hW, he, hXW hqX⟩
    exact .inl ⟨W, hW, mem_of_lt_mn hp (by omega), hXW hqX, by omega, by omega,
      fun y hy h4 h5 => hXW (memX.2 ⟨by omega, .inr (.inr ⟨h4, hy⟩)⟩)⟩
  · have hpT : p ∉ T := fun h' => hpX (hTX h')
    have hle : mx T ≤ q := mx_le fun u hu => (memX.1 (hTX hu)).1.2
    have hne : mx T ≠ q := fun he => h3 ⟨T, hT, he, hpT⟩
    refine .inr ⟨T, hT, hpT, fun h' => ?_, by omega, by omega, fun y hy h4 h5 => ?_⟩
    · have := le_mx h'
      omega
    · rcases (memX.1 (hTX hy)).2 with h' | h' | h'
      · omega
      · omega
      · exact h'.2

/-- In a system with at most `n - 2` members, every point `z` that is not the least missing point of
a member of `U` and not the greatest point of a member of `D` is an end of an interval whose inner
members block every choice inside it. -/
theorem IsSystem.exists_gapUnsat_of_card (h : IsSystem (Icc 1 n) U D) (hc : (U ∪ D).card + 2 ≤ n)
    (hz : 1 ≤ z) (hzn : z ≤ n) (hU : ∀ W ∈ U, mn W ≠ z) (hD : ∀ T ∈ D, mx T ≠ z) :
    (∃ p, 1 ≤ p ∧ p < z ∧ GapUnsat U D p z) ∨ ∃ q, z < q ∧ q ≤ n ∧ GapUnsat U D z q := by
  classical
  by_contra hno
  rw [not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have := le_card_of_split (n := n) (z := z) (fun W hW => h.up_lt hW) (fun T hT => h.dn_lt hT) hz
    (fun v hv hvz _ => ?_) fun v hzv hvn => ?_
  · omega
  · obtain h3 | ⟨W, hW, h3, h4⟩ | ⟨T, hT, h3, -⟩ := h.gapUnsat_or hv hvz hzn
    · exact absurd ⟨v, hv, hvz, h3⟩ h1
    · exact .inl ⟨W, hW, h3, h4⟩
    · exact absurd h3 (hD T hT)
  · obtain h3 | ⟨W, hW, h3, -⟩ | ⟨T, hT, h3, h4⟩ :=
      h.gapUnsat_or hz (Nat.lt_succ_of_le hzv) (Nat.succ_le_of_lt hvn)
    · exact absurd ⟨v + 1, by omega, by omega, h3⟩ h2
    · exact absurd h3 (hU W hW)
    · exact .inl ⟨T, hT, h3, h4⟩

/-- The conjecture for systems in which some `z` lies after all `mn W` and before all `mx T`. -/
theorem IsSystem.le_card_of_separated (h : IsSystem (Icc 1 n) U D) (hz : 1 ≤ z) (hzn : z ≤ n)
    (hU : ∀ W ∈ U, mn W < z) (hD : ∀ T ∈ D, z < mx T) : n ≤ (U ∪ D).card + 1 := by
  classical
  refine le_card_of_split (z := z) (fun W hW => h.up_lt hW) (fun T hT => h.dn_lt hT) hz ?_ ?_
  · intro v hv1 hvz _
    set X := (Icc 1 z).erase v with hX
    have memX : ∀ {u}, u ∈ X ↔ u ≠ v ∧ 1 ≤ u ∧ u ≤ z := by simp [hX]
    have hzX : z ∈ X := memX.2 (by omega)
    have hmx : mx X = z := le_antisymm (mx_le fun u hu => (memX.1 hu).2.2) (le_mx hzX)
    have hmn : mn X ≤ v := mn_le hv1 fun h' => (memX.1 h').1 rfl
    obtain ⟨W, hW, hXW, hlt⟩ | ⟨T, hT, hTX, -⟩ := h.cover_ends (X := X)
      (fun u hu => by have := memX.1 hu; exact mem_Icc.2 (by omega)) (by omega)
    · refine .inl ⟨W, hW, ?_, hXW hzX⟩
      by_contra hne
      have hs := mn_spec W
      exact hs.2 (hXW (memX.2 ⟨hne, hs.1, by omega⟩))
    · have h3 := hD T hT
      have h4 := memX.1 (hTX (mx_mem (by omega)))
      omega
  · intro v hzv hvn
    set X := insert (v + 1) (Icc 1 (z - 1)) with hX
    have memX : ∀ {u}, u ∈ X ↔ u = v + 1 ∨ 1 ≤ u ∧ u ≤ z - 1 := by simp [hX]
    have hzX : z ∉ X := fun h' => by have := memX.1 h'; omega
    have hmx : v + 1 ≤ mx X := le_mx (memX.2 (.inl rfl))
    have hmn : mn X ≤ z := mn_le hz hzX
    have hmn' : z ≤ mn X := by
      by_contra hlt
      have hs := mn_spec X
      exact hs.2 (memX.2 (by omega))
    obtain ⟨W, hW, hXW, -⟩ | ⟨T, hT, hTX, hlt⟩ := h.cover_ends (X := X)
      (fun u hu => by have := memX.1 hu; exact mem_Icc.2 (by omega)) (by omega)
    · have hs := mn_spec W
      have := hU W hW
      exact absurd (hXW (memX.2 (by omega))) hs.2
    · refine .inl ⟨T, hT, ?_, fun h' => hzX (hTX h')⟩
      have := memX.1 (hTX (mx_mem (by omega)))
      omega

/-- If some `z` lies strictly between the two ends of every member that is not an initial segment, a
maximal family has at least `2 n` members. -/
theorem IsMaximal.two_mul_le_of_separated (hF : IsMaximal (Icc 1 n) F) (hz : 1 ≤ z) (hzn : z ≤ n)
    (h : ∀ G ∈ core (Icc 1 n) F, mn G < z ∧ z < mx G) : 2 * n ≤ F.card := by
  classical
  have h1 := hF.card_add_le
  have h2 := hF.isSystem.le_card_of_separated hz hzn (fun W hW => (h W hW).1) fun T hT => (h T hT).2
  rw [union_self] at h2
  omega

/-- In a system where every member has both roles, let `y + 1` be neither the least missing point nor
the greatest point of a member. Then some member `W` with `mn W = y` contains `y + 1`, and some
member `T ⊆ W ∪ {y}` with `mn T < y`, `y + 1 < mx T` contains `y` and misses `y + 1`. -/
theorem IsSystem.exists_of_not_end (h : IsSystem (Icc 1 n) F F) {y : ℕ} (hy : 1 ≤ y)
    (hyn : y + 1 ≤ n) (h1 : ∀ G ∈ F, mn G ≠ y + 1) (h2 : ∀ G ∈ F, mx G ≠ y + 1) :
    ∃ W ∈ F, ∃ T ∈ F, mn W = y ∧ y + 1 ∈ W ∧ T ⊆ insert y W ∧ y ∈ T ∧ y + 1 ∉ T ∧ mn T < y ∧
      y + 1 < mx T := by
  classical
  obtain ⟨W, hW, hWy, hyW⟩ : ∃ W ∈ F, mn W = y ∧ y + 1 ∈ W := by
    set X : Finset ℕ := insert (y + 1) (Icc 1 (y - 1)) with hXdef
    have hX : X ⊆ Icc 1 n := by
      intro a ha
      simp only [hXdef, mem_insert, mem_Icc] at ha ⊢
      omega
    have hyX : y ∉ X := by
      simp only [hXdef, mem_insert, mem_Icc]
      omega
    have hmn : mn X ≤ y := mn_le hy hyX
    have hmx : y + 1 ≤ mx X := le_mx (mem_insert_self _ _)
    have hmx' : mx X ≤ y + 1 := mx_le fun a ha => by
      simp only [hXdef, mem_insert, mem_Icc] at ha
      omega
    have low_mem : ∀ {G : Finset ℕ}, X ⊆ G → y ≤ mn G := fun {G} hG => by
      by_contra hlt
      have := (mn_spec G).1
      exact (mn_spec G).2 (hG (mem_insert_of_mem (mem_Icc.2 (by omega))))
    have hmn' := low_mem (subset_rfl : X ⊆ X)
    obtain ⟨W, hW, hXW, hl⟩ | ⟨T, hT, hTX, hl⟩ := h.cover_ends hX (by omega)
    · have := low_mem hXW
      exact ⟨W, hW, by omega, hXW (mem_insert_self _ _)⟩
    · have h3 : mx T ≤ y + 1 := hmx' |> (le_trans (mx_le fun a ha => le_mx (hTX ha)))
      exact absurd (by omega) (h2 T hT)
  have hyW' : y ∉ W := hWy ▸ (mn_spec W).2
  have hWs := h.up_sub W hW
  have hw : y + 1 < mx W := lt_of_le_of_ne (le_mx hyW) (Ne.symm (h2 W hW))
  have hwW : mx W ∈ W := mx_mem (by omega)
  set X : Finset ℕ := (insert y W).erase (y + 1) with hXdef
  have hX : X ⊆ Icc 1 n := fun a ha => by
    obtain rfl | ha := mem_insert.1 (mem_of_mem_erase ha)
    · exact mem_Icc.2 ⟨hy, by omega⟩
    · exact hWs ha
  have hyX : y ∈ X := mem_erase.2 ⟨by omega, mem_insert_self _ _⟩
  have hmn : mn X ≤ y + 1 := mn_le (by omega) (notMem_erase _ _)
  have hmx : mx W ≤ mx X := le_mx (mem_erase.2 ⟨by omega, mem_insert_of_mem hwW⟩)
  have hmx' : mx X ≤ mx W := mx_le fun a ha => by
    obtain rfl | ha := mem_insert.1 (mem_of_mem_erase ha)
    · omega
    · exact le_mx ha
  have low_mem : ∀ {G : Finset ℕ}, X ⊆ G → y + 1 ≤ mn G := fun {G} hG => by
    by_contra hlt
    have h3 := mn_spec G
    refine h3.2 (hG ?_)
    obtain he | hlt' : mn G = y ∨ mn G < y := by omega
    · exact he ▸ hyX
    · exact mem_erase.2 ⟨by omega, mem_insert_of_mem (mem_of_lt_mn h3.1 (by omega))⟩
  have hmn' := low_mem (subset_rfl : X ⊆ X)
  obtain ⟨V, hV, hXV, hl⟩ | ⟨T, hT, hTX, hl⟩ := h.cover_ends hX (by omega)
  · have h3 := low_mem hXV
    have h4 : y + 1 ∈ V := mem_of_lt_mn (by omega) (lt_of_le_of_ne h3 (Ne.symm (h1 V hV)))
    have h5 : W ⊂ V := by
      refine (ssubset_iff_of_subset fun a ha => ?_).2 ⟨y, hXV hyX, hyW'⟩
      by_cases he : a = y + 1
      · exact he ▸ h4
      · exact hXV (mem_erase.2 ⟨he, mem_insert_of_mem ha⟩)
    have h6 := (low_iff hWs).1 (h.low W hW V hV h5)
    omega
  · have hT1 : y + 1 ∉ T := fun h' => notMem_erase _ _ (hTX h')
    have hTy : y ∈ T := by
      by_contra hc
      have h5 : T ⊂ W := by
        refine (ssubset_iff_of_subset fun a ha => ?_).2 ⟨y + 1, hyW, hT1⟩
        obtain rfl | ha' := mem_insert.1 (mem_of_mem_erase (hTX ha))
        · exact absurd ha hc
        · exact ha'
      have h6 := (low_iff (h.dn_sub T hT)).1 (h.low T hT W hW h5)
      omega
    have h7 : mn T ≤ y + 1 := mn_le (by omega) hT1
    have h8 : mn T ≠ y := fun he => (mn_spec T).2 (he ▸ hTy)
    have h9 := h1 T hT
    exact ⟨W, hW, T, hT, hWy, hyW, fun a ha => mem_of_mem_erase (hTX ha), hTy, hT1, by omega,
      by omega⟩

/-- So the point `2` is an end of some member, and `{y}` is not a member. -/
theorem IsSystem.singleton_notMem_of_not_end (h : IsSystem (Icc 1 n) F F) {y : ℕ} (hy : 1 ≤ y)
    (hyn : y + 1 ≤ n) (h1 : ∀ G ∈ F, mn G ≠ y + 1) (h2 : ∀ G ∈ F, mx G ≠ y + 1) :
    2 ≤ y ∧ {y} ∉ F := by
  obtain ⟨W, -, T, hT, -, -, -, hyT, -, hl, hl'⟩ := h.exists_of_not_end hy hyn h1 h2
  have h3 := (mn_spec T).1
  refine ⟨by omega, fun hs => ?_⟩
  have h4 : ({y} : Finset ℕ) ⊂ T := by
    refine (ssubset_iff_of_subset (singleton_subset_iff.2 hyT)).2 ⟨mx T, mx_mem (by omega), ?_⟩
    rw [mem_singleton]
    omega
  have h5 := (low_iff (h.dn_sub _ hs)).1 (h.low _ hs T hT h4)
  have h6 : y ≤ mx {y} := le_mx (mem_singleton_self y)
  omega

end TwoChains
