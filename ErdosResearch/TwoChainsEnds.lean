module
public import ErdosResearch.TwoChainsRemovable
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# A better lower bound for `sat*(n, 2C₂)`: the graph of the ends

Notation as in `ErdosResearch.TwoChainsRemovable`, for the ground set `{1, …, n}`. A member `G` of
the core has a least missing point `mn G` and a greatest point `mx G`, and `mn G < mx G`. View `G`
as the edge `{mn G, mx G - 1}` of a graph on the vertices `1, …, n - 1`.

* `Fam.exists_touch`: no vertex is isolated. This alone gives `2 |C| ≥ n - 1`, the known bound
  `sat*(n, 2C₂) ≥ 3n/2 + 1/2` of Martin and Veldt.
* `Single C G`: `G` is a component with two vertices and one edge. If there are `K` of these, then
  `3 |C| ≥ 2 (n - 1) - K`.
* `Fam.near_or`: for a single `G`, both neighbours of `mx G - 1` are ends of members with a smaller
  `mn` (`Near`), or both neighbours of `mn G` are ends of members with a greater `mx` (`Far`).
* `Fam.dual`: complements in reversed order form a family of the same kind; `Near` and `Far` change
  places.
* `Fam.card_single_le`: hence `K ≤ 5 g + 2`, where `g` is the number of the other vertices.
* `IsMaximal.card_core_ge`: `33 |core| ≥ 17 n - 19`, so `sat*(n, 2C₂) ≥ (50 n + 14) / 33`.

See `notes/two-chains-bound.md`.
-/

@[expose] public section

namespace TwoChains

/-- The least positive number missing from `G`. -/
noncomputable def mn (G : Finset ℕ) : ℕ := sInf {x | 1 ≤ x ∧ x ∉ G}

/-- The greatest point of `G`, or 0. -/
def mx (G : Finset ℕ) : ℕ := G.sup id

section Ends

variable {G H T W X : Finset ℕ} {x y : ℕ}

theorem mn_spec (G : Finset ℕ) : 1 ≤ mn G ∧ mn G ∉ G := by
  have : {x | 1 ≤ x ∧ x ∉ G}.Nonempty :=
    ⟨G.sup id + 1, by omega, fun h => by
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega⟩
  exact Nat.sInf_mem this

theorem mn_le (h1 : 1 ≤ x) (h : x ∉ G) : mn G ≤ x := Nat.sInf_le ⟨h1, h⟩

theorem mem_of_lt_mn (h1 : 1 ≤ x) (h : x < mn G) : x ∈ G := by
  by_contra h'
  exact (mn_le h1 h').not_gt h

theorem le_mx (h : x ∈ G) : x ≤ mx G := Finset.le_sup (f := id) h

theorem mx_mem (h : 0 < mx G) : mx G ∈ G := by
  have hne : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [mx] at h
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup G hne id
  have : mx G = x := he
  exact this ▸ hx

theorem mx_le (h : ∀ x ∈ G, x ≤ y) : mx G ≤ y := Finset.sup_le h

/-- (P) in terms of the ends. -/
theorem low_iff {n : ℕ} (hT : T ⊆ Finset.Icc 1 n) :
    Low (Finset.Icc 1 n) T W ↔ mx T < mn W := by
  have hs := mn_spec W
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (mx T) with h0 | h0
    · omega
    have hm := mx_mem h0
    by_cases hn : mn W ≤ n
    · exact h _ hm _ (Finset.mem_Icc.2 ⟨hs.1, hn⟩) hs.2
    · have := (Finset.mem_Icc.1 (hT hm)).2
      omega
  · intro h t ht m hm hmW
    exact ((le_mx ht).trans_lt h).trans_le (mn_le (Finset.mem_Icc.1 hm).1 hmW)

end Ends

/-- The core of a maximal family on `{1, …, n}`, in terms of the ends. -/
structure Fam (n : ℕ) (C : Finset (Finset ℕ)) : Prop where
  sub : ∀ G ∈ C, G ⊆ Finset.Icc 1 n
  lt : ∀ G ∈ C, mn G < mx G
  low : ∀ T ∈ C, ∀ W ∈ C, T ⊂ W → mx T < mn W
  cover : ∀ X ⊆ Finset.Icc 1 n, mn X < mx X → X ∉ C →
    ∃ G ∈ C, (X ⊂ G ∧ mn G < mx X) ∨ (G ⊂ X ∧ mn X < mx G)

theorem IsMaximal.fam {n : ℕ} {F : Finset (Finset ℕ)} (hF : IsMaximal (Finset.Icc 1 n) F) :
    Fam n (core (Finset.Icc 1 n) F) := by
  have key : ∀ G ∈ F, G ∈ core (Finset.Icc 1 n) F ↔ mn G < mx G := fun G hG => by
    rw [mem_core, low_iff (hF.sub G hG), not_lt]
    refine ⟨fun h => lt_of_le_of_ne h.2 fun he => ?_, fun h => ⟨hG, h.le⟩⟩
    have := mn_spec G
    exact this.2 (he ▸ mx_mem (by omega))
  refine ⟨fun G hG => hF.sub G (mem_core.1 hG).1, fun G hG => (key G (mem_core.1 hG).1).1 hG,
    fun T hT W hW h => ?_, fun X hX hlt hXC => ?_⟩
  · have hT := (mem_core.1 hT).1
    exact (low_iff (hF.sub T hT)).1 (hF.low T hT W (mem_core.1 hW).1 h)
  · have hXF : X ∉ F := fun h => hXC ((key X h).2 hlt)
    obtain ⟨G, hG, h⟩ := hF.cover X hX hXF
    have ne : ∀ Y Z : Finset ℕ, Y ⊂ Z → mn Z ≤ mx Y → mn Z < mx Y := fun Y Z hYZ hle =>
      lt_of_le_of_ne hle fun he => (mn_spec Z).2 (hYZ.subset (he ▸ mx_mem (by
        have := mn_spec Z
        omega)))
    rcases h with h | h
    · have h2 := h.2
      rw [low_iff hX, not_lt] at h2
      have h2 := ne _ _ h.1 h2
      refine ⟨G, (key G hG).2 (h2.trans_le ?_), .inl ⟨h.1, h2⟩⟩
      exact le_mx (h.1.subset (mx_mem (by omega)))
    · have h2 := h.2
      rw [low_iff (hF.sub G hG), not_lt] at h2
      have h2 := ne _ _ h.1 h2
      refine ⟨G, (key G hG).2 (lt_of_le_of_lt ?_ h2), .inr ⟨h.1, h2⟩⟩
      exact mn_le (mn_spec X).1 fun h' => (mn_spec X).2 (h.1.subset h')

/-- `G` is an edge `{mn G, mx G - 1}` with two different ends that meets no other edge. -/
def Single (C : Finset (Finset ℕ)) (G : Finset ℕ) : Prop :=
  mn G + 1 < mx G ∧ ∀ H ∈ C,
    mn H = mn G ∨ mx H = mn G + 1 ∨ mn H + 1 = mx G ∨ mx H = mx G → H = G

/-- Both neighbours of the vertex `mx G - 1` are ends of members with a smaller `mn`. -/
def Near (n : ℕ) (C : Finset (Finset ℕ)) (G : Finset ℕ) : Prop :=
  (∃ J ∈ C, mx J + 1 = mx G ∧ mn J < mn G) ∧
    (mx G < n → ∃ J ∈ C, mx J = mx G + 1 ∧ mn J < mn G)

/-- Both neighbours of the vertex `mn G` are ends of members with a greater `mx`. -/
def Far (C : Finset (Finset ℕ)) (G : Finset ℕ) : Prop :=
  (∃ H ∈ C, mn H = mn G + 1 ∧ mx G < mx H) ∧
    (2 ≤ mn G → ∃ H ∈ C, mn H + 1 = mn G ∧ mx G < mx H)

section Main

variable {n : ℕ} {C : Finset (Finset ℕ)} {G H J M : Finset ℕ} {v y t : ℕ}

/-- **No vertex is isolated.** -/
theorem Fam.exists_touch (hC : Fam n C) (h1 : 1 ≤ v) (hv : v < n) :
    ∃ G ∈ C, (mx G = v + 1 ∧ v ∉ G) ∨ (mn G = v ∧ v + 1 ∈ G) := by
  set X := insert (v + 1) (Finset.Icc 1 (v - 1)) with hX
  have memX : ∀ {u}, u ∈ X ↔ u = v + 1 ∨ 1 ≤ u ∧ u ≤ v - 1 := by simp [hX]
  have hvX : v ∉ X := fun h => by have := memX.1 h; omega
  have hmn : mn X = v := by
    refine le_antisymm (mn_le h1 hvX) (not_lt.1 fun h => ?_)
    have := mn_spec X
    exact this.2 (memX.2 (.inr (by omega)))
  have hmx : mx X = v + 1 := le_antisymm (mx_le fun u hu => by have := memX.1 hu; omega)
    (le_mx (memX.2 (.inl rfl)))
  by_cases hXC : X ∈ C
  · exact ⟨X, hXC, .inl ⟨hmx, hvX⟩⟩
  obtain ⟨G, hG, ⟨hs, hlt⟩ | ⟨hs, hlt⟩⟩ := hC.cover X
    (fun u hu => by have := memX.1 hu; exact Finset.mem_Icc.2 (by omega)) (by omega) hXC
  · refine ⟨G, hG, .inr ⟨?_, hs.subset (memX.2 (.inl rfl))⟩⟩
    have := mn_spec G
    by_contra hne
    exact this.2 (hs.subset (memX.2 (.inr (by omega))))
  · refine ⟨G, hG, .inl ⟨?_, fun h => hvX (hs.subset h)⟩⟩
    have := memX.1 (hs.subset (mx_mem (by omega)))
    omega

theorem Single.succ_mem (h : Single C G) (hC : Fam n C) (hG : G ∈ C) : mn G + 1 ∈ G := by
  have hn := (Finset.mem_Icc.1 (hC.sub G hG (mx_mem (by have := h.1; omega)))).2
  obtain ⟨H, hH, h' | h'⟩ := hC.exists_touch (mn_spec G).1 (show mn G < n by have := h.1; omega)
  · obtain rfl := h.2 H hH (by omega)
    have := h.1
    omega
  · obtain rfl := h.2 H hH (by omega)
    exact h'.2

theorem Single.pred_notMem (h : Single C G) (hC : Fam n C) (hG : G ∈ C) : mx G - 1 ∉ G := by
  have hn := (Finset.mem_Icc.1 (hC.sub G hG (mx_mem (by have := h.1; omega)))).2
  have h1 := h.1
  obtain ⟨H, hH, h' | h'⟩ := hC.exists_touch (v := mx G - 1) (by omega) (by omega)
  · obtain rfl := h.2 H hH (by omega)
    exact h'.2
  · obtain rfl := h.2 H hH (by omega)
    omega

/-- **The exchange lemma.** Take a point `y` out of a single `G` and put a neighbour `t` of `mx G`
in. The new set can only be linked to a member with greatest point `t`, unless `y` is the `mn` of a
member that reaches further than `G`. -/
theorem Fam.exchange (hC : Fam n C) (hG : G ∈ C) (hs : Single C G) (hy1 : 1 ≤ y) (hyG : y ∈ G)
    (hyu : y < mx G)
    (hgap : (mn G < y ∧ ∀ z, mn G < z → z < y → z ∈ G) ∨
      (y < mn G ∧ ∀ J ∈ C, ¬ (y < mx J ∧ mx J < mn G)))
    (hno : ∀ H ∈ C, mn H = y → mx H ≤ mx G)
    (ht : t + 1 = mx G ∨ t = mx G + 1) (htn : t ≤ n) :
    ∃ J ∈ C, mx J = t ∧ mn J < mn G := by
  have h1 := hs.1
  have hs2 := hs.2
  have ha := mn_spec G
  have huG : mx G ∈ G := mx_mem (by omega)
  have hun := (Finset.mem_Icc.1 (hC.sub G hG huG)).2
  have htG : t ∉ G := by
    rcases ht with ht | ht
    · have := hs.pred_notMem hC hG
      rwa [show mx G - 1 = t by omega] at this
    · intro h
      have := le_mx h
      omega
  have hty : t ≠ y := fun h => htG (h ▸ hyG)
  set X := insert t (G.erase y) with hX
  have memX : ∀ {z}, z ∈ X ↔ z = t ∨ z ≠ y ∧ z ∈ G := by simp [hX]
  have haX : mn G ∉ X := fun h => (memX.1 h).elim (by omega) fun h => ha.2 h.2
  have hyX : y ∉ X := fun h => (memX.1 h).elim (fun h => hty h.symm) fun h => h.1 rfl
  have huX : mx G ∈ X := memX.2 (.inr ⟨by omega, huG⟩)
  have hmX1 : mn X ≤ mn G := mn_le ha.1 haX
  have hmX2 : mn X ≤ y := mn_le hy1 hyX
  have hmX3 : mn X = mn G ∨ mn X = y := by
    by_contra hne
    push Not at hne
    exact (mn_spec X).2 (memX.2 (.inr ⟨hne.2, mem_of_lt_mn (mn_spec X).1 (by omega)⟩))
  have hxX : mx X ≤ mx G ∨ mx X ≤ t := by
    rcases memX.1 (mx_mem (lt_of_lt_of_le (by omega : 0 < mx G) (le_mx huX))) with h | h
    · exact .inr h.le
    · exact .inl (le_mx h.2)
  have hxX' := le_mx huX
  have htX : t ≤ mx X := le_mx (memX.2 (.inl rfl))
  have hXC : X ∉ C := fun hXC => by
    rcases hgap with ⟨hg, -⟩ | ⟨hg, -⟩
    · have : X = G := hs2 X hXC (by omega)
      exact hyX (this ▸ hyG)
    · rcases eq_or_ne (mx X) (mx G) with he | he
      · have : X = G := hs2 X hXC (by omega)
        exact hyX (this ▸ hyG)
      · have := hno X hXC (by omega)
        omega
  obtain ⟨H, hH, ⟨hss, hlt⟩ | ⟨hss, hlt⟩⟩ := hC.cover X (fun z hz => by
    rcases memX.1 hz with rfl | hz
    · exact Finset.mem_Icc.2 (by omega)
    · exact hC.sub G hG hz.2) (by omega) hXC
  · -- a member above
    exfalso
    have htH : t ∈ H := hss.subset (memX.2 (.inl rfl))
    have hHG : H ≠ G := fun h => htG (h ▸ htH)
    have huH : mx G ≤ mx H := le_mx (hss.subset huX)
    have huH' : mx H ≠ mx G := fun h => hHG (hs2 H hH (by omega))
    have hmH := mn_spec H
    by_cases hyH : y ∈ H
    · have hGH : G ⊆ H := fun z hz => by
        rcases eq_or_ne z y with rfl | hzy
        · exact hyH
        · exact hss.subset (memX.2 (.inr ⟨hzy, hz⟩))
      have := hC.low G hG H hH (Finset.ssubset_iff_subset_ne.2 ⟨hGH, hHG.symm⟩)
      omega
    · have h2 : mn H ≤ y := mn_le hy1 hyH
      have h3 : mn H ∉ X := fun h => hmH.2 (hss.subset h)
      have h4 : mn H = mn G ∨ mn H = y := by
        by_contra hne
        push Not at hne
        refine h3 (memX.2 (.inr ⟨hne.2, ?_⟩))
        rcases lt_or_ge (mn H) (mn G) with h | h
        · exact mem_of_lt_mn hmH.1 h
        · rcases hgap with ⟨-, hg⟩ | ⟨hg, -⟩
          · exact hg _ (by omega) (by omega)
          · omega
      rcases h4 with h4 | h4
      · exact hHG (hs2 H hH (by omega))
      · have := hno H hH h4
        omega
  · -- a member below
    have hyH : y ∉ H := fun h => hyX (hss.subset h)
    have haH : mn G ∉ H := fun h => haX (hss.subset h)
    have hHG : H ≠ G := fun h => hyH (h ▸ hyG)
    have hxH := hC.lt H hH
    have hmem := memX.1 (hss.subset (mx_mem (by omega)))
    have hne : mx H ≠ mx G := fun h => hHG (hs2 H hH (by omega))
    have hmH : mn H ≤ mn G := mn_le ha.1 haH
    have hmH' : mn H ≠ mn G := fun h => hHG (hs2 H hH (by omega))
    refine ⟨H, hH, ?_, by omega⟩
    by_cases htH : t ∈ H
    · have := le_mx htH
      rcases hmem with h | h
      · exact h
      · have := le_mx h.2
        omega
    · exfalso
      have hsub : H ⊆ G := fun z hz => by
        rcases memX.1 (hss.subset hz) with rfl | h
        · exact absurd hz htH
        · exact h.2
      have := hC.low H hH G hG (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hHG⟩)
      rcases hgap with ⟨hg, -⟩ | ⟨hg, hg'⟩
      · omega
      · exact hg' H hH (by omega)

/-- If `G` is single and `Near` fails, every admissible `y` is the `mn` of a member that reaches
further than `G`. -/
theorem Fam.far_of_not_near (hC : Fam n C) (hG : G ∈ C) (hs : Single C G) (hn : ¬ Near n C G)
    (hy1 : 1 ≤ y) (hyG : y ∈ G) (hyu : y < mx G)
    (hgap : (mn G < y ∧ ∀ z, mn G < z → z < y → z ∈ G) ∨
      (y < mn G ∧ ∀ J ∈ C, ¬ (y < mx J ∧ mx J < mn G))) :
    ∃ H ∈ C, mn H = y ∧ mx G < mx H := by
  by_contra hno
  push Not at hno
  have h1 := hs.1
  have hun := (Finset.mem_Icc.1 (hC.sub G hG (mx_mem (by omega)))).2
  refine hn ⟨?_, fun h => hC.exchange hG hs hy1 hyG hyu hgap hno (.inr rfl) (by omega)⟩
  obtain ⟨J, hJ, h, h'⟩ := hC.exchange (t := mx G - 1) hG hs hy1 hyG hyu hgap hno
    (.inl (by omega)) (by omega)
  exact ⟨J, hJ, by omega, h'⟩

/-- **The alternative for a single `G`.** -/
theorem Fam.near_or (hC : Fam n C) (hG : G ∈ C) (hs : Single C G) (hn : ¬ Near n C G) :
    Far C G := by
  have h1 := hs.1
  refine ⟨hC.far_of_not_near hG hs hn (by omega) (hs.succ_mem hC hG) h1
    (.inl ⟨by omega, fun z hz hz' => by omega⟩), fun h2 => ?_⟩
  obtain ⟨H, hH, h, h'⟩ := hC.far_of_not_near (y := mn G - 1) hG hs hn (by omega)
    (mem_of_lt_mn (by omega) (by omega)) (by omega) (.inr ⟨by omega, fun J _ => by omega⟩)
  exact ⟨H, hH, by omega, h'⟩

/-- Of two singles with `mn` at distance 2 and the `mn` of a single between them, one is `Near`. -/
theorem Fam.near_of_two (hC : Fam n C) (hG : G ∈ C) (hs : Single C G) (hH : H ∈ C)
    (hsH : Single C H) (hsM : Single C M) (h1 : mn M = mn G + 1)
    (h2 : mn H = mn G + 2) : Near n C G ∨ Near n C H := by
  by_contra hno
  push Not at hno
  have hG1 := hs.1
  have hH1 := hsH.1
  have hM1 := hsM.1
  have hGH : mx H ≠ mx G := fun h => by
    have := hs.2 H hH (by omega)
    subst this
    omega
  -- vertices `mn G` and `mn M` are not `mx - 1` of a member
  have t1 : ∀ J ∈ C, mx J ≠ mn G + 1 := fun J hJ h => by
    obtain rfl := hs.2 J hJ (by omega)
    omega
  have t2 : ∀ J ∈ C, mx J ≠ mn G + 2 := fun J hJ h => by
    obtain rfl := hsM.2 J hJ (by omega)
    omega
  rcases lt_or_gt_of_ne hGH with hlt | hlt
  · -- `G` reaches further: take out `mn G + 2`
    have hmem : mn G + 2 ∈ G := by
      set X := (Finset.Icc 1 (mn G + 2)).erase (mn G) with hX
      have memX : ∀ {z}, z ∈ X ↔ z ≠ mn G ∧ 1 ≤ z ∧ z ≤ mn G + 2 := by simp [hX]
      have ha := mn_spec G
      have haX : mn G ∉ X := fun h => (memX.1 h).1 rfl
      have hmn : mn X = mn G := by
        refine le_antisymm (mn_le ha.1 haX) (not_lt.1 fun h => ?_)
        have := mn_spec X
        exact this.2 (memX.2 (by omega))
      have h2X : mn G + 2 ∈ X := memX.2 (by omega)
      have hmx : mx X = mn G + 2 := le_antisymm (mx_le fun u hu => (memX.1 hu).2.2) (le_mx h2X)
      have hun := (Finset.mem_Icc.1 (hC.sub G hG (mx_mem (by omega)))).2
      have hXC : X ∉ C := fun h => t2 X h hmx
      obtain ⟨J, hJ, ⟨hss, hl⟩ | ⟨hss, hl⟩⟩ := hC.cover X (fun z hz => by
        have := memX.1 hz
        exact Finset.mem_Icc.2 (by omega)) (by omega) hXC
      · have hJm := mn_spec J
        have : mn J = mn G := by
          by_contra hne
          exact hJm.2 (hss.subset (memX.2 (by omega)))
        obtain rfl := hs.2 J hJ (by omega)
        exact hss.subset h2X
      · exfalso
        have := memX.1 (hss.subset (mx_mem (by omega)))
        have := t1 J hJ
        have := t2 J hJ
        omega
    have hne : mx G ≠ mn G + 2 := t2 G hG
    obtain ⟨J, hJ, h, h'⟩ := hC.far_of_not_near hG hs hno.1 (by omega) hmem (by omega)
      (.inl ⟨by omega, fun z hz hz' => by
        rw [show z = mn G + 1 by omega]
        exact hs.succ_mem hC hG⟩)
    obtain rfl := hsH.2 J hJ (by omega)
    omega
  · -- `H` reaches further: take out `mn G`
    have ha := mn_spec G
    obtain ⟨J, hJ, h, h'⟩ := hC.far_of_not_near hH hsH hno.2 ha.1
      (mem_of_lt_mn ha.1 (by omega)) (by omega) (.inr ⟨by omega, fun J hJ h => by
        have := t1 J hJ
        omega⟩)
    obtain rfl := hs.2 J hJ (by omega)
    omega

end Main

section Count

open Finset

variable {n : ℕ} {C : Finset (Finset ℕ)} {G H : Finset ℕ} {v : ℕ}

/-- The vertices that are not ends of singles. -/
noncomputable def good (n : ℕ) (C : Finset (Finset ℕ)) : Finset ℕ := by
  classical
  exact (Icc 1 (n - 1)).filter fun v => ∀ G ∈ C, Single C G → mn G ≠ v ∧ mx G ≠ v + 1

theorem mem_good : v ∈ good n C ↔
    (1 ≤ v ∧ v ≤ n - 1) ∧ ∀ G ∈ C, Single C G → mn G ≠ v ∧ mx G ≠ v + 1 := by
  classical
  simp [good]

theorem Fam.mx_le (hC : Fam n C) (hG : G ∈ C) : mx G ≤ n :=
  (mem_Icc.1 (hC.sub G hG (mx_mem (by have := hC.lt G hG; omega)))).2

/-- A member with an end at `v`, where `v` is not good, is single. -/
theorem single_of_not_good (hv : 1 ≤ v ∧ v ≤ n - 1) (hg : v ∉ good n C) (hG : G ∈ C)
    (h : mn G = v ∨ mx G = v + 1) : Single C G := by
  rw [mem_good] at hg
  push Not at hg
  obtain ⟨H, hH, hs, h'⟩ := hg hv
  clear hg
  have : G = H := by
    by_cases hm : mn H = v
    · exact hs.2 G hG (by omega)
    · have := h' hm
      exact hs.2 G hG (by omega)
  exact this ▸ hs

/-- Each single has two ends of its own. -/
theorem Fam.card_good (hC : Fam n C) [DecidablePred (Single C)] :
    (good n C).card + 2 * (C.filter (Single C)).card = n - 1 := by
  classical
  set S := C.filter (Single C) with hS
  have memS : ∀ {G}, G ∈ S ↔ G ∈ C ∧ Single C G := by simp [hS]
  have i1 : Set.InjOn mn (S : Set (Finset ℕ)) := fun G hG H hH h =>
    (memS.1 hH).2.2 G (memS.1 hG).1 (.inl h)
  have i2 : Set.InjOn (fun G => mx G - 1) (S : Set (Finset ℕ)) := fun G hG H hH h => by
    have h1 := (memS.1 hG).2.1
    have h2 := (memS.1 hH).2.1
    have h : mx G - 1 = mx H - 1 := h
    exact (memS.1 hH).2.2 G (memS.1 hG).1 (by omega)
  have hd : Disjoint (S.image mn) (S.image fun G => mx G - 1) := by
    rw [disjoint_left]
    intro v h1 h2
    obtain ⟨G, hG, rfl⟩ := mem_image.1 h1
    obtain ⟨H, hH, h⟩ := mem_image.1 h2
    have h3 := (memS.1 hH).2.1
    have := (memS.1 hH).2.2 G (memS.1 hG).1 (by omega)
    subst this
    omega
  have hd' : Disjoint (good n C) (S.image mn ∪ S.image fun G => mx G - 1) := by
    rw [disjoint_left]
    intro v h1 h2
    have h1 := (mem_good.1 h1).2
    rcases mem_union.1 h2 with h2 | h2 <;> obtain ⟨G, hG, rfl⟩ := mem_image.1 h2
    · exact (h1 G (memS.1 hG).1 (memS.1 hG).2).1 rfl
    · have h3 := (memS.1 hG).2.1
      exact (h1 G (memS.1 hG).1 (memS.1 hG).2).2 (by omega)
  have hu : good n C ∪ (S.image mn ∪ S.image fun G => mx G - 1) = Icc 1 (n - 1) := by
    ext v
    simp only [mem_union, mem_image, mem_Icc]
    constructor
    · rintro (h | ⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩)
      · exact (mem_good.1 h).1
      all_goals
        have h1 := (memS.1 hG).2.1
        have h2 := hC.mx_le (memS.1 hG).1
        have h3 := mn_spec G
        omega
    · intro hv
      by_contra hno
      push Not at hno
      refine hno.1 (mem_good.2 ⟨hv, fun G hG hs => ⟨hno.2.1 G (memS.2 ⟨hG, hs⟩), fun h => ?_⟩⟩)
      exact hno.2.2 G (memS.2 ⟨hG, hs⟩) (by omega)
  have := card_union_of_disjoint hd'
  rw [hu, card_union_of_disjoint hd, card_image_of_injOn i1, card_image_of_injOn i2,
    Nat.card_Icc] at this
  omega

/-- The numbers of singles that are not near (`q`) and not far (`p`): `K ≤ 2 q + g` and
`2 q ≤ p + 2 g + 1`, for `K` singles and `g` other vertices. -/
theorem Fam.card_not_near (hC : Fam n C) [DecidablePred (Single C)] [DecidablePred (Near n C)]
    [DecidablePred (Far C)] :
    (C.filter (Single C)).card ≤
        2 * ((C.filter (Single C)).filter fun G => ¬ Near n C G).card + (good n C).card ∧
      2 * ((C.filter (Single C)).filter fun G => ¬ Near n C G).card ≤
        ((C.filter (Single C)).filter fun G => ¬ Far C G).card + 2 * (good n C).card + 1 := by
  set S := C.filter (Single C) with hS
  set A := S.filter (Near n C) with hA
  set P := S.filter (fun G => ¬ Far C G) with hP
  set Q := S.filter (fun G => ¬ Near n C G) with hQ
  have memA : ∀ {G}, G ∈ A ↔ (G ∈ C ∧ Single C G) ∧ Near n C G := by simp [hA, hS]
  have memQ : ∀ {G}, G ∈ Q ↔ (G ∈ C ∧ Single C G) ∧ ¬ Near n C G := by simp [hQ, hS]
  have memP : ∀ {G}, G ∈ P ↔ (G ∈ C ∧ Single C G) ∧ ¬ Far C G := by simp [hP, hS]
  have hsum : A.card + Q.card = S.card := card_filter_add_card_filter_not _
  -- the vertex before `mx G - 1`, for `G` in `A`
  have hAle : A.card ≤ (good n C).card + Q.card := by
    have hinj : Set.InjOn (fun G => mx G - 2) (A : Set (Finset ℕ)) := fun G hG H hH h => by
      have h1 := (memA.1 hG).1.2.1
      have h2 := (memA.1 hH).1.2.1
      have h3 := mn_spec G
      have h4 := mn_spec H
      have h : mx G - 2 = mx H - 2 := h
      exact (memA.1 hH).1.2.2 G (memA.1 hG).1.1 (by omega)
    rw [← card_image_of_injOn hinj]
    refine (card_le_card (t := good n C ∪ Q.image fun G => mx G - 1) fun v hv => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    obtain ⟨G, hG, rfl⟩ := mem_image.1 hv
    obtain ⟨⟨hGC, hs⟩, ⟨J, hJ, h1, h2⟩, -⟩ := memA.1 hG
    have h3 := hs.1
    have h4 := mn_spec G
    have h5 := hC.mx_le hGC
    by_cases hg : mx G - 2 ∈ good n C
    · exact mem_union_left _ hg
    have hsJ : Single C J := single_of_not_good (by omega) hg hJ (by omega)
    refine mem_union_right _ (mem_image.2 ⟨J, memQ.2 ⟨⟨hJ, hsJ⟩, fun hN => ?_⟩, by omega⟩)
    obtain ⟨J', hJ', h6, h7⟩ := hN.2 (by omega)
    obtain rfl := hs.2 J' hJ' (by omega)
    omega
  -- the two neighbours of `mn G`, for `G` in `Q`
  set N₁ := Q.image fun G => mn G + 1 with hN₁
  set N₂ := (Q.filter (2 ≤ mn ·)).image fun G => mn G - 1 with hN₂
  have c1 : N₁.card = Q.card := card_image_of_injOn fun G hG H hH h => by
    have h : mn G + 1 = mn H + 1 := h
    exact (memQ.1 hH).1.2.2 G (memQ.1 hG).1.1 (by omega)
  have c2 : N₂.card = (Q.filter (2 ≤ mn ·)).card := card_image_of_injOn fun G hG H hH h => by
    have hG := mem_filter.1 hG
    have hH := mem_filter.1 hH
    have h : mn G - 1 = mn H - 1 := h
    exact (memQ.1 hH.1).1.2.2 G (memQ.1 hG.1).1.1 (by omega)
  have c3 : Q.card ≤ (Q.filter (2 ≤ mn ·)).card + 1 := by
    have h1 : (Q.filter fun G => ¬ 2 ≤ mn G).card ≤ 1 := card_le_one.2 fun G hG H hH => by
      have hG := mem_filter.1 hG
      have hH := mem_filter.1 hH
      have h3 := mn_spec G
      have h4 := mn_spec H
      exact (memQ.1 hH.1).1.2.2 G (memQ.1 hG.1).1.1 (by omega)
    have := card_filter_add_card_filter_not (s := Q) (2 ≤ mn ·)
    omega
  have s1 : N₁ ⊆ good n C ∪ P.image mn := fun v hv => by
    obtain ⟨G, hG, rfl⟩ := mem_image.1 hv
    obtain ⟨⟨hGC, hs⟩, hN⟩ := memQ.1 hG
    obtain ⟨⟨H, hH, h1, h2⟩, -⟩ := hC.near_or hGC hs hN
    have h3 := hs.1
    have h5 := hC.mx_le hGC
    by_cases hg : mn G + 1 ∈ good n C
    · exact mem_union_left _ hg
    have hsH : Single C H := single_of_not_good (by omega) hg hH (by omega)
    refine mem_union_right _ (mem_image.2 ⟨H, memP.2 ⟨⟨hH, hsH⟩, fun hF => ?_⟩, h1⟩)
    have h4 := mn_spec G
    obtain ⟨J, hJ, h6, h7⟩ := hF.2 (by omega)
    obtain rfl := hs.2 J hJ (by omega)
    omega
  have s2 : N₂ ⊆ good n C ∪ P.image mn := fun v hv => by
    obtain ⟨G, hG, rfl⟩ := mem_image.1 hv
    obtain ⟨hG, h2G⟩ := mem_filter.1 hG
    obtain ⟨⟨hGC, hs⟩, hN⟩ := memQ.1 hG
    obtain ⟨H, hH, h1, h2⟩ := (hC.near_or hGC hs hN).2 h2G
    have h3 := hs.1
    have h5 := hC.mx_le hGC
    by_cases hg : mn G - 1 ∈ good n C
    · exact mem_union_left _ hg
    have hsH : Single C H := single_of_not_good (by omega) hg hH (by omega)
    refine mem_union_right _ (mem_image.2 ⟨H, memP.2 ⟨⟨hH, hsH⟩, fun hF => ?_⟩, by omega⟩)
    obtain ⟨J, hJ, h6, h7⟩ := hF.1
    obtain rfl := hs.2 J hJ (by omega)
    omega
  have s3 : N₁ ∩ N₂ ⊆ good n C := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    refine (mem_union.1 (s1 h1)).resolve_right fun h3 => ?_
    obtain ⟨M, hM, h3⟩ := mem_image.1 h3
    obtain ⟨G, hG, h1⟩ := mem_image.1 h1
    obtain ⟨H, hH, h2⟩ := mem_image.1 h2
    obtain ⟨hH, h2H⟩ := mem_filter.1 hH
    have hG := memQ.1 hG
    have hH := memQ.1 hH
    rcases hC.near_of_two hG.1.1 hG.1.2 hH.1.1 hH.1.2 (memP.1 hM).1.2 (by omega) (by omega) with
      h | h
    · exact hG.2 h
    · exact hH.2 h
  have c4 := card_union_add_card_inter N₁ N₂
  have c5 := card_le_card s3
  have c6 := (card_le_card (union_subset s1 s2)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  omega

/-- The dual of a set: the complement in reversed order. -/
def dual (n : ℕ) (G : Finset ℕ) : Finset ℕ := (Icc 1 n).filter fun x => n + 1 - x ∉ G

theorem mem_dual {x : ℕ} : x ∈ dual n G ↔ (1 ≤ x ∧ x ≤ n) ∧ n + 1 - x ∉ G := by simp [dual]

theorem dual_dual (hG : G ⊆ Icc 1 n) : dual n (dual n G) = G := by
  ext x
  rw [mem_dual, mem_dual]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    refine h2 ⟨by omega, ?_⟩
    rwa [show n + 1 - (n + 1 - x) = x by omega]
  · intro h
    have h1 := mem_Icc.1 (hG h)
    refine ⟨h1, fun h2 => h2.2 ?_⟩
    rwa [show n + 1 - (n + 1 - x) = x by omega]

theorem dual_ssubset (hG : G ⊆ Icc 1 n) (hH : H ⊆ Icc 1 n) :
    dual n G ⊂ dual n H ↔ H ⊂ G := by
  have key : ∀ {G H : Finset ℕ}, H ⊆ G → dual n G ⊆ dual n H := fun h x hx =>
    mem_dual.2 ⟨(mem_dual.1 hx).1, fun h' => (mem_dual.1 hx).2 (h h')⟩
  have key' : dual n G ⊆ dual n H ↔ H ⊆ G :=
    ⟨fun h => by simpa [dual_dual hG, dual_dual hH] using key h, key⟩
  have key'' : dual n H ⊆ dual n G ↔ G ⊆ H :=
    ⟨fun h => by simpa [dual_dual hG, dual_dual hH] using key h, key⟩
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset, key', key'']

theorem ends_dual (hG : G ⊆ Icc 1 n) (h : mn G < mx G) :
    mn (dual n G) + mx G = n + 1 ∧ mx (dual n G) + mn G = n + 1 := by
  have h1 := mn_spec G
  have hm := mx_mem (G := G) (by omega)
  have h2 := mem_Icc.1 (hG hm)
  constructor
  · have a1 : mn (dual n G) ≤ n + 1 - mx G := mn_le (by omega) fun h' => (mem_dual.1 h').2 (by
      rwa [show n + 1 - (n + 1 - mx G) = mx G by omega])
    have a2 := mn_spec (dual n G)
    by_contra hne
    refine a2.2 (mem_dual.2 ⟨by omega, fun h' => ?_⟩)
    have := le_mx h'
    omega
  · have a1 : n + 1 - mn G ≤ mx (dual n G) := le_mx (mem_dual.2 ⟨by omega, by
      rw [show n + 1 - (n + 1 - mn G) = mn G by omega]
      exact h1.2⟩)
    have a2 := mem_dual.1 (mx_mem (G := dual n G) (by omega))
    have a3 := mn_le (by omega) a2.2
    omega

theorem Fam.dual (hC : Fam n C) : Fam n (C.image (dual n)) := by
  refine ⟨fun G hG => ?_, fun G hG => ?_, fun T hT W hW h => ?_, fun X hX hlt hXC => ?_⟩
  · obtain ⟨G, -, rfl⟩ := mem_image.1 hG
    exact filter_subset _ _
  · obtain ⟨G, hG', rfl⟩ := mem_image.1 hG
    have h1 := hC.lt G hG'
    have h2 := ends_dual (hC.sub G hG') h1
    have h3 := hC.mx_le hG'
    omega
  · obtain ⟨T, hT', rfl⟩ := mem_image.1 hT
    obtain ⟨W, hW', rfl⟩ := mem_image.1 hW
    clear hT hW
    rename' hT' => hT, hW' => hW
    have h1 := ends_dual (hC.sub T hT) (hC.lt T hT)
    have h2 := ends_dual (hC.sub W hW) (hC.lt W hW)
    have h3 := hC.low W hW T hT ((dual_ssubset (hC.sub T hT) (hC.sub W hW)).1 h)
    omega
  · have hY : TwoChains.dual n X ⊆ Icc 1 n := filter_subset _ _
    have h1 := ends_dual hX hlt
    have h0 := (mem_Icc.1 (hX (mx_mem (by omega)))).2
    obtain ⟨G, hG, h⟩ := hC.cover (TwoChains.dual n X) hY (by omega) fun h =>
      hXC (mem_image.2 ⟨_, h, dual_dual hX⟩)
    have h2 := ends_dual (hC.sub G hG) (hC.lt G hG)
    refine ⟨_, mem_image_of_mem _ hG, h.symm.imp (fun h => ?_) fun h => ?_⟩
    · have := (dual_ssubset hY (hC.sub G hG)).2 h.1
      rw [dual_dual hX] at this
      exact ⟨this, by omega⟩
    · have := (dual_ssubset (hC.sub G hG) hY).2 h.1
      rw [dual_dual hX] at this
      exact ⟨this, by omega⟩

/-- A property of members in terms of the ends passes to the dual family. -/
theorem Fam.single_dual (hC : Fam n C) (hG : G ∈ C) :
    (Single (C.image (TwoChains.dual n)) (TwoChains.dual n G) ↔ Single C G) ∧
      (Near n (C.image (TwoChains.dual n)) (TwoChains.dual n G) ↔ Far C G) ∧
      (Far (C.image (TwoChains.dual n)) (TwoChains.dual n G) ↔ Near n C G) := by
  have e : ∀ H ∈ C, mn (TwoChains.dual n H) + mx H = n + 1 ∧
      mx (TwoChains.dual n H) + mn H = n + 1 ∧ 1 ≤ mn H ∧ mn H < mx H ∧ mx H ≤ n := fun H hH =>
    have h := ends_dual (hC.sub H hH) (hC.lt H hH)
    ⟨h.1, h.2, (mn_spec H).1, hC.lt H hH, hC.mx_le hH⟩
  have eG := e G hG
  have inj : ∀ H ∈ C, TwoChains.dual n H = TwoChains.dual n G ↔ H = G := fun H hH =>
    ⟨fun h => by rw [← dual_dual (hC.sub H hH), h, dual_dual (hC.sub G hG)], fun h => h ▸ rfl⟩
  simp only [Single, Near, Far, forall_mem_image, exists_mem_image]
  refine ⟨and_congr (by omega) (forall₂_congr fun H hH => ?_),
    and_congr (exists_congr fun H => and_congr_right fun hH => ?_)
      (imp_congr (by omega) (exists_congr fun H => and_congr_right fun hH => ?_)),
    and_congr (exists_congr fun H => and_congr_right fun hH => ?_)
      (imp_congr (by omega) (exists_congr fun H => and_congr_right fun hH => ?_))⟩
  · have := e H hH
    rw [inj H hH]
    exact imp_congr_left (by omega)
  all_goals
    have := e H hH
    omega

/-- **Few singles.** `K ≤ 5 g + 2`, for `K` singles and `g` other vertices. -/
theorem Fam.card_single_le (hC : Fam n C) [DecidablePred (Single C)] :
    (C.filter (Single C)).card ≤ 5 * (good n C).card + 2 := by
  classical
  have inj : Set.InjOn (TwoChains.dual n) (C : Set (Finset ℕ)) := fun G hG H hH h => by
    rw [← dual_dual (hC.sub G hG), h, dual_dual (hC.sub H hH)]
  -- the number of singles with a property is the same in the dual family
  have hcard : ∀ (p q : Finset ℕ → Prop) [DecidablePred p] [DecidablePred q], (∀ G ∈ C, (p (TwoChains.dual n G) ↔ q G)) →
      (((C.image (TwoChains.dual n)).filter (Single (C.image (TwoChains.dual n)))).filter p).card =
        ((C.filter (Single C)).filter q).card := fun p q _ _ hpq => by
    rw [filter_filter, filter_filter, filter_image, card_image_of_injOn
      (inj.mono (coe_subset.2 (filter_subset _ _)))]
    exact congrArg card (filter_congr fun G hG =>
      and_congr (hC.single_dual hG).1 (hpq G hG))
  have hS := hcard (fun _ => True) (fun _ => True) fun _ _ => Iff.rfl
  simp only [filter_true] at hS
  have hN := hcard (fun G => ¬ Near n _ G) (fun G => ¬ Far C G) fun G hG =>
    not_congr (hC.single_dual hG).2.1
  have hF := hcard (fun G => ¬ Far _ G) (fun G => ¬ Near n C G) fun G hG =>
    not_congr (hC.single_dual hG).2.2
  have h1 := hC.card_not_near
  have h2 := hC.dual.card_not_near
  have h3 := hC.card_good
  have h4 := hC.dual.card_good
  rw [hS] at h2 h4
  rw [hN, hF] at h2
  omega

/-- **The count.** A component with `k ≥ 3` vertices has at least `k - 1 ≥ 2k / 3` edges. -/
theorem Fam.two_mul_le (hC : Fam n C) [DecidablePred (Single C)] :
    2 * (n - 1) ≤ 3 * C.card + (C.filter (Single C)).card := by
  classical
  let r : Finset ℕ → ℕ → Prop := fun G v => mn G = v ∨ mx G = v + 1
  set V := Icc 1 (n - 1) with hV
  have hdeg : ∀ v ∈ V, 1 ≤ (C.filter (r · v)).card := fun v hv => by
    have := mem_Icc.1 hv
    obtain ⟨G, hG, h⟩ := hC.exists_touch this.1 (by omega)
    exact card_pos.2 ⟨G, mem_filter.2 ⟨hG, h.elim (fun h => .inr h.1) fun h => .inl h.1⟩⟩
  set D := V.filter fun v => (C.filter (r · v)).card = 1 with hD
  have htwo : ∀ G : Finset ℕ, (V.filter (r G ·)).card ≤ 2 := fun G =>
    (card_le_card (t := {mn G, mx G - 1}) fun v hv => by
      have := (mem_filter.1 hv).2
      simp only [mem_insert, mem_singleton]
      rcases this with h | h <;> omega).trans card_le_two
  -- all vertices
  have h1 : V.card + (V.filter fun v => ¬ (C.filter (r · v)).card = 1).card ≤ 2 * C.card := by
    have e : ∑ G ∈ C, (V.filter (r G ·)).card = ∑ v ∈ V, (C.filter (r · v)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    have u : ∑ G ∈ C, (V.filter (r G ·)).card ≤ C.card * 2 :=
      sum_le_card_nsmul _ _ _ fun G _ => htwo G
    have l : ∑ v ∈ V, (1 + if ¬ (C.filter (r · v)).card = 1 then 1 else 0) ≤
        ∑ v ∈ V, (C.filter (r · v)).card := sum_le_sum fun v hv => by
      have := hdeg v hv
      split_ifs <;> omega
    rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter] at l
    omega
  -- the vertices with one member
  have h2 : D.card ≤ C.card + (C.filter (Single C)).card := by
    have e : ∑ G ∈ C, (D.filter (r G ·)).card = ∑ v ∈ D, (C.filter (r · v)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    have e' : ∑ v ∈ D, (C.filter (r · v)).card = D.card := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun v hv => (mem_filter.1 hv).2
    have u : ∑ G ∈ C, (D.filter (r G ·)).card ≤ ∑ G ∈ C, (1 + if Single C G then 1 else 0) :=
      sum_le_sum fun G hG => by
        split_ifs with hs
        · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (htwo G)
        · refine card_le_one.2 fun v hv w hw => ?_
          by_contra hne
          obtain ⟨hvD, hv⟩ := mem_filter.1 hv
          obtain ⟨hwD, hw⟩ := mem_filter.1 hw
          have uniq : ∀ x ∈ D, r G x → ∀ H ∈ C, r H x → H = G := fun x hx hGx H hH hHx => by
            obtain ⟨K, hK⟩ := card_eq_one.1 (mem_filter.1 hx).2
            have a1 : H ∈ C.filter (r · x) := mem_filter.2 ⟨hH, hHx⟩
            have a2 : G ∈ C.filter (r · x) := mem_filter.2 ⟨hG, hGx⟩
            rw [hK, mem_singleton] at a1 a2
            rw [a1, a2]
          have hlt := hC.lt G hG
          refine hs ⟨?_, fun H hH h => ?_⟩
          · rcases hv with hv | hv <;> rcases hw with hw | hw <;> omega
          · by_cases hx : r H v
            · exact uniq v hvD hv H hH hx
            · refine uniq w hwD hw H hH ?_
              simp only [r] at hv hw hx ⊢
              omega
    have u' : ∑ G ∈ C, (if Single C G then 1 else 0) = (C.filter (Single C)).card := by
      rw [card_filter]
    rw [sum_add_distrib, ← card_eq_sum_ones] at u
    omega
  have h3 : D.card + (V.filter fun v => ¬ (C.filter (r · v)).card = 1).card = V.card :=
    card_filter_add_card_filter_not _
  have h4 : V.card = n - 1 := by simp [hV]
  omega

/-- The bound for the core, in terms of the ends. -/
theorem Fam.card_ge (hC : Fam n C) : 17 * n ≤ 33 * C.card + 19 := by
  classical
  have h1 := hC.card_good
  have h2 := hC.card_single_le
  have h3 := hC.two_mul_le
  omega

/-- **The bound.** A maximal family with (P) on `{1, …, n}` has at least `(17 n - 19) / 33` members
that are not initial segments. -/
theorem IsMaximal.card_core_ge {F : Finset (Finset ℕ)} (hF : IsMaximal (Icc 1 n) F) :
    17 * n ≤ 33 * (core (Icc 1 n) F).card + 19 :=
  hF.fam.card_ge

end Count

end TwoChains
