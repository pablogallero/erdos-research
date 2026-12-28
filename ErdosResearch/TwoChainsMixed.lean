module
public import ErdosResearch.TwoChainsBound

/-!
# `sat*(n, 2C₂) ≥ (5 n + 1) / 3`

Notation as in `ErdosResearch.TwoChainsEnds`. A point `v` is *mixed* if some member of the core has
`mn = v` and some member has `mx = v + 1`. A member is *lonely* (`Lonely C G`) if no other member
has the same `mn` or the same `mx`.

* `First C G p`: `p` is the least point `≥ mn G` such that some member has `mx = p + 1`.
  `Last C G q`: `q` is the greatest point `< mx G` such that some member has `mn = q`.
* `Fam.owner`: for a lonely `G`, either `p` is mixed and `G` has the least `mx` among the lonely
  members with the same `p`, or `q` is mixed and `G` has the greatest `mn` among the lonely members
  with the same `q`. So there are at most twice as many lonely members as mixed points.
* `Fam.two_mul_le_three_mul`: counting then gives `3 |C| ≥ 2 (n - 1)`.
* `Saturated.five_mul_card_le`: `5 n + 1 ≤ 3 |F|` for every `2C₂`-saturated family `F` of subsets of
  an `n`-element set.

See `notes/two-chains-mixed.md`.
-/

@[expose] public section

namespace TwoChains

open Finset

variable {n p q x : ℕ} {C : Finset (Finset ℕ)} {G H : Finset ℕ}

/-- No other member has the same `mn` or the same `mx`. -/
def Lonely (C : Finset (Finset ℕ)) (G : Finset ℕ) : Prop :=
  ∀ H ∈ C, mn H = mn G ∨ mx H = mx G → H = G

/-- `p` is the least point `≥ mn G` such that `p + 1` is the `mx` of a member. -/
def First (C : Finset (Finset ℕ)) (G : Finset ℕ) (p : ℕ) : Prop :=
  mn G ≤ p ∧ (∃ D ∈ C, mx D = p + 1) ∧ ∀ D ∈ C, mn G < mx D → p < mx D

/-- `q` is the greatest point `< mx G` that is the `mn` of a member. -/
def Last (C : Finset (Finset ℕ)) (G : Finset ℕ) (q : ℕ) : Prop :=
  q < mx G ∧ (∃ U ∈ C, mn U = q) ∧ ∀ U ∈ C, mn U < mx G → mn U ≤ q

theorem Fam.exists_first (hC : Fam n C) (hG : G ∈ C) : ∃ p, First C G p := by
  classical
  obtain ⟨D, hD, hmin⟩ := exists_min_image (C.filter fun D => mn G < mx D) mx
    ⟨G, mem_filter.2 ⟨hG, hC.lt G hG⟩⟩
  obtain ⟨hD, hlt⟩ := mem_filter.1 hD
  refine ⟨mx D - 1, by omega, ⟨D, hD, by omega⟩, fun E hE h => ?_⟩
  have := hmin E (mem_filter.2 ⟨hE, h⟩)
  omega

theorem Fam.exists_last (hC : Fam n C) (hG : G ∈ C) : ∃ q, Last C G q := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_max_image (C.filter fun U => mn U < mx G) mn
    ⟨G, mem_filter.2 ⟨hG, hC.lt G hG⟩⟩
  obtain ⟨hU, hlt⟩ := mem_filter.1 hU
  exact ⟨mn U, hlt, ⟨U, hU, rfl⟩, fun V hV h => hmax V (mem_filter.2 ⟨hV, h⟩)⟩

/-- A lonely member contains all points after its `mn`, up to `p`. -/
theorem Fam.mem_of_first (hC : Fam n C) (hG : G ∈ C) (hl : Lonely C G) (hp : First C G p)
    (h1 : mn G < x) (h2 : x ≤ p) : x ∈ G := by
  have ha := mn_spec G
  have hpG := hp.2.2 G hG (hC.lt G hG)
  have hn := hC.mx_le hG
  set X := (Icc 1 p).erase (mn G) with hX
  have memX : ∀ {u}, u ∈ X ↔ u ≠ mn G ∧ 1 ≤ u ∧ u ≤ p := by simp [hX]
  have hmn : mn X = mn G := by
    refine le_antisymm (mn_le ha.1 fun h => (memX.1 h).1 rfl) (not_lt.1 fun h => ?_)
    have := mn_spec X
    exact this.2 (memX.2 (by omega))
  have hmx : mx X = p :=
    le_antisymm (TwoChains.mx_le fun u hu => (memX.1 hu).2.2) (le_mx (memX.2 (by omega)))
  by_cases hXC : X ∈ C
  · obtain h := hl X hXC (.inl hmn)
    rw [h] at hmx
    omega
  obtain ⟨U, hU, ⟨hs, hlt⟩ | ⟨hs, hlt⟩⟩ := hC.cover X
    (fun u hu => by have := memX.1 hu; exact mem_Icc.2 (by omega)) (by omega) hXC
  · have hu := mn_spec U
    have : mn U = mn G := by
      by_contra hne
      exact hu.2 (hs.subset (memX.2 (by omega)))
    rw [← hl U hU (.inl this)]
    exact hs.subset (memX.2 (by omega))
  · have h3 := memX.1 (hs.subset (mx_mem (by omega)))
    have := hp.2.2 U hU (by omega)
    omega

/-- A lonely member contains no point after `q`, except its `mx`. -/
theorem Fam.notMem_of_last (hC : Fam n C) (hG : G ∈ C) (hl : Lonely C G) (hq : Last C G q)
    (h1 : q < x) (h2 : x < mx G) : x ∉ G := by
  have hn := hC.mx_le hG
  set X := insert (mx G) (Icc 1 q) with hX
  have memX : ∀ {u}, u ∈ X ↔ u = mx G ∨ 1 ≤ u ∧ u ≤ q := by simp [hX]
  have hxX : x ∉ X := fun h => by have := memX.1 h; omega
  have hmn : mn X = q + 1 := by
    refine le_antisymm (mn_le (by omega) fun h => by have := memX.1 h; omega)
      (not_lt.1 fun h => ?_)
    have := mn_spec X
    exact this.2 (memX.2 (by omega))
  have hmx : mx X = mx G := le_antisymm (TwoChains.mx_le fun u hu => by have := memX.1 hu; omega)
    (le_mx (memX.2 (.inl rfl)))
  by_cases hXC : X ∈ C
  · exact hl X hXC (.inr hmx) ▸ hxX
  obtain ⟨U, hU, ⟨hs, hlt⟩ | ⟨hs, hlt⟩⟩ := hC.cover X
    (fun u hu => by have := memX.1 hu; exact mem_Icc.2 (by omega)) (by omega) hXC
  · have hu := mn_spec U
    have := hq.2.2 U hU (by omega)
    exact absurd (hs.subset (memX.2 (.inr ⟨hu.1, this⟩))) hu.2
  · have h3 := memX.1 (hs.subset (mx_mem (by omega)))
    have := hl U hU (.inr (by omega))
    exact fun h => hxX (hs.subset (this ▸ h))

/-- **Owners.** If `p` is mixed, then `G` has the least `mx` among the lonely members with the same
`p`; or the dual holds for `q`. -/
theorem Fam.owner (hC : Fam n C) (hG : G ∈ C) (hl : Lonely C G) (hp : First C G p)
    (hq : Last C G q)
    (h1 : (∃ U ∈ C, mn U = p) → ∃ H ∈ C, Lonely C H ∧ First C H p ∧ mx H < mx G)
    (h2 : (∃ D ∈ C, mx D = q + 1) → ∃ H ∈ C, Lonely C H ∧ Last C H q ∧ mn G < mn H) : False := by
  have ha := mn_spec G
  have hlt := hC.lt G hG
  have hpG := hp.2.2 G hG hlt
  have hqG := hq.2.2 G hG hlt
  have hn := hC.mx_le hG
  have huG : mx G ∈ G := mx_mem (by omega)
  -- the point that goes out
  obtain ⟨y, hyG, hyp, y2, y4⟩ : ∃ y ∈ G, y ≤ p ∧ (∀ U ∈ C, mn U = y → mx U < mx G) ∧
      (y < mn G → ∀ D ∈ C, y < mx D → p < mx D) := by
    by_cases hm : ∃ U ∈ C, mn U = p
    · obtain ⟨H, hH, hHl, hHp, hHx⟩ := h1 hm
      refine ⟨mn H, ?_, hHp.1, fun U hU h => hHl U hU (.inl h) ▸ hHx, fun _ => hHp.2.2⟩
      rcases lt_trichotomy (mn H) (mn G) with h | h | h
      · exact mem_of_lt_mn (mn_spec H).1 h
      · rw [hl H hH (.inl h)] at hHx
        omega
      · exact hC.mem_of_first hG hl hp h hHp.1
    · have hne : mn G ≠ p := fun h => hm ⟨G, hG, h⟩
      have := hp.1
      exact ⟨p, hC.mem_of_first hG hl hp (by omega) le_rfl, le_rfl,
        fun U hU h => absurd ⟨U, hU, h⟩ hm, fun h => by omega⟩
  -- the point that comes in
  obtain ⟨t, htG, hqt, htn, t2, t4⟩ : ∃ t, t ∉ G ∧ q < t ∧ t ≤ n ∧
      (∀ D ∈ C, mx D = t → mn G < mn D) ∧ (mx G < t → ∀ U ∈ C, mn U < t → mn U ≤ q) := by
    by_cases hm : ∃ D ∈ C, mx D = q + 1
    · obtain ⟨H, hH, hHl, hHq, hHm⟩ := h2 hm
      refine ⟨mx H, ?_, hHq.1, hC.mx_le hH, fun D hD h => hHl D hD (.inr h) ▸ hHm,
        fun _ => hHq.2.2⟩
      rcases lt_trichotomy (mx H) (mx G) with h | h | h
      · exact hC.notMem_of_last hG hl hq hHq.1 h
      · rw [hl H hH (.inr h)] at hHm
        omega
      · exact fun h' => by have := le_mx h'; omega
    · have hne : mx G ≠ q + 1 := fun h => hm ⟨G, hG, h⟩
      have := hq.1
      exact ⟨q + 1, hC.notMem_of_last hG hl hq (by omega) (by omega), by omega, by omega,
        fun D hD h => absurd ⟨D, hD, h⟩ hm, fun h => by omega⟩
  have hy1 := (mem_Icc.1 (hC.sub G hG hyG)).1
  have hyt : y ≠ t := fun h => htG (h ▸ hyG)
  have before : ∀ z, 1 ≤ z → z < y → z ≠ mn G → z ∈ G := fun z hz1 hz hne => by
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_of_lt_mn hz1 h
    · exact hC.mem_of_first hG hl hp h (by omega)
  -- the exchange
  set X := insert t (G.erase y) with hX
  have memX : ∀ {u}, u ∈ X ↔ u = t ∨ u ≠ y ∧ u ∈ G := by simp [hX]
  have hyX : y ∉ X := fun h => (memX.1 h).elim hyt fun h => h.1 rfl
  have haX : mn G ∉ X := fun h => (memX.1 h).elim (fun h => by omega) fun h => ha.2 h.2
  have huX : mx G ∈ X := memX.2 (.inr ⟨by omega, huG⟩)
  have htX : t ∈ X := memX.2 (.inl rfl)
  have hmX := mn_spec X
  have hmn : mn X = y ∨ mn X = mn G := by
    by_cases h : mn X = y
    · exact .inl h
    · refine .inr (le_antisymm (mn_le ha.1 haX) (mn_le hmX.1 fun h' => ?_))
      exact hmX.2 (memX.2 (.inr ⟨h, h'⟩))
  have hmX2 := mn_le hy1 hyX
  have hmxG := le_mx huX
  have hmx : mx X = t ∨ mx X ≤ mx G :=
    (memX.1 (mx_mem (by omega))).imp id fun h => le_mx h.2
  have hXC : X ∉ C := fun h => by
    rcases hmn with h' | h'
    · have := y2 X h h'
      omega
    · exact htG (hl X h (.inl h') ▸ htX)
  obtain ⟨U, hU, ⟨hs, hlt'⟩ | ⟨hs, hlt'⟩⟩ := hC.cover X
    (fun u hu => (memX.1 hu).elim (fun h => mem_Icc.2 (by omega)) fun h => hC.sub G hG h.2)
    (by omega) hXC
  · have hu := mn_spec U
    by_cases hyU : y ∈ U
    · have hGU : G ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun h => htG (h ▸ hs.subset htX)⟩
        by_cases hzy : z = y
        · exact hzy ▸ hyU
        · exact hs.subset (memX.2 (.inr ⟨hzy, hz⟩))
      have h3 := hC.low G hG U hU hGU
      have h4 := t4 (by omega) U hU (by omega)
      have := hq.1
      omega
    · have h3 := mn_le hy1 hyU
      by_cases hy : mn U = y
      · have := y2 U hU hy
        have := le_mx (hs.subset huX)
        omega
      · have : mn U = mn G := by
          by_contra hne
          exact hu.2 (hs.subset (memX.2 (.inr ⟨hy, before _ hu.1 (by omega) hne⟩)))
        exact htG (hl U hU (.inl this) ▸ hs.subset htX)
  · have hD : mx U ∈ U := mx_mem (by omega)
    by_cases htU : t ∈ U
    · have h3 := le_mx htU
      by_cases h4 : mx U = t
      · exact haX (hs.subset (mem_of_lt_mn ha.1 (t2 U hU h4)))
      · have h5 := ((memX.1 (hs.subset hD)).resolve_left h4).2
        have h6 := le_mx h5
        have : mx U = mx G := by
          by_contra hne
          exact hC.notMem_of_last hG hl hq (by omega) (by omega) h5
        exact htG (hl U hU (.inr this) ▸ htU)
    · have hUG : U ⊂ G := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun h => hyX (hs.subset (h ▸ hyG))⟩
        exact ((memX.1 (hs.subset hz)).resolve_left fun h => htU (h ▸ hz)).2
      have h3 := hC.low U hU G hG hUG
      have h4 := y4 (by omega) U hU (by omega)
      have := hp.1
      omega

/-- The values of a function, and the elements that have a value of their own. -/
theorem two_mul_card_image_le {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    [DecidablePred fun a => ∀ b ∈ S, f b = f a → b = a] :
    2 * (S.image f).card ≤ S.card + (S.filter fun a => ∀ b ∈ S, f b = f a → b = a).card := by
  classical
  let P : α → Prop := fun a => ∀ b ∈ S, f b = f a → b = a
  change 2 * (S.image f).card ≤ S.card + (S.filter P).card
  have h1 : 2 * ((S.filter fun a => ¬ P a).image f).card ≤ (S.filter fun a => ¬ P a).card := by
    refine mul_card_image_le_card _ _ fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    obtain ⟨haS, haP⟩ := mem_filter.1 ha
    simp only [P] at haP
    push Not at haP
    obtain ⟨c, hc, hfc, hne⟩ := haP
    refine one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, rfl⟩, c, mem_filter.2 ⟨mem_filter.2 ⟨hc, ?_⟩, hfc⟩,
      fun h => hne h.symm⟩
    exact fun h => hne (h a haS hfc.symm).symm
  have h2 : ((S.filter P).image f).card ≤ (S.filter P).card := card_image_le
  have h3 : S.image f = (S.filter P).image f ∪ (S.filter fun a => ¬ P a).image f := by
    rw [← image_union, filter_union_filter_not_eq]
  have h4 := card_filter_add_card_filter_not (s := S) P
  have h5 := card_union_le ((S.filter P).image f) ((S.filter fun a => ¬ P a).image f)
  rw [← h3] at h5
  omega

/-- **The bound for the core**: `3 |C| ≥ 2 (n - 1)`. -/
theorem Fam.two_mul_le_three_mul (hC : Fam n C) : 2 * (n - 1) ≤ 3 * C.card := by
  classical
  set A := C.image mn with hA
  set B := C.image (fun G => mx G - 1) with hB
  set L := C.filter (Lonely C) with hL
  have hpos : ∀ G ∈ C, 1 ≤ mn G ∧ mn G < mx G := fun G hG => ⟨(mn_spec G).1, hC.lt G hG⟩
  have memB : ∀ {v}, v ∈ B ↔ ∃ D ∈ C, mx D = v + 1 := fun {v} => by
    simp only [hB, mem_image]
    refine exists_congr fun D => and_congr_right fun hD => ?_
    have := hpos D hD
    omega
  have memA : ∀ {v}, v ∈ A ↔ ∃ U ∈ C, mn U = v := by simp [hA]
  -- every point is in `A` or in `B`
  have h1 : n - 1 ≤ (A ∪ B).card := by
    have : Icc 1 (n - 1) ⊆ A ∪ B := fun v hv => by
      have hv := mem_Icc.1 hv
      obtain ⟨G, hG, h | h⟩ := hC.exists_touch hv.1 (by omega)
      · exact mem_union_right _ (memB.2 ⟨G, hG, h.1⟩)
      · exact mem_union_left _ (memA.2 ⟨G, hG, h.1⟩)
    simpa using card_le_card this
  have h2 := card_union_add_card_inter A B
  -- members with an end of their own
  let SA := C.filter fun G => ∀ H ∈ C, mn H = mn G → H = G
  let SB := C.filter fun G => ∀ H ∈ C, mx H - 1 = mx G - 1 → H = G
  have h3 : 2 * A.card ≤ C.card + SA.card := two_mul_card_image_le C mn
  have h4 : 2 * B.card ≤ C.card + SB.card := two_mul_card_image_le C fun G => mx G - 1
  have h5 := card_union_add_card_inter SA SB
  have h6 : (SA ∪ SB).card ≤ C.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h7 : (SA ∩ SB).card ≤ L.card := card_le_card fun G hG => by
    obtain ⟨h, h'⟩ := mem_inter.1 hG
    obtain ⟨hGC, h⟩ := mem_filter.1 h
    have h' := (mem_filter.1 h').2
    exact mem_filter.2 ⟨hGC, fun H hH => fun h'' => h''.elim (h H hH) fun e => h' H hH (by omega)⟩
  -- owners
  let r₁ : Finset ℕ → ℕ → Prop := fun G p => First C G p ∧
    ∀ H ∈ C, Lonely C H → First C H p → mx G ≤ mx H
  let r₂ : Finset ℕ → ℕ → Prop := fun G q => Last C G q ∧
    ∀ H ∈ C, Lonely C H → Last C H q → mn H ≤ mn G
  have h8 : L.card ≤ (L.filter fun G => ∃ p ∈ A ∩ B, r₁ G p).card +
      (L.filter fun G => ∃ q ∈ A ∩ B, r₂ G q).card := by
    refine (card_le_card fun G hG => ?_).trans (card_union_le _ _)
    obtain ⟨hGC, hl⟩ := mem_filter.1 hG
    by_contra hno
    simp only [mem_union, mem_filter, hG, true_and, not_or, not_exists, not_and] at hno
    obtain ⟨p, hp⟩ := hC.exists_first hGC
    obtain ⟨q, hq⟩ := hC.exists_last hGC
    refine hC.owner hGC hl hp hq (fun h => ?_) fun h => ?_
    · have := hno.1 p (mem_inter.2 ⟨memA.2 h, memB.2 hp.2.1⟩)
      simp only [r₁, not_and, not_forall, not_le] at this
      obtain ⟨H, hH, hHl, hHp, hlt⟩ := this hp
      exact ⟨H, hH, hHl, hHp, hlt⟩
    · have := hno.2 q (mem_inter.2 ⟨memA.2 hq.2.1, memB.2 h⟩)
      simp only [r₂, not_and, not_forall, not_le] at this
      obtain ⟨H, hH, hHl, hHq, hlt⟩ := this hq
      exact ⟨H, hH, hHl, hHq, hlt⟩
  have h9 : (L.filter fun G => ∃ p ∈ A ∩ B, r₁ G p).card ≤ (A ∩ B).card := by
    refine card_le_card_of_forall_subsingleton r₁ (fun G hG => (mem_filter.1 hG).2) ?_
    rintro p - G ⟨hG, hGr⟩ H ⟨hH, hHr⟩
    obtain ⟨hGC, hGl⟩ := mem_filter.1 (mem_filter.1 hG).1
    obtain ⟨hHC, hHl⟩ := mem_filter.1 (mem_filter.1 hH).1
    exact hHl G hGC (.inr (le_antisymm (hGr.2 H hHC hHl hHr.1) (hHr.2 G hGC hGl hGr.1)))
  have h10 : (L.filter fun G => ∃ q ∈ A ∩ B, r₂ G q).card ≤ (A ∩ B).card := by
    refine card_le_card_of_forall_subsingleton r₂ (fun G hG => (mem_filter.1 hG).2) ?_
    rintro q - G ⟨hG, hGr⟩ H ⟨hH, hHr⟩
    obtain ⟨hGC, hGl⟩ := mem_filter.1 (mem_filter.1 hG).1
    obtain ⟨hHC, hHl⟩ := mem_filter.1 (mem_filter.1 hH).1
    exact hHl G hGC (.inl (le_antisymm (hHr.2 G hGC hGl hGr.1) (hGr.2 H hHC hHl hHr.1)))
  omega

/-- A maximal family with (P) on `{1, …, n}` has at least `(5 n + 1) / 3` members. -/
theorem IsMaximal.five_mul_le {F : Finset (Finset ℕ)} (hF : IsMaximal (Icc 1 n) F) :
    5 * n + 1 ≤ 3 * F.card := by
  have h1 := hF.card_add_le
  have h2 := hF.fam.two_mul_le_three_mul
  omega

/-- **`sat*(n, 2C₂) ≥ (5 n + 1) / 3`.** A `2C₂`-saturated family of subsets of an `n`-element set
has at least `(5 n + 1) / 3` members. -/
theorem Saturated.five_mul_card_le {α : Type*} [Fintype α] [DecidableEq α] {F : Finset (Finset α)}
    (hF : Saturated F) : 5 * Fintype.card α + 1 ≤ 3 * F.card := by
  obtain ⟨F', h, hcard⟩ := hF.exists_isMaximal_Icc
  exact hcard ▸ h.five_mul_le

end TwoChains
