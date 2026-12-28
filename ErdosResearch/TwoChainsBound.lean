module
public import ErdosResearch.TwoChainsReduction
public import ErdosResearch.TwoChainsCut
public import ErdosResearch.TwoChainsEnds
public import Mathlib.Data.Fintype.Sort

/-!
# `sat*(n, 2C₂) ≥ (50 n + 14) / 33`

`Saturated.card_ge`: a `2C₂`-saturated family of subsets of an `n`-element set has at least
`(50 n + 14) / 33` members. The published lower bound is `(3 n + 1) / 2` (Martin and Veldt); the
upper bound is `2 n`.

* `Saturated.exists_order`: by `Saturated.exists_maxChain` there is a linear order of the ground set
  for which the family is maximal with (P).
* `IsMaximal.map`: such families can be moved along a strictly monotone map, here to `{1, …, n}`.
* `IsMaximal.card_ge`: the `n + 1` initial segments and the bound `IsMaximal.card_core_ge` for the
  other members.
-/

@[expose] public section

namespace TwoChains

variable {α β : Type*}

/-- For some linear order of the ground set, a `2C₂`-saturated family is maximal with (P). -/
theorem Saturated.exists_order [Fintype α] [DecidableEq α] {F : Finset (Finset α)}
    (hF : Saturated F) : ∃ _ : LinearOrder α, IsMaximal Finset.univ F := by
  classical
  obtain ⟨M, hM, -, hthr, hmax⟩ := hF.exists_maxChain
  have hins : ∀ X : Finset α, (∀ Z ∈ M, X ⊆ Z ∨ Z ⊆ X) → X ∈ M := fun X hX => by
    rw [hM.2 (hM.1.insert fun Z hZ _ => hX Z hZ) (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  let lo : LinearOrder α :=
    { le := fun x y => ∀ Z ∈ M, y ∈ Z → x ∈ Z
      le_refl := fun x Z _ h => h
      le_trans := fun x y z h1 h2 Z hZ h => h1 Z hZ (h2 Z hZ h)
      le_antisymm := fun x y hxy hyx => by
        by_contra hne
        have hX : insert x (Finset.univ.filter fun z => ∃ Z ∈ M, x ∉ Z ∧ z ∈ Z) ∈ M := by
          refine hins _ fun Z hZ => ?_
          by_cases hx : x ∈ Z
          · refine .inl fun z hz => ?_
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact hx
            obtain ⟨Z', hZ', hx', hz'⟩ := (Finset.mem_filter.1 hz).2
            exact (hM.1.total hZ hZ').elim (fun h => absurd (h hx) hx') fun h => h hz'
          · exact .inr fun z hz => Finset.mem_insert_of_mem
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, Z, hZ, hx, hz⟩)
        rcases Finset.mem_insert.1 (hyx _ hX (Finset.mem_insert_self _ _)) with h | h
        · exact hne h.symm
        · obtain ⟨Z, hZ, hx, hy⟩ := (Finset.mem_filter.1 h).2
          exact hx (hxy Z hZ hy)
      le_total := fun x y => by
        by_contra h
        push Not at h
        obtain ⟨⟨Z, hZ, hy, hx⟩, Z', hZ', hx', hy'⟩ := h
        exact (hM.1.total hZ hZ').elim (fun h => hy' (h hy)) fun h => hx (h hx')
      toDecidableLE := Classical.decRel _ }
  have hle : ∀ x y : α, x ≤ y ↔ ∀ Z ∈ M, y ∈ Z → x ∈ Z := fun x y => Iff.rfl
  -- (P) says that a set of the chain lies between
  have hlow : ∀ T W : Finset α, Low Finset.univ T W ↔ ∃ Z ∈ M, T ⊆ Z ∧ Z ⊆ W := by
    intro T W
    constructor
    · intro h
      refine ⟨Finset.univ.filter fun z => ∃ t ∈ T, z ≤ t, hins _ fun Z hZ => ?_,
        fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, le_rfl⟩, fun z hz => ?_⟩
      · by_cases hT : T ⊆ Z
        · refine .inl fun z hz => ?_
          obtain ⟨t, ht, hzt⟩ := (Finset.mem_filter.1 hz).2
          exact (hle _ _).1 hzt Z hZ (hT ht)
        · obtain ⟨t, ht, htZ⟩ := Finset.not_subset.1 hT
          refine .inr fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, t, ht, ?_⟩
          exact (le_total z t).resolve_right fun h' => htZ ((hle _ _).1 h' Z hZ hz)
      · obtain ⟨t, ht, hzt⟩ := (Finset.mem_filter.1 hz).2
        by_contra hzW
        exact (h t ht z (Finset.mem_univ _) hzW).not_ge hzt
    · rintro ⟨Z, hZ, h1, h2⟩ t ht m - hm
      exact not_le.1 fun h => hm (h2 ((hle _ _).1 h Z hZ (h1 ht)))
  refine ⟨lo, fun W _ => Finset.subset_univ W,
    fun T hT W hW h => (hlow T W).2 (hthr T hT W hW h), fun X _ hXF => ?_⟩
  by_contra hno
  push Not at hno
  refine hXF (hmax X fun T hT W hW h => ?_)
  rw [← hlow]
  by_contra hl
  rcases Finset.mem_insert.1 hT with hT' | hT' <;> rcases Finset.mem_insert.1 hW with hW' | hW'
  · exact h.ne (hT'.trans hW'.symm)
  · exact (hno W hW').1 ⟨hT' ▸ h, hT' ▸ hl⟩
  · exact (hno T hT').2 ⟨hW' ▸ h, hW' ▸ hl⟩
  · exact hl ((hlow T W).2 (hthr T hT' W hW' h))

/-- Maximal families move along a strictly monotone map. -/
theorem IsMaximal.map [LinearOrder α] [LinearOrder β] {S : Finset α} {F : Finset (Finset α)}
    (hF : IsMaximal S F) (φ : α ↪o β) :
    IsMaximal (S.map φ.toEmbedding) (F.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) := by
  have hlow : ∀ T W : Finset α, Low (S.map φ.toEmbedding) (T.map φ.toEmbedding)
      (W.map φ.toEmbedding) ↔ Low S T W := fun T W => by
    simp [Low]
  have hmem : ∀ {Y}, Y ∈ F.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding ↔
      ∃ G ∈ F, G.map φ.toEmbedding = Y := by simp [Finset.mem_map]
  refine ⟨fun W hW => ?_, fun T hT W hW h => ?_, fun X hX hXF => ?_⟩
  · obtain ⟨G, hG, rfl⟩ := hmem.1 hW
    exact Finset.map_subset_map.2 (hF.sub G hG)
  · obtain ⟨T, hT', rfl⟩ := hmem.1 hT
    obtain ⟨W, hW', rfl⟩ := hmem.1 hW
    exact (hlow T W).2 (hF.low T hT' W hW' (Finset.map_ssubset_map.1 h))
  · obtain ⟨Y, hY, rfl⟩ := Finset.subset_map_iff.1 hX
    obtain ⟨G, hG, h⟩ := hF.cover Y hY fun h => hXF (hmem.2 ⟨Y, h, rfl⟩)
    refine ⟨_, hmem.2 ⟨G, hG, rfl⟩, h.imp (fun h => ⟨Finset.map_ssubset_map.2 h.1, ?_⟩)
      fun h => ⟨Finset.map_ssubset_map.2 h.1, ?_⟩⟩
    · exact fun h' => h.2 ((hlow _ _).1 h')
    · exact fun h' => h.2 ((hlow _ _).1 h')

/-- The initial segments and the core. -/
theorem IsMaximal.card_add_le {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsMaximal (Finset.Icc 1 n) F) : n + 1 + (core (Finset.Icc 1 n) F).card ≤ F.card := by
  have hinj : Set.InjOn (fun k => Finset.Icc 1 k) (Finset.range (n + 1) : Set ℕ) :=
    fun j _ k _ h => by simpa using congrArg Finset.card h
  have hl : ∀ k, Low (Finset.Icc 1 n) (Finset.Icc 1 k) (Finset.Icc 1 k) := fun k t ht m hm hmk => by
    simp only [Finset.mem_Icc] at ht hm hmk
    omega
  have hd : Disjoint ((Finset.range (n + 1)).image fun k => Finset.Icc 1 k)
      (core (Finset.Icc 1 n) F) := by
    rw [Finset.disjoint_left]
    intro X h1 h2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
    exact (mem_core.1 h2).2 (hl k)
  have hsub : ((Finset.range (n + 1)).image fun k => Finset.Icc 1 k) ∪
      core (Finset.Icc 1 n) F ⊆ F := by
    refine Finset.union_subset (fun X hX => ?_) (Finset.filter_subset _ _)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
    refine hF.mem_of_low (Finset.Icc_subset_Icc_right ?_) (hl k)
    have := Finset.mem_range.1 hk
    omega
  have := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj, Finset.card_range] at this

/-- A maximal family with (P) on `{1, …, n}` has at least `(50 n + 14) / 33` members. -/
theorem IsMaximal.card_ge {n : ℕ} {F : Finset (Finset ℕ)} (hF : IsMaximal (Finset.Icc 1 n) F) :
    50 * n + 14 ≤ 33 * F.card := by
  have h1 := hF.card_add_le
  have h2 := hF.card_core_ge
  omega

/-- A `2C₂`-saturated family has as many members as some maximal family with (P) on `{1, …, n}`. -/
theorem Saturated.exists_isMaximal_Icc [Fintype α] [DecidableEq α] {F : Finset (Finset α)}
    (hF : Saturated F) :
    ∃ F' : Finset (Finset ℕ), IsMaximal (Finset.Icc 1 (Fintype.card α)) F' ∧ F'.card = F.card := by
  obtain ⟨lo, h⟩ := hF.exists_order
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let φ : α ↪o ℕ := OrderEmbedding.ofStrictMono (fun x => (e x : ℕ) + 1) fun x y hxy => by
    have := e.strictMono hxy
    simpa using this
  have hS : (Finset.univ : Finset α).map φ.toEmbedding = Finset.Icc 1 (Fintype.card α) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      have := (e x).2
      change 1 ≤ (e x : ℕ) + 1 ∧ (e x : ℕ) + 1 ≤ _
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨e.symm ⟨k - 1, by omega⟩, ?_⟩
      change ((e (e.symm ⟨k - 1, _⟩) : Fin _) : ℕ) + 1 = k
      rw [OrderIso.apply_symm_apply]
      simp only
      omega
  have h' := h.map φ
  rw [hS] at h'
  exact ⟨_, h', by simp⟩

/-- **`sat*(n, 2C₂) ≥ (50 n + 14) / 33`.** A `2C₂`-saturated family of subsets of an `n`-element set
has at least `(50 n + 14) / 33` members. (Improved in `TwoChainsMixed.lean`.) -/
theorem Saturated.card_ge [Fintype α] [DecidableEq α] {F : Finset (Finset α)} (hF : Saturated F) :
    50 * Fintype.card α + 14 ≤ 33 * F.card := by
  obtain ⟨F', h, hcard⟩ := hF.exists_isMaximal_Icc
  exact hcard ▸ h.card_ge

end TwoChains
