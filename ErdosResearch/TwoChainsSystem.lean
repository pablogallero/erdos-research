module
public import ErdosResearch.TwoChainsBound

/-!
# Systems: a self-contained form of the problem for `2C₂`, and the removal of a point

Notation as in `ErdosResearch.TwoChainsRemovable`. A *system* on `S` is a pair `(U, D)` of families
of subsets of `S`, none of them an initial segment, such that

* no member of `D` is linked to a member of `U` above it (property (P), only between `D` and `U`);
* every `X` that is not an initial segment is blocked: from above by a member of `U`, or from below
  by a member of `D`.

The core of a maximal family is a system with `U = D` (`IsMaximal.isSystem`), so a lower bound for
`|U ∪ D|` gives one for `sat*(n, 2C₂)`; `|U ∪ D| ≥ n - 1` would give `2 n`
(`IsMaximal.two_mul_le_of_bound`). **That bound is a conjecture; it is not proved here.**

Systems, unlike maximal families, are closed under the removal of the last point
(`IsSystem.erase_last`) and, except for one set, of the last but one (`IsSystem.erase_second`).
Both are cases of `IsSystem.erase`. The condition `h1` there cannot be left out: for a point inside
`S` the traces need not be a system. `IsSystem.card_lt_of_lost` says when a removal makes the
family smaller, and `IsSystem.erase_up` when a member is superfluous.

See `notes/two-chains-system.md`.
-/

@[expose] public section

namespace TwoChains

variable {α : Type*} [LinearOrder α] {S T V W X E J : Finset α} {F U D : Finset (Finset α)}
  {t z : α}

/-- A pair of families that blocks every set which is not an initial segment. -/
structure IsSystem (S : Finset α) (U D : Finset (Finset α)) : Prop where
  up_sub : ∀ W ∈ U, W ⊆ S
  up_gap : ∀ W ∈ U, ¬ Low S W W
  dn_sub : ∀ T ∈ D, T ⊆ S
  dn_gap : ∀ T ∈ D, ¬ Low S T T
  low : ∀ T ∈ D, ∀ W ∈ U, T ⊂ W → Low S T W
  cover : ∀ X ⊆ S, ¬ Low S X X →
    (∃ W ∈ U, X ⊆ W ∧ ¬ Low S X W) ∨ ∃ T ∈ D, T ⊆ X ∧ ¬ Low S T X

theorem not_low_iff : ¬ Low S T W ↔ ∃ a ∈ T, ∃ m ∈ S, m ∉ W ∧ m ≤ a := by
  simp [Low]

/-- The core of a maximal family is a system. -/
theorem IsMaximal.isSystem (hF : IsMaximal S F) : IsSystem S (core S F) (core S F) where
  up_sub W hW := hF.sub W (mem_core.1 hW).1
  up_gap W hW := (mem_core.1 hW).2
  dn_sub W hW := hF.sub W (mem_core.1 hW).1
  dn_gap W hW := (mem_core.1 hW).2
  low T hT W hW h := hF.low T (mem_core.1 hT).1 W (mem_core.1 hW).1 h
  cover X hX hl := by
    by_cases hXF : X ∈ F
    · exact .inl ⟨X, mem_core.2 ⟨hXF, hl⟩, subset_rfl, hl⟩
    · obtain ⟨G, hG, h | h⟩ := hF.cover X hX hXF
      · exact .inl ⟨G, mem_core.2 ⟨hG, h.not_low_right⟩, h.1.subset, h.2⟩
      · exact .inr ⟨G, mem_core.2 ⟨hG, h.not_low_left⟩, h.1.subset, h.2⟩

open scoped Classical in
/-- The upper family after the removal of `t` (only the sets `X` without `t` are looked at). -/
noncomputable def eraseUp (S : Finset α) (U : Finset (Finset α)) (t : α) : Finset (Finset α) :=
  (U.image fun W => W.erase t).filter fun W => ¬ Low (S.erase t) W W

open scoped Classical in
/-- The lower family after the removal of `t` (only the sets `X` without `t` are looked at). -/
noncomputable def eraseDn (S : Finset α) (D : Finset (Finset α)) (t : α) : Finset (Finset α) :=
  D.filter fun T => t ∉ T ∧ ¬ Low (S.erase t) T T

theorem mem_eraseUp :
    X ∈ eraseUp S U t ↔ (∃ W ∈ U, W.erase t = X) ∧ ¬ Low (S.erase t) X X := by
  simp [eraseUp]

theorem mem_eraseDn : X ∈ eraseDn S D t ↔ X ∈ D ∧ t ∉ X ∧ ¬ Low (S.erase t) X X := by
  simp [eraseDn]

/-- **Removal of a point.** The traces form a system on `S \ {t}` if every `X` without `t` that is
not an initial segment of `S \ {t}` misses a point below `t`, and no member of `U` has `t` as its
least missing point. -/
theorem IsSystem.erase (h : IsSystem S U D)
    (h1 : ∀ X ⊆ S.erase t, ¬ Low (S.erase t) X X → ∃ m ∈ S, m < t ∧ m ∉ X)
    (h2 : ∀ W ∈ U, ¬ Mex S W t) :
    IsSystem (S.erase t) (eraseUp S U t) (eraseDn S D t) where
  up_sub X hX := by
    obtain ⟨⟨W, hW, rfl⟩, -⟩ := mem_eraseUp.1 hX
    exact Finset.erase_subset_erase _ (h.up_sub W hW)
  up_gap X hX := (mem_eraseUp.1 hX).2
  dn_sub X hX := by
    obtain ⟨hD, ht, -⟩ := mem_eraseDn.1 hX
    exact Finset.subset_erase.2 ⟨h.dn_sub X hD, ht⟩
  dn_gap X hX := (mem_eraseDn.1 hX).2.2
  low T hT X hX hTX := by
    obtain ⟨⟨W, hW, rfl⟩, -⟩ := mem_eraseUp.1 hX
    have hl := h.low T (mem_eraseDn.1 hT).1 W hW (hTX.trans_subset (Finset.erase_subset _ _))
    intro a ha m hm hmW
    obtain ⟨hmt, hmS⟩ := Finset.mem_erase.1 hm
    exact hl a ha m hmS fun hmW' => hmW (Finset.mem_erase.2 ⟨hmt, hmW'⟩)
  cover X hX hl := by
    obtain ⟨hXS, htX⟩ := Finset.subset_erase.1 hX
    have hl' : ¬ Low S X X := by
      obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hl
      exact not_low_iff.2 ⟨a, ha, m, Finset.mem_of_mem_erase hm, hmX, hma⟩
    obtain ⟨W, hW, hXW, hn⟩ | ⟨T, hT, hTX, hn⟩ := h.cover X hXS hl'
    · left
      obtain ⟨a, ha, m, hm, hmW, hma⟩ := not_low_iff.1 hn
      obtain ⟨g, hg, hgt, hgW, hga⟩ : ∃ g ∈ S, g ≠ t ∧ g ∉ W ∧ g ≤ a := by
        by_cases hmt : m = t
        · subst hmt
          by_contra hcon
          push Not at hcon
          refine h2 W hW ⟨hm, hmW, fun g hg hlt => ?_⟩
          by_contra hgW
          exact (hcon g hg hlt.ne hgW).not_ge (hlt.le.trans hma)
        · exact ⟨m, hm, hmt, hmW, hma⟩
      have hXW' : X ⊆ W.erase t := Finset.subset_erase.2 ⟨hXW, htX⟩
      have hgap : ¬ Low (S.erase t) X (W.erase t) := not_low_iff.2 ⟨a, ha, g,
        Finset.mem_erase.2 ⟨hgt, hg⟩, fun hc => hgW (Finset.mem_of_mem_erase hc), hga⟩
      exact ⟨W.erase t, mem_eraseUp.2 ⟨⟨W, hW, rfl⟩, fun hc => hgap fun b hb => hc b (hXW' hb)⟩,
        hXW', hgap⟩
    · right
      obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hn
      obtain ⟨g, hg, hgt, hgX, hga⟩ : ∃ g ∈ S, g ≠ t ∧ g ∉ X ∧ g ≤ a := by
        by_cases hmt : m = t
        · obtain ⟨g, hg, hlt, hgX⟩ := h1 X hX hl
          exact ⟨g, hg, hlt.ne, hgX, hlt.le.trans (hmt ▸ hma)⟩
        · exact ⟨m, hm, hmt, hmX, hma⟩
      have hg' : g ∈ S.erase t := Finset.mem_erase.2 ⟨hgt, hg⟩
      exact ⟨T, mem_eraseDn.2 ⟨hT, fun hc => htX (hTX hc),
        not_low_iff.2 ⟨a, ha, g, hg', fun hc => hgX (hTX hc), hga⟩⟩, hTX,
        not_low_iff.2 ⟨a, ha, g, hg', hgX, hga⟩⟩

/-- The last point can always be removed. -/
theorem IsSystem.erase_last (h : IsSystem S U D) (ht : ∀ s ∈ S, s ≤ t) :
    IsSystem (S.erase t) (eraseUp S U t) (eraseDn S D t) := by
  refine h.erase (fun X _ hl => ?_) fun W hW hm => h.up_gap W hW ?_
  · obtain ⟨-, -, m, hm, hmX, -⟩ := not_low_iff.1 hl
    obtain ⟨hmt, hmS⟩ := Finset.mem_erase.1 hm
    exact ⟨m, hmS, (ht m hmS).lt_of_ne hmt, hmX⟩
  · refine hm.low_iff.2 fun a ha => (ht a (h.up_sub W hW ha)).lt_of_ne fun hc => hm.2.1 (hc ▸ ha)

/-- The last point but one can be removed, unless `S` without this point is a member of `U`. -/
theorem IsSystem.erase_second (h : IsSystem S U D) (hz : ∀ s ∈ S, s ≤ t ∨ s = z)
    (hU : S.erase t ∉ U) : IsSystem (S.erase t) (eraseUp S U t) (eraseDn S D t) := by
  refine h.erase (fun X hX hl => ?_) fun W hW hm => ?_
  · obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hl
    obtain ⟨hmt, hmS⟩ := Finset.mem_erase.1 hm
    obtain ⟨hat, haS⟩ := Finset.mem_erase.1 (hX ha)
    refine ⟨m, hmS, ?_, hmX⟩
    rcases hz m hmS with hmt' | rfl
    · exact hmt'.lt_of_ne hmt
    · rcases hz a haS with hat' | rfl
      · exact hma.trans_lt (hat'.lt_of_ne hat)
      · exact absurd ha hmX
  · refine hU ?_
    have : W = S.erase t := by
      refine Finset.Subset.antisymm (Finset.subset_erase.2 ⟨h.up_sub W hW, hm.2.1⟩) fun s hs => ?_
      obtain ⟨hst, hsS⟩ := Finset.mem_erase.1 hs
      by_contra hsW
      have hzs : s = z := (hz s hsS).resolve_left fun hle => hsW (hm.2.2 s hsS (hle.lt_of_ne hst))
      refine h.up_gap W hW (hm.low_iff.2 fun a ha => ?_)
      rcases hz a (h.up_sub W hW ha) with hat | rfl
      · exact hat.lt_of_ne fun hc => hm.2.1 (hc ▸ ha)
      · exact absurd (hzs ▸ ha) hsW
    exact this ▸ hW

/-- `E` still counts after the removal of `t`. -/
def Kept (S : Finset α) (U D : Finset (Finset α)) (t : α) (E : Finset α) : Prop :=
  (E ∈ U ∧ ¬ Low (S.erase t) (E.erase t) (E.erase t)) ∨ (E ∈ D ∧ t ∉ E ∧ ¬ Low (S.erase t) E E)

/-- **If the removal loses a member, there are fewer afterwards.** For instance `E ∈ D \ U` with
`t ∈ E`. So in a smallest system with `|U ∪ D| < |S| - 1` no removal loses a member. -/
theorem card_lt_of_lost (hE : E ∈ U ∪ D) (hlost : ¬ Kept S U D t E) :
    (eraseUp S U t ∪ eraseDn S D t).card < (U ∪ D).card := by
  classical
  have hsub : eraseUp S U t ∪ eraseDn S D t ⊆
      ((U ∪ D).filter fun G => Kept S U D t G).image fun W => W.erase t := by
    intro X hX
    rw [Finset.mem_image]
    rcases Finset.mem_union.1 hX with hX | hX
    · obtain ⟨⟨W, hW, rfl⟩, hl⟩ := mem_eraseUp.1 hX
      exact ⟨W, Finset.mem_filter.2 ⟨Finset.mem_union_left _ hW, .inl ⟨hW, hl⟩⟩, rfl⟩
    · obtain ⟨hD, ht, hl⟩ := mem_eraseDn.1 hX
      exact ⟨X, Finset.mem_filter.2 ⟨Finset.mem_union_right _ hD, .inr ⟨hD, ht, hl⟩⟩,
        Finset.erase_eq_of_notMem ht⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ < _ := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨E, hE, hlost⟩)

theorem card_lt_of_mem_dn (hE : E ∈ D) (hU : E ∉ U) (ht : t ∈ E) :
    (eraseUp S U t ∪ eraseDn S D t).card < (U ∪ D).card :=
  card_lt_of_lost (Finset.mem_union_right _ hE) fun h => h.elim (fun h => hU h.1) fun h => h.2.1 ht

/-- **A superfluous member.** `J` can be left out of `U` if another member `V ⊇ J` of `U` blocks
everything that `J` blocks from above. -/
theorem IsSystem.erase_up (h : IsSystem S U D) (hV : V ∈ U) (hVJ : V ≠ J) (hJV : J ⊆ V)
    (hb : ∀ X ⊆ J, ¬ Low S X J → ¬ Low S X V) : IsSystem S (U.erase J) D where
  up_sub W hW := h.up_sub W (Finset.mem_of_mem_erase hW)
  up_gap W hW := h.up_gap W (Finset.mem_of_mem_erase hW)
  dn_sub := h.dn_sub
  dn_gap := h.dn_gap
  low T hT W hW := h.low T hT W (Finset.mem_of_mem_erase hW)
  cover X hX hl := by
    refine (h.cover X hX hl).imp_left fun ⟨W, hW, hXW, hn⟩ => ?_
    by_cases hWJ : W = J
    · subst hWJ
      exact ⟨V, Finset.mem_erase.2 ⟨hVJ, hV⟩, hXW.trans hJV, hb X hXW hn⟩
    · exact ⟨W, Finset.mem_erase.2 ⟨hWJ, hW⟩, hXW, hn⟩

/-- The conjecture for `n` points. **Not proved.** -/
def SystemBound (n : ℕ) : Prop :=
  ∀ U D : Finset (Finset ℕ), IsSystem (Finset.Icc 1 n) U D → n ≤ (U ∪ D).card + 1

/-- The conjecture gives `2 n` for maximal families, hence `sat*(n, 2C₂) = 2 n`. -/
theorem IsMaximal.two_mul_le_of_bound {n : ℕ} {F : Finset (Finset ℕ)} (hn : SystemBound n)
    (hF : IsMaximal (Finset.Icc 1 n) F) : 2 * n ≤ F.card := by
  have h1 := hF.card_add_le
  have h2 := hn _ _ hF.isSystem
  rw [Finset.union_self] at h2
  omega

end TwoChains
