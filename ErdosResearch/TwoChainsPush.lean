module
public import ErdosResearch.TwoChainsSystem

/-!
# Taking out any point of a system that is no least missing point

`IsSystem.erase` (`ErdosResearch.TwoChainsSystem`) takes out a point `t` under a condition on all
sets `X`, which is true for the points at the ends but not for all points inside. Here the condition
is not needed; the price is that some members are cut in two.

* `IsSystem.erase_push`: let `t` be the least missing point of no `W ∈ U`. Then the traces
  `W ∖ {t}`, `W ∈ U`, and the sets `T ∌ t` and `(T ∪ {a | a < t}) ∖ {t}` for `T ∋ t`, `T ∈ D`, form a
  system on `S ∖ {t}`.
* `card_erase_push_le`: only the members with both roles that contain `t` and miss a point below `t`
  can give two sets, all others give at most one.

The lower bound `|U ∪ D| ≥ |S| - 1` is **not proved here**. See `notes/two-chains-split.md`.
-/

@[expose] public section

namespace TwoChains

open Finset

variable {α : Type*} [LinearOrder α] {S T W X : Finset α} {U D : Finset (Finset α)} {t : α}

/-- What a lower set becomes when the point `t` is taken out: if it contains `t`, all points below
`t` are added. -/
def push (S : Finset α) (t : α) (T : Finset α) : Finset α :=
  if t ∈ T then T.erase t ∪ {a ∈ S | a < t} else T

/-- The lower sets after `t` is taken out. -/
def pushDn (S : Finset α) (D : Finset (Finset α)) (t : α) : Finset (Finset α) :=
  {X ∈ D.image (push S t) | ∃ a ∈ X, ∃ m ∈ S.erase t, m ∉ X ∧ m ≤ a}

theorem mem_pushDn : X ∈ pushDn S D t ↔ (∃ T ∈ D, push S t T = X) ∧ ¬ Low (S.erase t) X X := by
  rw [not_low_iff, pushDn, mem_filter, mem_image]

/-- **Any point that is no least missing point can be taken out.** If `t` is the least missing point
of no `W ∈ U`, the traces `W ∖ {t}` and the sets `T ∌ t`, `(T ∪ {a | a < t}) ∖ {t}` for `T ∋ t`, form
a system on `S ∖ {t}`. -/
theorem IsSystem.erase_push (h : IsSystem S U D) (ht : t ∈ S) (h2 : ∀ W ∈ U, ¬ Mex S W t) :
    IsSystem (S.erase t) (eraseUp S U t) (pushDn S D t) where
  up_sub X hX := by
    obtain ⟨⟨W, hW, rfl⟩, -⟩ := mem_eraseUp.1 hX
    exact erase_subset_erase _ (h.up_sub W hW)
  up_gap X hX := (mem_eraseUp.1 hX).2
  dn_sub X hX := by
    obtain ⟨⟨T, hT, rfl⟩, -⟩ := mem_pushDn.1 hX
    intro a ha
    unfold push at ha
    split_ifs at ha with htT
    · obtain ha | ha := mem_union.1 ha
      · exact erase_subset_erase _ (h.dn_sub T hT) ha
      · exact mem_erase.2 ⟨(mem_filter.1 ha).2.ne, (mem_filter.1 ha).1⟩
    · exact mem_erase.2 ⟨fun he => htT (he ▸ ha), h.dn_sub T hT ha⟩
  dn_gap X hX := (mem_pushDn.1 hX).2
  low T' hT' X hX hTX := by
    obtain ⟨⟨W, hW, rfl⟩, -⟩ := mem_eraseUp.1 hX
    obtain ⟨⟨T, hT, rfl⟩, -⟩ := mem_pushDn.1 hT'
    unfold push at hTX ⊢
    split_ifs at hTX ⊢ with htT
    · have hlt : ∀ a ∈ S, a < t → a ∈ W := fun a ha hat =>
        mem_of_mem_erase (hTX.1 (mem_union_right _ (mem_filter.2 ⟨ha, hat⟩)))
      have htW : t ∈ W := by
        by_contra hc
        exact h2 W hW ⟨ht, hc, hlt⟩
      have hTW : T ⊆ W := fun a ha => by
        by_cases he : a = t
        · exact he ▸ htW
        · exact mem_of_mem_erase (hTX.1 (mem_union_left _ (mem_erase.2 ⟨he, ha⟩)))
      obtain ⟨w, hw, hwT⟩ := exists_of_ssubset hTX
      have hl := h.low T hT W hW ((ssubset_iff_of_subset hTW).2 ⟨w, mem_of_mem_erase hw, fun h' =>
        hwT (mem_union_left _ (mem_erase.2 ⟨ne_of_mem_erase hw, h'⟩))⟩)
      intro a ha m hm hmW
      obtain ⟨hmt, hmS⟩ := mem_erase.1 hm
      have hmW' : m ∉ W := fun h' => hmW (mem_erase.2 ⟨hmt, h'⟩)
      obtain ha | ha := mem_union.1 ha
      · exact hl a (mem_of_mem_erase ha) m hmS hmW'
      · exact (mem_filter.1 ha).2.trans (hl t htT m hmS hmW')
    · have hl := h.low T hT W hW (hTX.trans_subset (erase_subset _ _))
      intro a ha m hm hmW
      obtain ⟨hmt, hmS⟩ := mem_erase.1 hm
      exact hl a ha m hmS fun h' => hmW (mem_erase.2 ⟨hmt, h'⟩)
  cover X hX hl := by
    obtain ⟨a, ha, m, hm, hmX, hma⟩ := not_low_iff.1 hl
    obtain ⟨hmt, hmS⟩ := mem_erase.1 hm
    have hXS : X ⊆ S := hX.trans (erase_subset _ _)
    have htX : t ∉ X := fun h' => notMem_erase _ _ (hX h')
    have fin_up : ∀ W ∈ U, X ⊆ W → (∃ b ∈ X, ∃ k ∈ S, k ≠ t ∧ k ∉ W ∧ k ≤ b) →
        ∃ V ∈ eraseUp S U t, X ⊆ V ∧ ¬ Low (S.erase t) X V := by
      rintro W hW hXW ⟨b, hb, k, hk, hkt, hkW, hkb⟩
      have h3 : X ⊆ W.erase t := fun c hc => mem_erase.2 ⟨fun he => htX (he ▸ hc), hXW hc⟩
      have h4 : k ∉ W.erase t := fun h' => hkW (mem_of_mem_erase h')
      exact ⟨_, mem_eraseUp.2 ⟨⟨W, hW, rfl⟩, not_low_iff.2 ⟨b, h3 hb, k, mem_erase.2 ⟨hkt, hk⟩, h4,
        hkb⟩⟩, h3, not_low_iff.2 ⟨b, hb, k, mem_erase.2 ⟨hkt, hk⟩, h4, hkb⟩⟩
    have fin_dn : ∀ T ∈ D, push S t T ⊆ X → (∃ b ∈ push S t T, ∃ k ∈ S, k ≠ t ∧ k ∉ X ∧ k ≤ b) →
        ∃ V ∈ pushDn S D t, V ⊆ X ∧ ¬ Low (S.erase t) V X := by
      rintro T hT hTX ⟨b, hb, k, hk, hkt, hkX, hkb⟩
      exact ⟨_, mem_pushDn.2 ⟨⟨T, hT, rfl⟩, not_low_iff.2 ⟨b, hb, k, mem_erase.2 ⟨hkt, hk⟩,
        fun h' => hkX (hTX h'), hkb⟩⟩, hTX, not_low_iff.2 ⟨b, hb, k, mem_erase.2 ⟨hkt, hk⟩, hkX, hkb⟩⟩
    by_cases hc : ∃ g ∈ S, g < t ∧ g ∉ X
    · obtain ⟨g, hg, hgt, hgX⟩ := hc
      obtain ⟨W, hW, hXW, hn⟩ | ⟨T, hT, hTX, hn⟩ :=
        h.cover X hXS (not_low_iff.2 ⟨a, ha, m, hmS, hmX, hma⟩)
      · obtain ⟨b, hb, k, hk, hkW, hkb⟩ := not_low_iff.1 hn
        refine .inl (fin_up W hW hXW ?_)
        by_cases hkt : k = t
        · subst hkt
          by_contra hcon
          push Not at hcon
          refine h2 W hW ⟨hk, hkW, fun e he hlt => ?_⟩
          by_contra heW
          exact (hcon b hb e he hlt.ne heW).not_ge (hlt.le.trans hkb)
        · exact ⟨b, hb, k, hk, hkt, hkW, hkb⟩
      · have htT : t ∉ T := fun h' => htX (hTX h')
        have hp : push S t T = T := ite_eq_right htT
        obtain ⟨b, hb, k, hk, hkX, hkb⟩ := not_low_iff.1 hn
        refine .inr (fin_dn T hT (hp.subset.trans hTX) ?_)
        rw [hp]
        by_cases hkt : k = t
        · exact ⟨b, hb, g, hg, hgt.ne, hgX, hgt.le.trans (hkt ▸ hkb)⟩
        · exact ⟨b, hb, k, hk, hkt, hkX, hkb⟩
    · push Not at hc
      have big : ∀ k ∈ S, k ∉ insert t X → t < k := fun k hk hkX => by
        by_contra hle
        obtain he | hlt := (not_lt.1 hle).eq_or_lt
        · exact hkX (he ▸ mem_insert_self _ _)
        · exact hkX (mem_insert_of_mem (hc k hk hlt))
      obtain ⟨W, hW, hXW, hn⟩ | ⟨T, hT, hTX, hn⟩ := h.cover (insert t X) (insert_subset ht hXS)
        (not_low_iff.2 ⟨a, mem_insert_of_mem ha, m, hmS,
          fun h' => (mem_insert.1 h').elim hmt hmX, hma⟩)
      · obtain ⟨b, hb, k, hk, hkW, hkb⟩ := not_low_iff.1 hn
        have h3 := big k hk fun h' => hkW (hXW h')
        exact .inl (fin_up W hW ((subset_insert _ _).trans hXW) ⟨b,
          (mem_insert.1 hb).resolve_left (h3.trans_le hkb).ne', k, hk, h3.ne', hkW, hkb⟩)
      · obtain ⟨b, hb, k, hk, hkX, hkb⟩ := not_low_iff.1 hn
        have h3 := big k hk hkX
        have hbt := (h3.trans_le hkb).ne'
        refine .inr (fin_dn T hT (fun e he => ?_) ⟨b, ?_, k, hk, h3.ne',
          fun h' => hkX (mem_insert_of_mem h'), hkb⟩)
        · unfold push at he
          split_ifs at he with htT
          · obtain he | he := mem_union.1 he
            · exact (mem_insert.1 (hTX (mem_of_mem_erase he))).resolve_left (ne_of_mem_erase he)
            · exact hc e (mem_filter.1 he).1 (mem_filter.1 he).2
          · exact (mem_insert.1 (hTX he)).resolve_left fun h' => htT (h' ▸ he)
        · unfold push
          split_ifs
          · exact mem_union_left _ (mem_erase.2 ⟨hbt, hb⟩)
          · exact hb

/-- Taking out `t` like this makes at most as many new sets as there are members with both roles that
contain `t` and miss a point below `t`. -/
theorem card_erase_push_le :
    (eraseUp S U t ∪ pushDn S D t).card ≤
      (U ∪ D).card + {G ∈ U ∩ D | t ∈ G ∧ ∃ a ∈ S, a < t ∧ a ∉ G}.card := by
  classical
  set E := {G ∈ U ∩ D | t ∈ G ∧ ∃ a ∈ S, a < t ∧ a ∉ G} with hE
  set f : Finset α → Finset α := fun G => if G ∈ U then G.erase t else push S t G with hf
  have hsub : eraseUp S U t ∪ pushDn S D t ⊆ (U ∪ D).image f ∪ E.image (push S t) := by
    intro X hX
    obtain hX | hX := mem_union.1 hX
    · obtain ⟨⟨W, hW, rfl⟩, -⟩ := mem_eraseUp.1 hX
      exact mem_union_left _ (mem_image.2 ⟨W, mem_union_left _ hW, ite_eq_left hW⟩)
    · obtain ⟨⟨T, hT, rfl⟩, -⟩ := mem_pushDn.1 hX
      by_cases hTU : T ∈ U
      · by_cases hTE : T ∈ E
        · exact mem_union_right _ (mem_image_of_mem _ hTE)
        · refine mem_union_left _ (mem_image.2 ⟨T, mem_union_right _ hT, ?_⟩)
          rw [hf]
          simp only [ite_eq_left hTU]
          unfold push
          split_ifs with htT
          · refine (union_eq_left.2 fun a ha => ?_).symm
            obtain ⟨haS, hat⟩ := mem_filter.1 ha
            by_contra hc
            exact hTE (mem_filter.2 ⟨mem_inter.2 ⟨hTU, hT⟩, htT, a, haS, hat, fun h' =>
              hc (mem_erase.2 ⟨hat.ne, h'⟩)⟩)
          · exact erase_eq_of_notMem htT
      · exact mem_union_left _ (mem_image.2 ⟨T, mem_union_right _ hT, ite_eq_right hTU⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
end TwoChains
