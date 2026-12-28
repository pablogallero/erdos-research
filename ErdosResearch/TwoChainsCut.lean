module
public import ErdosResearch.TwoChainsRemovable

/-!
# Maximal families for the `2C₂` problem: cutting the ground set in two

Notation as in `ErdosResearch.TwoChainsRemovable`. Cut `S` after a point `c` into
`S₁ = {x ≤ c}` and `S₂ = {x > c}`. A member of the core *crosses* the cut if it misses a point of
`S₁` and contains a point of `S₂`. The members that do not cross lie in `S₁` or contain `S₁`.

* `card_le_of_cut`: if every maximal family on at least two points has a cut and two maximal
  families, on `S₁` and on `S₂`, whose cores have together fewer members than the core of the
  family, then every maximal family on `S` has at least `|S| - 1` members in its core.
* `IsMaximal.exists_crossing`: some member crosses.
* `IsMaximal.exists_cut_of_unique`: if exactly one member crosses, then the members inside `S₁` and
  the members that contain `S₁` already form two maximal families, so this cut is as wanted.
* `IsMaximal.exists_aboveCut`: for every cut the members that contain `S₁`, restricted to `S₂`, are
  part of a maximal family on `S₂`; each further member contains the part above the cut of its own
  crossing member.
* `IsMaximal.exists_belowCut`: the members inside `S₁` are part of a maximal family on `S₁`; each
  further member lies inside its own crossing member.
* `card_core_cut_le`: the count for a cut and any added sets.
* `IsMaximal.exists_two_meetsTwo`: for a partition of `S` in at least three classes, at least two
  members have their least missing point and a later point in different classes.
* `IsMaximal.card_le_of_common_cut`: if every member of the core crosses one cut, the core has at
  least `|S| - 1` members. No induction and no condition on `|S|`.

That every maximal family has a cut as in `card_le_of_cut` is a conjecture, see
`notes/two-chains-cut.md`. It is **not** proved here.
-/

@[expose] public section

namespace TwoChains

variable {α : Type*} [LinearOrder α] {S T W X Y G : Finset α} {F : Finset (Finset α)} {c x : α}

/-- `G` misses a point `≤ c` of `S` and contains a point `> c`. -/
def Crosses (S : Finset α) (c : α) (G : Finset α) : Prop :=
  (∃ m ∈ S, m ∉ G ∧ m ≤ c) ∧ ∃ t ∈ G, c < t

theorem Crosses.not_low (h : Crosses S c G) : ¬ Low S G G := by
  obtain ⟨⟨m, hm, hmG, hmc⟩, t, ht, hct⟩ := h
  exact fun hl => (hl t ht m hm hmG).not_ge (hmc.trans hct.le)

/-- An initial segment is a member of every maximal family. -/
theorem IsMaximal.mem_of_low (hF : IsMaximal S F) (hX : X ⊆ S) (hl : Low S X X) : X ∈ F := by
  by_contra h
  obtain ⟨G, -, h | h⟩ := hF.cover X hX h
  · exact h.not_low_left hl
  · exact h.not_low_right hl

/-- **A cut with a gain in every maximal family gives the bound.** -/
theorem card_le_of_cut
    (h : ∀ (S : Finset α) (F : Finset (Finset α)), IsMaximal S F → 2 ≤ S.card →
      ∃ c ∈ S, (∃ d ∈ S, c < d) ∧ ∃ F₁ F₂, IsMaximal (S.filter (· ≤ c)) F₁ ∧
        IsMaximal (S.filter (c < ·)) F₂ ∧
        (core (S.filter (· ≤ c)) F₁).card + (core (S.filter (c < ·)) F₂).card + 1 ≤
          (core S F).card)
    (hF : IsMaximal S F) : S.card ≤ (core S F).card + 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S F with
  | _ n ih =>
    subst hn
    rcases Nat.lt_or_ge S.card 2 with h2 | h2
    · omega
    obtain ⟨c, hc, ⟨d, hd, hcd⟩, F₁, F₂, h₁, h₂, hle⟩ := h S F hF h2
    have hsum : (S.filter (· ≤ c)).card + (S.filter (c < ·)).card = S.card := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ c)
      simpa only [not_le] using this
    have hp₁ : 0 < (S.filter (· ≤ c)).card :=
      Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, le_rfl⟩⟩
    have hp₂ : 0 < (S.filter (c < ·)).card :=
      Finset.card_pos.2 ⟨d, Finset.mem_filter.2 ⟨hd, hcd⟩⟩
    have i₁ := ih _ (by omega) h₁ rfl
    have i₂ := ih _ (by omega) h₂ rfl
    omega

/-- Greedy choice, smallest sets first. -/
theorem exists_greedy_min (r : Finset α → Finset α → Prop) (hr : ∀ a b, r a b → r b a)
    (P : Finset (Finset α)) : ∃ T ⊆ P, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ r a b) ∧
      ∀ a ∈ P, a ∉ T → ∃ b ∈ T, r a b ∧ b.card ≤ a.card := by
  classical
  induction P using Finset.induction_on_max_value (fun Q : Finset α => Q.card) with
  | empty => exact ⟨∅, by simp⟩
  | insert a P ha hmax ih =>
    obtain ⟨T, hTP, hT, hdom⟩ := ih
    by_cases h : ∃ b ∈ T, r a b
    · obtain ⟨b, hb, hab⟩ := h
      refine ⟨T, hTP.trans (Finset.subset_insert _ _), hT, fun c hc hcT => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ⟨b, hb, hab, hmax b (hTP hb)⟩
      · exact hdom c hc hcT
    · push Not at h
      refine ⟨insert a T, Finset.insert_subset_insert _ hTP, fun b hb c hc hbc => ?_,
        fun c hc hcT => ?_⟩
      · rcases Finset.mem_insert.1 hb with rfl | hb' <;> rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact absurd rfl hbc
        · exact h c hc'
        · exact fun hr' => h b hb' (hr _ _ hr')
        · exact hT b hb' c hc' hbc
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact absurd (Finset.mem_insert_self _ _) hcT
        · obtain ⟨b, hb, h1, h2⟩ := hdom c hc fun h' => hcT (Finset.mem_insert_of_mem h')
          exact ⟨b, Finset.mem_insert_of_mem hb, h1, h2⟩

/-- **The tight set.** If `d` is the point after `c`, the set of the points before `c` and of `d` is
linked to nothing but crossing members. So some member crosses. -/
theorem IsMaximal.exists_crossing (hF : IsMaximal S F) (hc : c ∈ S) (hd : ∃ d ∈ S, c < d) :
    ∃ G ∈ F, Crosses S c G := by
  classical
  have hne : (S.filter (c < ·)).Nonempty := by
    obtain ⟨d, hd, hcd⟩ := hd
    exact ⟨d, Finset.mem_filter.2 ⟨hd, hcd⟩⟩
  set d := (S.filter (c < ·)).min' hne with hd'
  obtain ⟨hdS, hcd⟩ := Finset.mem_filter.1 ((S.filter (c < ·)).min'_mem hne)
  rw [← hd'] at hdS hcd
  have hmin : ∀ y ∈ S, c < y → d ≤ y := fun y hy hcy =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, hcy⟩)
  by_contra hno
  push Not at hno
  let X := insert d (S.filter (· < c))
  have hXS : X ⊆ S := Finset.insert_subset hdS (Finset.filter_subset _ _)
  have hcX : c ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_filter, lt_irrefl, and_false, or_false]
    exact hcd.ne
  have hXc : Crosses S c X := ⟨⟨c, hc, hcX, le_rfl⟩, d, Finset.mem_insert_self _ _, hcd⟩
  obtain ⟨G, hG, h | h⟩ := hF.cover X hXS fun h => hno X h hXc
  · -- `X ⊂ G`
    obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨t, ht, m, hm, hmG, htm⟩ := hl
    have hmc : c ≤ m := not_lt.1 fun hlt =>
      hmG (hs.subset (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hm, hlt⟩)))
    have hdG : d ∈ G := hs.subset (Finset.mem_insert_self _ _)
    refine hno G hG ⟨⟨m, hm, hmG, not_lt.1 fun hcm => ?_⟩, d, hdG, hcd⟩
    have hdm := lt_of_le_of_ne (hmin m hm hcm) fun h => hmG (h ▸ hdG)
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact htm hdm
    · exact htm ((Finset.mem_filter.1 ht).2.trans hcm)
  · -- `G ⊂ X`
    obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨t, ht, m, hm, hmX, htm⟩ := hl
    have hmc : c ≤ m := not_lt.1 fun hlt =>
      hmX (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hm, hlt⟩))
    rcases Finset.mem_insert.1 (hs.subset ht) with rfl | ht'
    · exact hno G hG ⟨⟨c, hc, fun h => hcX (hs.subset h), le_rfl⟩, _, ht, hcd⟩
    · exact htm ((Finset.mem_filter.1 ht').2.trans_le hmc)

theorem low_of_filter {p : α → Prop} [DecidablePred p] (h : Low S T W) : Low (S.filter p) T W :=
  fun t ht m hm => h t ht m (Finset.mem_filter.1 hm).1

/-- The restrictions to `S₂` of the members that contain `S₁`. -/
def aboveCut [DecidableEq (Finset α)] (S : Finset α) (F : Finset (Finset α)) (c : α) :
    Finset (Finset α) :=
  (F.filter fun T => S.filter (· ≤ c) ⊆ T).image fun T => T.filter (c < ·)

/-- The members inside `S₁`. -/
def belowCut (S : Finset α) (F : Finset (Finset α)) (c : α) : Finset (Finset α) :=
  F.filter fun T => T ⊆ S.filter (· ≤ c)

/-- If exactly one member crosses, its part above the cut is an initial segment. -/
theorem IsMaximal.above_of_unique (hF : IsMaximal S F) (hc : c ∈ S) (hG : G ∈ F)
    (hGc : Crosses S c G) (huniq : ∀ W ∈ F, Crosses S c W → W = G) {t m : α} (ht : t ∈ G)
    (hct : c < t) (hm : m ∈ S) (hcm : c < m) (hmt : m < t) : m ∈ G := by
  classical
  by_contra hmG
  -- everything up to `m`, without `c`
  let X := (S.filter (· ≤ m)).erase c
  have hXS : X ⊆ S := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have memX : ∀ {y}, y ∈ X ↔ y ≠ c ∧ y ∈ S ∧ y ≤ m := by simp [X]
  have hmX : m ∈ X := memX.2 ⟨hcm.ne', hm, le_rfl⟩
  have hcX : c ∉ X := fun h => (memX.1 h).1 rfl
  have hXc : Crosses S c X := ⟨⟨c, hc, hcX, le_rfl⟩, m, hmX, hcm⟩
  obtain ⟨W, hW, h | h⟩ := hF.cover X hXS fun h => hmG (huniq X h hXc ▸ hmX)
  · obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨u, hu, k, hk, hkW, huk⟩ := hl
    have hku : k ≤ u := not_lt.1 huk
    have hkc : k = c := by
      by_contra hne
      exact hkW (hs.subset (memX.2 ⟨hne, hk, hku.trans (memX.1 hu).2.2⟩))
    subst hkc
    exact hmG (huniq W hW ⟨⟨k, hk, hkW, le_rfl⟩, m, hs.subset hmX, hcm⟩ ▸ hs.subset hmX)
  · obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨u, hu, k, hk, hkX, huk⟩ := hl
    have hku : k ≤ u := not_lt.1 huk
    have hkc : k = c := by
      by_contra hne
      exact hkX (memX.2 ⟨hne, hk, hku.trans (memX.1 (hs.subset hu)).2.2⟩)
    subst hkc
    have hu' : k < u := lt_of_le_of_ne hku fun h => hkX (h ▸ hs.subset hu)
    have := huniq W hW ⟨⟨k, hk, fun h => hkX (hs.subset h), le_rfl⟩, u, hu, hu'⟩
    subst this
    exact (memX.1 (hs.subset ht)).2.2.not_gt hmt

/-- If exactly one member crosses, its part below the cut is an initial segment. -/
theorem IsMaximal.below_of_unique (hF : IsMaximal S F) (hd : ∃ d ∈ S, c < d) (hG : G ∈ F)
    (huniq : ∀ W ∈ F, Crosses S c W → W = G) {t m : α} (ht : t ∈ G)
    (hct : t ≤ c) (hm : m ∈ S) (hmt : m < t) : m ∈ G := by
  classical
  by_contra hmG
  have hne : (S.filter (c < ·)).Nonempty := by
    obtain ⟨d, hd, hcd⟩ := hd
    exact ⟨d, Finset.mem_filter.2 ⟨hd, hcd⟩⟩
  obtain ⟨d, hdS, hcd, hmin⟩ : ∃ d ∈ S, c < d ∧ ∀ y ∈ S, c < y → d ≤ y := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((S.filter (c < ·)).min'_mem hne)
    exact ⟨_, h1, h2, fun y hy hcy => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, hcy⟩)⟩
  have htS : t ∈ S := hF.sub G hG ht
  -- the points before `t`, and the first point above the cut
  let X := insert d (S.filter (· < t))
  have memX : ∀ {y}, y ∈ X ↔ y = d ∨ y ∈ S ∧ y < t := by simp [X]
  have hXS : X ⊆ S := Finset.insert_subset hdS (Finset.filter_subset _ _)
  have htX : t ∉ X := fun h => (memX.1 h).elim (fun h => (h ▸ hct).not_gt hcd) fun h => h.2.false
  have hdX : d ∈ X := Finset.mem_insert_self _ _
  have hXc : Crosses S c X := ⟨⟨t, htS, htX, hct⟩, d, hdX, hcd⟩
  obtain ⟨W, hW, h | h⟩ := hF.cover X hXS fun h => htX (huniq X h hXc ▸ ht)
  · obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨u, hu, k, hk, hkW, huk⟩ := hl
    have hku : k ≤ u := not_lt.1 huk
    have hdW : d ∈ W := hs.subset hdX
    have hkt : t ≤ k := not_lt.1 fun h => hkW (hs.subset (memX.2 (.inr ⟨hk, h⟩)))
    have hud : u = d := (memX.1 hu).elim id fun h => absurd (h.2.trans_le hkt) hku.not_gt
    subst hud
    have hkc : k ≤ c := not_lt.1 fun h => hkW (le_antisymm hku (hmin k hk h) ▸ hdW)
    have := huniq W hW ⟨⟨k, hk, hkW, hkc⟩, u, hdW, hcd⟩
    subst this
    exact hmG (hs.subset (memX.2 (.inr ⟨hm, hmt⟩)))
  · obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨u, hu, k, hk, hkX, huk⟩ := hl
    have hku : k ≤ u := not_lt.1 huk
    have hkt : t ≤ k := not_lt.1 fun h => hkX (memX.2 (.inr ⟨hk, h⟩))
    have hud : u = d := (memX.1 (hs.subset hu)).elim id fun h =>
      absurd (h.2.trans_le hkt) hku.not_gt
    subst hud
    have := huniq W hW ⟨⟨t, htS, fun h => htX (hs.subset h), hct⟩, u, hu, hcd⟩
    subst this
    exact htX (hs.subset ht)

/-- **One crossing member.** If exactly one member crosses the cut, the other members form maximal
families on both sides. So the cores of these two families have together one member less. -/
theorem IsMaximal.exists_cut_of_unique (hF : IsMaximal S F) (hc : c ∈ S) (hd : ∃ d ∈ S, c < d)
    (huniq : ∀ V ∈ F, ∀ W ∈ F, Crosses S c V → Crosses S c W → V = W) :
    ∃ F₁ F₂, IsMaximal (S.filter (· ≤ c)) F₁ ∧ IsMaximal (S.filter (c < ·)) F₂ ∧
      (core (S.filter (· ≤ c)) F₁).card + (core (S.filter (c < ·)) F₂).card + 1 ≤
        (core S F).card := by
  classical
  obtain ⟨G, hG, hGc⟩ := hF.exists_crossing hc hd
  have hu : ∀ W ∈ F, Crosses S c W → W = G := fun W hW hWc => huniq W hW G hG hWc hGc
  set S₁ := S.filter (· ≤ c) with hS₁
  set S₂ := S.filter (c < ·) with hS₂
  have m1 : ∀ {y}, y ∈ S₁ ↔ y ∈ S ∧ y ≤ c := by simp [hS₁]
  have m2 : ∀ {y}, y ∈ S₂ ↔ y ∈ S ∧ c < y := by simp [hS₂]
  have hA : ∀ {Y}, Y ∈ aboveCut S F c ↔ ∃ T ∈ F, S₁ ⊆ T ∧ T.filter (c < ·) = Y := by
    simp [aboveCut, and_assoc, hS₁]
  have hB : ∀ {Y}, Y ∈ belowCut S F c ↔ Y ∈ F ∧ Y ⊆ S₁ := by simp [belowCut, hS₁]
  -- a member that contains `S₁` is `S₁` together with its part above the cut
  have hrec : ∀ {T}, T ∈ F → S₁ ⊆ T → S₁ ∪ T.filter (c < ·) = T := fun {T} hT hs => by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim (fun h => hs h) And.left, fun h => ?_⟩
    rcases le_or_gt y c with hy | hy
    · exact .inl (m1.2 ⟨hF.sub T hT h, hy⟩)
    · exact .inr ⟨h, hy⟩
  have hncross : ∀ {T}, T ∈ F → ¬ Crosses S c T → T ⊆ S₁ ∨ S₁ ⊆ T := fun {T} hT h => by
    by_contra hno
    push Not at hno
    obtain ⟨t, ht, ht1⟩ := Finset.not_subset.1 hno.1
    obtain ⟨m, hm, hmT⟩ := Finset.not_subset.1 hno.2
    exact h ⟨⟨m, (m1.1 hm).1, hmT, (m1.1 hm).2⟩, t, ht, not_le.1 fun h =>
      ht1 (m1.2 ⟨hF.sub T hT ht, h⟩)⟩
  refine ⟨belowCut S F c, aboveCut S F c, ⟨fun W hW => (hB.1 hW).2, fun T hT W hW hTW => ?_,
    fun X hX hXF => ?_⟩, ⟨fun W hW => ?_, fun T hTA W hWA hTW => ?_, fun X hX hXF => ?_⟩, ?_⟩
  · exact low_of_filter (hF.low T (hB.1 hT).1 W (hB.1 hW).1 hTW)
  · -- the sets inside `S₁`
    have hXS : X ⊆ S := hX.trans (Finset.filter_subset _ _)
    obtain ⟨W, hW, h | h⟩ := hF.cover X hXS fun h => hXF (hB.2 ⟨h, hX⟩)
    · obtain ⟨hs, hl⟩ := h
      simp only [Low, not_forall] at hl
      obtain ⟨t, ht, m, hm, hmW, htm⟩ := hl
      have hmt : m ≤ t := not_lt.1 htm
      have htc := (m1.1 (hX ht)).2
      by_cases hWs : W ⊆ S₁
      · exact ⟨W, hB.2 ⟨hW, hWs⟩, .inl ⟨hs, fun hl =>
          htm (hl t ht m (m1.2 ⟨hm, hmt.trans htc⟩) hmW)⟩⟩
      · obtain ⟨u, huW, hu1⟩ := Finset.not_subset.1 hWs
        have hcu : c < u := not_le.1 fun h => hu1 (m1.2 ⟨hF.sub W hW huW, h⟩)
        have := hu W hW ⟨⟨m, hm, hmW, hmt.trans htc⟩, u, huW, hcu⟩
        subst this
        exact absurd (hF.below_of_unique hd hW hu (hs.subset ht) htc hm
          (lt_of_le_of_ne hmt fun h => hmW (h ▸ hs.subset ht))) hmW
    · refine ⟨W, hB.2 ⟨hW, h.1.subset.trans hX⟩, .inr ⟨h.1, fun hl => h.2 fun t ht m hm hmX => ?_⟩⟩
      rcases le_or_gt m c with hmc | hmc
      · exact hl t ht m (m1.2 ⟨hm, hmc⟩) hmX
      · exact (m1.1 (hX (h.1.subset ht))).2.trans_lt hmc
  · obtain ⟨T, hT, -, rfl⟩ := hA.1 hW
    exact Finset.filter_subset_filter _ (hF.sub T hT)
  · obtain ⟨T, hT, hsT, rfl⟩ := hA.1 hTA
    obtain ⟨W, hW, hsW, rfl⟩ := hA.1 hWA
    have hTW' : T ⊂ W := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => hTW.ne (by rw [h])⟩
      rw [← hrec hT hsT, ← hrec hW hsW]
      exact Finset.union_subset_union_right hTW.subset
    intro t ht m hm hmW
    exact hF.low T hT W hW hTW' t (Finset.mem_filter.1 ht).1 m (m2.1 hm).1 fun h =>
      hmW (Finset.mem_filter.2 ⟨h, (m2.1 hm).2⟩)
  · -- the sets inside `S₂`
    have hX2 : ∀ {y}, y ∈ X → y ∈ S ∧ c < y := fun h => m2.1 (hX h)
    have hfil : (S₁ ∪ X).filter (c < ·) = X := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun h => h.1.elim (fun h' => absurd h.2 (m1.1 h').2.not_gt) id,
        fun h => ⟨.inr h, (hX2 h).2⟩⟩
    obtain ⟨W, hW, h | h⟩ := hF.cover (S₁ ∪ X)
      (Finset.union_subset (Finset.filter_subset _ _) (hX.trans (Finset.filter_subset _ _)))
      fun h => hXF (hA.2 ⟨_, h, Finset.subset_union_left, hfil⟩)
    · obtain ⟨hs, hl⟩ := h
      have hsW : S₁ ⊆ W := Finset.subset_union_left.trans hs.subset
      refine ⟨_, hA.2 ⟨W, hW, hsW, rfl⟩, .inl ⟨?_, fun hl' => hl fun t ht m hm hmW => ?_⟩⟩
      · refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => Finset.mem_filter.2
          ⟨hs.subset (Finset.mem_union_right _ hy), (hX2 hy).2⟩, fun h => hs.ne ?_⟩
        rw [h, hrec hW hsW]
      · have hcm : c < m := not_le.1 fun h => hmW (hsW (m1.2 ⟨hm, h⟩))
        rcases Finset.mem_union.1 ht with ht | ht
        · exact (m1.1 ht).2.trans_lt hcm
        · exact hl' t ht m (m2.2 ⟨hm, hcm⟩) fun h => hmW (Finset.mem_filter.1 h).1
    · obtain ⟨hs, hl⟩ := h
      have hl0 := hl
      simp only [Low, not_forall] at hl0
      obtain ⟨t, ht, m, hm, hmX, htm⟩ := hl0
      have hmt : m ≤ t := not_lt.1 htm
      have hcm : c < m := not_le.1 fun h => hmX (Finset.mem_union_left _ (m1.2 ⟨hm, h⟩))
      by_cases hsW : S₁ ⊆ W
      · refine ⟨_, hA.2 ⟨W, hW, hsW, rfl⟩, .inr ⟨?_, fun hl' => htm (hl' t (Finset.mem_filter.2
          ⟨ht, hcm.trans_le hmt⟩) m (m2.2 ⟨hm, hcm⟩) fun h => hmX (Finset.mem_union_right _ h))⟩⟩
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun h => hs.ne ?_⟩
        · obtain ⟨hy, hcy⟩ := Finset.mem_filter.1 hy
          exact (Finset.mem_union.1 (hs.subset hy)).resolve_left fun h => (m1.1 h).2.not_gt hcy
        · rw [← h, hrec hW hsW]
      · obtain ⟨k, hk, hkW⟩ := Finset.not_subset.1 hsW
        have := hu W hW ⟨⟨k, (m1.1 hk).1, hkW, (m1.1 hk).2⟩, t, ht, hcm.trans_le hmt⟩
        subst this
        exact absurd (Finset.mem_of_subset hs.subset (hF.above_of_unique hc hW hGc hu ht
          (hcm.trans_le hmt) hm hcm (lt_of_le_of_ne hmt fun h => hmX (h ▸ hs.subset ht)))) hmX
  · -- counting
    have h1 : core S₁ (belowCut S F c) ⊆ (core S F).filter (· ⊆ S₁) := fun W hW => by
      obtain ⟨hW, hl⟩ := mem_core.1 hW
      obtain ⟨hWF, hWs⟩ := hB.1 hW
      exact Finset.mem_filter.2 ⟨mem_core.2 ⟨hWF, fun h => hl (low_of_filter h)⟩, hWs⟩
    have h2 : core S₂ (aboveCut S F c) ⊆
        ((core S F).filter fun T => S₁ ⊆ T).image fun T => T.filter (c < ·) := fun W hW => by
      obtain ⟨hW, hl⟩ := mem_core.1 hW
      obtain ⟨T, hT, hsT, rfl⟩ := hA.1 hW
      refine Finset.mem_image.2 ⟨T, Finset.mem_filter.2 ⟨mem_core.2 ⟨hT, fun h => hl
        fun t ht m hm hmT => ?_⟩, hsT⟩, rfl⟩
      exact h t (Finset.mem_filter.1 ht).1 m (m2.1 hm).1 fun h =>
        hmT (Finset.mem_filter.2 ⟨h, (m2.1 hm).2⟩)
    have hdisj : Disjoint ((core S F).filter (· ⊆ S₁)) ((core S F).filter fun T => S₁ ⊆ T) := by
      refine Finset.disjoint_left.2 fun T h h' => ?_
      obtain ⟨hT, hs⟩ := Finset.mem_filter.1 h
      have : T = S₁ := hs.antisymm (Finset.mem_filter.1 h').2
      subst this
      refine (mem_core.1 hT).2 fun t ht m hm hmT => ?_
      exact (m1.1 ht).2.trans_lt (not_le.1 fun h => hmT (m1.2 ⟨hm, h⟩))
    have hGn : G ∉ (core S F).filter (· ⊆ S₁) ∪ (core S F).filter fun T => S₁ ⊆ T := by
      obtain ⟨⟨m, hm, hmG, hmc⟩, t, ht, hct⟩ := hGc
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
      exact ⟨fun _ h => (m1.1 (h ht)).2.not_gt hct, fun _ h => hmG (h (m1.2 ⟨hm, hmc⟩))⟩
    have h3 : insert G ((core S F).filter (· ⊆ S₁) ∪ (core S F).filter fun T => S₁ ⊆ T) ⊆
        core S F := Finset.insert_subset (mem_core.2 ⟨hG, hGc.not_low⟩)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h4 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem hGn, Finset.card_union_of_disjoint hdisj] at h4
    have h5 := Finset.card_le_card h1
    have h6 := (Finset.card_le_card h2).trans Finset.card_image_le
    omega

theorem mem_aboveCut [DecidableEq (Finset α)] :
    Y ∈ aboveCut S F c ↔ ∃ T ∈ F, S.filter (· ≤ c) ⊆ T ∧ T.filter (c < ·) = Y := by
  simp [aboveCut, and_assoc]

/-- A set above the cut that can be added to the restrictions of the members containing `S₁`. -/
def FreeAbove [DecidableEq (Finset α)] (S : Finset α) (F : Finset (Finset α)) (c : α)
    (Y : Finset α) : Prop :=
  ¬ Low (S.filter (c < ·)) Y Y ∧ Y ∉ aboveCut S F c ∧ ∀ T ∈ aboveCut S F c,
    ¬ Linked (S.filter (c < ·)) Y T ∧ ¬ Linked (S.filter (c < ·)) T Y

/-- A free set above the cut contains the part above the cut of a crossing member, and is linked to
it. -/
theorem IsMaximal.exists_crossing_of_free [DecidableEq (Finset α)] (hF : IsMaximal S F)
    (hY : Y ⊆ S.filter (c < ·)) (hf : FreeAbove S F c Y) :
    ∃ G ∈ F, Crosses S c G ∧ G.filter (c < ·) ⊆ Y ∧
      ¬ Low (S.filter (c < ·)) (G.filter (c < ·)) Y := by
  classical
  set S₁ := S.filter (· ≤ c) with hS₁
  set S₂ := S.filter (c < ·) with hS₂
  have m1 : ∀ {y}, y ∈ S₁ ↔ y ∈ S ∧ y ≤ c := by simp [hS₁]
  have m2 : ∀ {y}, y ∈ S₂ ↔ y ∈ S ∧ c < y := by simp [hS₂]
  have hfil : (S₁ ∪ Y).filter (c < ·) = Y := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.1.elim (fun h' => absurd h.2 (m1.1 h').2.not_gt) id,
      fun h => ⟨.inr h, (m2.1 (hY h)).2⟩⟩
  obtain ⟨-, hYA, hYf⟩ := hf
  obtain ⟨W, hW, h | h⟩ := hF.cover (S₁ ∪ Y)
    (Finset.union_subset (Finset.filter_subset _ _) (hY.trans (Finset.filter_subset _ _)))
    fun h => hYA (mem_aboveCut.2 ⟨_, h, Finset.subset_union_left, hfil⟩)
  · -- a member above contains `S₁`
    obtain ⟨hs, hl⟩ := h
    have hsW : S₁ ⊆ W := Finset.subset_union_left.trans hs.subset
    have hWA : W.filter (c < ·) ∈ aboveCut S F c := mem_aboveCut.2 ⟨W, hW, hsW, rfl⟩
    refine absurd ⟨Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => Finset.mem_filter.2
      ⟨hs.subset (Finset.mem_union_right _ hy), (m2.1 (hY hy)).2⟩, fun h => hYA (h ▸ hWA)⟩,
      fun hl' => hl fun t ht m hm hmW => ?_⟩ (hYf _ hWA).1
    have hcm : c < m := not_le.1 fun h => hmW (hsW (m1.2 ⟨hm, h⟩))
    rcases Finset.mem_union.1 ht with ht | ht
    · exact (m1.1 ht).2.trans_lt hcm
    · exact hl' t ht m (m2.2 ⟨hm, hcm⟩) fun h => hmW (Finset.mem_filter.1 h).1
  · obtain ⟨hs, hl⟩ := h
    simp only [Low, not_forall] at hl
    obtain ⟨t, ht, m, hm, hmX, htm⟩ := hl
    have hmt : m ≤ t := not_lt.1 htm
    have hcm : c < m := not_le.1 fun h => hmX (Finset.mem_union_left _ (m1.2 ⟨hm, h⟩))
    have hsub : W.filter (c < ·) ⊆ Y := fun y hy => by
      obtain ⟨hy, hcy⟩ := Finset.mem_filter.1 hy
      exact (Finset.mem_union.1 (hs.subset hy)).resolve_left fun h => (m1.1 h).2.not_gt hcy
    have hnl : ¬ Low S₂ (W.filter (c < ·)) Y := fun hl' => htm (hl' t (Finset.mem_filter.2
      ⟨ht, hcm.trans_le hmt⟩) m (m2.2 ⟨hm, hcm⟩) fun h => hmX (Finset.mem_union_right _ h))
    by_cases hsW : S₁ ⊆ W
    · have hWA : W.filter (c < ·) ∈ aboveCut S F c := mem_aboveCut.2 ⟨W, hW, hsW, rfl⟩
      exact absurd ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hYA (h ▸ hWA)⟩, hnl⟩
        (hYf _ hWA).2
    · obtain ⟨k, hk, hkW⟩ := Finset.not_subset.1 hsW
      exact ⟨W, hW, ⟨⟨k, (m1.1 hk).1, hkW, (m1.1 hk).2⟩, t, ht, hcm.trans_le hmt⟩, hsub, hnl⟩

/-- **Completing above a cut.** The restrictions to `S₂` of the members that contain `S₁` are part
of a maximal family on `S₂`; it has at most as many further members as members cross the cut, and
each further member contains the part above the cut of its own crossing member. -/
theorem IsMaximal.exists_aboveCut [DecidableEq (Finset α)] (hF : IsMaximal S F) (c : α) :
    ∃ N : Finset (Finset α), IsMaximal (S.filter (c < ·)) (aboveCut S F c ∪ N) ∧
      ∃ g : Finset α → Finset α, Set.InjOn g N ∧
        ∀ Y ∈ N, g Y ∈ F ∧ Crosses S c (g Y) ∧ (g Y).filter (c < ·) ⊆ Y := by
  classical
  set S₂ := S.filter (c < ·) with hS₂
  have m2 : ∀ {y}, y ∈ S₂ ↔ y ∈ S ∧ c < y := by simp [hS₂]
  have hAlow : ∀ T ∈ aboveCut S F c, ∀ W ∈ aboveCut S F c, T ⊂ W → Low S₂ T W := by
    intro T hTA W hWA hTW
    obtain ⟨T, hT, hsT, rfl⟩ := mem_aboveCut.1 hTA
    obtain ⟨W, hW, hsW, rfl⟩ := mem_aboveCut.1 hWA
    have hsub : T ⊆ W := fun y hy => by
      rcases le_or_gt y c with h | h
      · exact hsW (Finset.mem_filter.2 ⟨hF.sub T hT hy, h⟩)
      · exact (Finset.mem_filter.1 (hTW.subset (Finset.mem_filter.2 ⟨hy, h⟩))).1
    have hTW' : T ⊂ W := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hTW.ne (by rw [h])⟩
    intro t ht m hm hmW
    exact hF.low T hT W hW hTW' t (Finset.mem_filter.1 ht).1 m (m2.1 hm).1 fun h =>
      hmW (Finset.mem_filter.2 ⟨h, (m2.1 hm).2⟩)
  obtain ⟨N, hNP, hNi, hNd⟩ := exists_greedy_min (fun a b => Linked S₂ a b ∨ Linked S₂ b a)
    (fun a b h => h.symm) (S₂.powerset.filter (FreeAbove S F c))
  have hN : ∀ Y ∈ N, Y ⊆ S₂ ∧ FreeAbove S F c Y := fun Y hY => by
    simpa using hNP hY
  refine ⟨N, ⟨fun W hW => ?_, fun T hT W hW hTW => ?_, fun X hX hXN => ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hW with hW | hW
    · obtain ⟨T, hT, -, rfl⟩ := mem_aboveCut.1 hW
      exact Finset.filter_subset_filter _ (hF.sub T hT)
    · exact (hN W hW).1
  · by_contra hl
    rcases Finset.mem_union.1 hT with hT | hT <;> rcases Finset.mem_union.1 hW with hW | hW
    · exact hl (hAlow T hT W hW hTW)
    · exact ((hN W hW).2.2.2 T hT).2 ⟨hTW, hl⟩
    · exact ((hN T hT).2.2.2 W hW).1 ⟨hTW, hl⟩
    · exact hNi T hT W hW hTW.ne (.inl ⟨hTW, hl⟩)
  · rw [Finset.mem_union, not_or] at hXN
    by_cases hf : FreeAbove S F c X
    · obtain ⟨b, hb, h, -⟩ := hNd X (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hX, hf⟩) hXN.2
      exact ⟨b, Finset.mem_union_right _ hb, h⟩
    · by_cases hl : Low S₂ X X
      · -- an initial segment of `S₂`
        refine absurd (mem_aboveCut.2 ⟨S.filter (· ≤ c) ∪ X, hF.mem_of_low
          (Finset.union_subset (Finset.filter_subset _ _) (hX.trans (Finset.filter_subset _ _)))
          fun t ht m hm hmX => ?_, Finset.subset_union_left, ?_⟩) hXN.1
        · have hcm : c < m := not_le.1 fun h => hmX (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨hm, h⟩))
          rcases Finset.mem_union.1 ht with ht | ht
          · exact (Finset.mem_filter.1 ht).2.trans_lt hcm
          · exact hl t ht m (m2.2 ⟨hm, hcm⟩) fun h => hmX (Finset.mem_union_right _ h)
        · ext y
          simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun h => h.1.elim (fun h' => absurd h.2 h'.2.not_gt) id,
            fun h => ⟨.inr h, (m2.1 (hX h)).2⟩⟩
      · simp only [FreeAbove, not_and, not_forall] at hf
        obtain ⟨T, hT, h⟩ := hf hl hXN.1
        refine ⟨T, Finset.mem_union_left _ hT, ?_⟩
        by_cases h1 : Linked S₂ X T
        · exact .inl h1
        · exact .inr (not_not.1 (h h1))
  · -- each new member has its own crossing member
    have hex : ∀ Y ∈ N, ∃ G ∈ F, Crosses S c G ∧ G.filter (c < ·) ⊆ Y ∧
        ¬ Low S₂ (G.filter (c < ·)) Y := fun Y hY =>
      hF.exists_crossing_of_free (hN Y hY).1 (hN Y hY).2
    choose! g hgF hgc hgs hgl using hex
    refine ⟨g, ?_, fun Y hY => ⟨hgF Y hY, hgc Y hY, hgs Y hY⟩⟩
    -- the two members with the same `G`, the one with the smaller least missing point first
    have key : ∀ Y ∈ N, ∀ Y' ∈ N, g Y = g Y' → ∀ γ γ', Mex S₂ Y γ → Mex S₂ Y' γ' → γ ≤ γ' →
        Y = Y' := by
      intro Y hY Y' hY' hg γ γ' hγ hγ' hle
      set Q := (g Y).filter (c < ·) with hQ
      have hQY : Q ⊆ Y := hgs Y hY
      have hQY' : Q ⊆ Y' := by rw [hQ, hg]; exact hgs Y' hY'
      have hl' : ¬ Low S₂ Q Y' := by rw [hQ, hg]; exact hgl Y' hY'
      obtain ⟨t, ht, htγ⟩ : ∃ t ∈ Q, γ ≤ t := by
        have := hgl Y hY
        rw [hγ.low_iff] at this
        push Not at this
        exact this
      let Z := S₂.filter (· < γ) ∪ Q
      have hZY : Z ⊆ Y := Finset.union_subset (fun y hy =>
        hγ.2.2 y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2) hQY
      have hZY' : Z ⊆ Y' := Finset.union_subset (fun y hy =>
        hγ'.2.2 y (Finset.mem_filter.1 hy).1 ((Finset.mem_filter.1 hy).2.trans_le hle)) hQY'
      have hZγ : Mex S₂ Z γ := ⟨hγ.1, fun h => hγ.2.1 (hZY h), fun m hm hlt =>
        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, hlt⟩)⟩
      have htZ : t ∈ Z := Finset.mem_union_right _ ht
      by_cases hZ : Z = Y
      · by_contra hne
        exact hNi Y hY Y' hY' hne (.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨hZ ▸ hZY', hne⟩,
          fun hl => hl' fun u hu => hl u (hQY hu)⟩)
      · exfalso
        have hZY₀ : Z ⊂ Y := Finset.ssubset_iff_subset_ne.2 ⟨hZY, hZ⟩
        have hZl : Linked S₂ Z Y := ⟨hZY₀, fun hl => (hl t htZ γ hγ.1 hγ.2.1).not_ge htγ⟩
        have hZN : Z ∉ N := fun h => hNi Z h Y hY hZ (.inl hZl)
        have hZA : Z ∉ aboveCut S F c := fun h => ((hN Y hY).2.2.2 Z h).2 hZl
        -- whatever is linked to `Z` from below is linked to `Y`
        have hbelow : ∀ b, Linked S₂ b Z → Linked S₂ b Y := fun b hb =>
          ⟨hb.1.trans hZY₀, fun hl => hb.2 (hZγ.low_iff.2 (hγ.low_iff.1 hl))⟩
        by_cases hf : FreeAbove S F c Z
        · obtain ⟨b, hb, h | h, hcard⟩ := hNd Z (Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 (hZY.trans (hN Y hY).1), hf⟩) hZN
          · exact (Finset.card_lt_card h.1).not_ge hcard
          · exact hNi b hb Y hY (h.1.trans hZY₀).ne (.inl (hbelow b h))
        · simp only [FreeAbove, not_and, not_forall] at hf
          obtain ⟨T, hT, h⟩ := hf (fun hl => (hl t htZ γ hγ.1 hZγ.2.1).not_ge htγ) hZA
          by_cases h1 : Linked S₂ Z T
          · obtain ⟨hZT, hl⟩ := h1
            simp only [Low, not_forall] at hl
            obtain ⟨u, hu, m, hm, hmT, hum⟩ := hl
            obtain ⟨W, hW, hsW, rfl⟩ := mem_aboveCut.1 hT
            have huQ : u ∈ Q := (Finset.mem_union.1 hu).resolve_left fun h => hmT (hZT.subset
              (Finset.mem_union_left _ (Finset.mem_filter.2
                ⟨hm, (not_lt.1 hum).trans_lt (Finset.mem_filter.1 h).2⟩)))
            have hGW : g Y ⊆ W := fun y hy => by
              rcases le_or_gt y c with h | h
              · exact hsW (Finset.mem_filter.2 ⟨hF.sub _ (hgF Y hY) hy, h⟩)
              · exact (Finset.mem_filter.1 (hZT.subset (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨hy, h⟩)))).1
            obtain ⟨⟨k, hk, hkG, hkc⟩, -⟩ := hgc Y hY
            exact hum (hF.low _ (hgF Y hY) W hW (Finset.ssubset_iff_subset_ne.2 ⟨hGW, fun h =>
              hkG (h ▸ hsW (Finset.mem_filter.2 ⟨hk, hkc⟩))⟩) u (Finset.mem_filter.1 huQ).1 m
              (m2.1 hm).1 fun h => hmT (Finset.mem_filter.2 ⟨h, (m2.1 hm).2⟩))
          · exact ((hN Y hY).2.2.2 T hT).2 (hbelow T (not_not.1 (h h1)))
    intro Y hY Y' hY' hg
    obtain ⟨γ, hγ⟩ := exists_mex (hgl Y hY)
    obtain ⟨γ', hγ'⟩ := exists_mex (hgl Y' hY')
    rcases le_total γ γ' with h | h
    · exact key Y hY Y' hY' hg γ γ' hγ hγ' h
    · exact (key Y' hY' Y hY hg.symm γ' γ hγ' hγ h).symm

theorem mem_belowCut : Y ∈ belowCut S F c ↔ Y ∈ F ∧ Y ⊆ S.filter (· ≤ c) := by
  simp [belowCut]

/-- A set below the cut that can be added to the members inside `S₁`. -/
def FreeBelow (S : Finset α) (F : Finset (Finset α)) (c : α) (Y : Finset α) : Prop :=
  ¬ Low (S.filter (· ≤ c)) Y Y ∧ Y ∉ belowCut S F c ∧ ∀ T ∈ belowCut S F c,
    ¬ Linked (S.filter (· ≤ c)) Y T ∧ ¬ Linked (S.filter (· ≤ c)) T Y

/-- A free set below the cut lies inside a crossing member, and is linked to it. -/
theorem IsMaximal.exists_crossing_of_freeBelow (hF : IsMaximal S F)
    (hY : Y ⊆ S.filter (· ≤ c)) (hf : FreeBelow S F c Y) :
    ∃ G ∈ F, Crosses S c G ∧ Y ⊆ G ∧ ∃ t ∈ Y, ∃ m ∈ S, m ∉ G ∧ m < t := by
  classical
  have m1 : ∀ {y}, y ∈ S.filter (· ≤ c) ↔ y ∈ S ∧ y ≤ c := by simp
  obtain ⟨-, hYB, hYf⟩ := hf
  obtain ⟨W, hW, h | h⟩ := hF.cover Y (hY.trans (Finset.filter_subset _ _)) fun h =>
    hYB (mem_belowCut.2 ⟨h, hY⟩)
  · obtain ⟨hs, hl⟩ := h
    have hl0 := hl
    simp only [Low, not_forall] at hl0
    obtain ⟨t, ht, m, hm, hmW, htm⟩ := hl0
    have hmt : m ≤ t := not_lt.1 htm
    have htc := (m1.1 (hY ht)).2
    have hWs : ¬ W ⊆ S.filter (· ≤ c) := fun hWs =>
      (hYf W (mem_belowCut.2 ⟨hW, hWs⟩)).1 ⟨hs, fun hl' =>
        htm (hl' t ht m (m1.2 ⟨hm, hmt.trans htc⟩) hmW)⟩
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hWs
    refine ⟨W, hW, ⟨⟨m, hm, hmW, hmt.trans htc⟩, u, hu, not_le.1 fun h => hu' (m1.2
      ⟨hF.sub W hW hu, h⟩)⟩, hs.subset, t, ht, m, hm, hmW, lt_of_le_of_ne hmt fun h =>
        hmW (h ▸ hs.subset ht)⟩
  · refine absurd ⟨h.1, fun hl => h.2 fun t ht m hm hmY => ?_⟩
      (hYf W (mem_belowCut.2 ⟨hW, h.1.subset.trans hY⟩)).2
    rcases le_or_gt m c with hmc | hmc
    · exact hl t ht m (m1.2 ⟨hm, hmc⟩) hmY
    · exact (m1.1 (hY (h.1.subset ht))).2.trans_lt hmc

/-- **Completing below a cut.** The members inside `S₁` are part of a maximal family on `S₁`; each
further member lies inside its own crossing member. -/
theorem IsMaximal.exists_belowCut [DecidableEq (Finset α)] (hF : IsMaximal S F) (c : α) :
    ∃ N : Finset (Finset α), IsMaximal (S.filter (· ≤ c)) (belowCut S F c ∪ N) ∧
      ∃ g : Finset α → Finset α, Set.InjOn g N ∧
        ∀ Y ∈ N, g Y ∈ F ∧ Crosses S c (g Y) ∧ Y ⊆ g Y := by
  classical
  set S₁ := S.filter (· ≤ c) with hS₁
  have m1 : ∀ {y}, y ∈ S₁ ↔ y ∈ S ∧ y ≤ c := by simp [hS₁]
  obtain ⟨N, hNP, hNi, hNd⟩ := exists_greedy (fun a b => Linked S₁ a b ∨ Linked S₁ b a)
    (fun a b h => h.symm) (S₁.powerset.filter (FreeBelow S F c))
  have hN : ∀ Y ∈ N, Y ⊆ S₁ ∧ FreeBelow S F c Y := fun Y hY => by
    simpa using hNP hY
  refine ⟨N, ⟨fun W hW => ?_, fun T hT W hW hTW => ?_, fun X hX hXN => ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hW with hW | hW
    · exact (mem_belowCut.1 hW).2
    · exact (hN W hW).1
  · by_contra hl
    rcases Finset.mem_union.1 hT with hT | hT <;> rcases Finset.mem_union.1 hW with hW | hW
    · exact hl (low_of_filter (hF.low T (mem_belowCut.1 hT).1 W (mem_belowCut.1 hW).1 hTW))
    · exact ((hN W hW).2.2.2 T hT).2 ⟨hTW, hl⟩
    · exact ((hN T hT).2.2.2 W hW).1 ⟨hTW, hl⟩
    · exact hNi T hT W hW hTW.ne (.inl ⟨hTW, hl⟩)
  · rw [Finset.mem_union, not_or] at hXN
    by_cases hf : FreeBelow S F c X
    · obtain ⟨b, hb, h, -⟩ := hNd X (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hX, hf⟩) hXN.2
      exact ⟨b, Finset.mem_union_right _ hb, h⟩
    · by_cases hl : Low S₁ X X
      · refine absurd (mem_belowCut.2 ⟨hF.mem_of_low (hX.trans (Finset.filter_subset _ _))
          fun t ht m hm hmX => ?_, hX⟩) hXN.1
        rcases le_or_gt m c with hmc | hmc
        · exact hl t ht m (m1.2 ⟨hm, hmc⟩) hmX
        · exact (m1.1 (hX ht)).2.trans_lt hmc
      · simp only [FreeBelow, not_and, not_forall] at hf
        obtain ⟨T, hT, h⟩ := hf hl hXN.1
        refine ⟨T, Finset.mem_union_left _ hT, ?_⟩
        by_cases h1 : Linked S₁ X T
        · exact .inl h1
        · exact .inr (not_not.1 (h h1))
  · have hex : ∀ Y ∈ N, ∃ G ∈ F, Crosses S c G ∧ Y ⊆ G ∧ ∃ t ∈ Y, ∃ m ∈ S, m ∉ G ∧ m < t :=
      fun Y hY => hF.exists_crossing_of_freeBelow (hN Y hY).1 (hN Y hY).2
    choose! g hgF hgc hgs hgl using hex
    refine ⟨g, ?_, fun Y hY => ⟨hgF Y hY, hgc Y hY, hgs Y hY⟩⟩
    -- two members with the same `G`; `δ` is the greatest point of `Y`
    have key : ∀ Y ∈ N, ∀ Y' ∈ N, g Y = g Y' → ∀ δ ∈ Y, (∀ y ∈ Y, y ≤ δ) → (∀ y ∈ Y', y ≤ δ) →
        Y = Y' := by
      intro Y hY Y' hY' hg δ hδ hmax hmax'
      let Z := (g Y).filter (· ≤ δ)
      have memZ : ∀ {y}, y ∈ Z ↔ y ∈ g Y ∧ y ≤ δ := by simp [Z]
      have hδc : δ ≤ c := (m1.1 ((hN Y hY).1 hδ)).2
      have hYZ : Y ⊆ Z := fun y hy => memZ.2 ⟨hgs Y hY hy, hmax y hy⟩
      have hYZ' : Y' ⊆ Z := fun y hy => memZ.2 ⟨hg ▸ hgs Y' hY' hy, hmax' y hy⟩
      have hZS : Z ⊆ S₁ := fun y hy => m1.2 ⟨hF.sub _ (hgF Y hY) (memZ.1 hy).1,
        (memZ.1 hy).2.trans hδc⟩
      -- neither `Y` nor `Y'` is below the gaps of `Z`
      have hnl : ¬ Low S₁ Y Z := fun hl => by
        obtain ⟨t, ht, m, hm, hmG, hmt⟩ := hgl Y hY
        exact (hl t ht m (m1.2 ⟨hm, hmt.le.trans ((hmax t ht).trans hδc)⟩) fun h =>
          hmG (memZ.1 h).1).not_gt hmt
      have hnl' : ¬ Low S₁ Y' Z := fun hl => by
        obtain ⟨t, ht, m, hm, hmG, hmt⟩ := hgl Y' hY'
        exact (hl t ht m (m1.2 ⟨hm, hmt.le.trans ((hmax' t ht).trans hδc)⟩) fun h =>
          hmG (hg ▸ (memZ.1 h).1)).not_gt hmt
      by_cases hZ : Z = Y
      · by_contra hne
        exact hNi Y' hY' Y hY (Ne.symm hne) (.inl ⟨Finset.ssubset_iff_subset_ne.2
          ⟨hZ ▸ hYZ', Ne.symm hne⟩, fun hl => hnl' (hZ.symm ▸ hl)⟩)
      · exfalso
        have hYZ₀ : Y ⊂ Z := Finset.ssubset_iff_subset_ne.2 ⟨hYZ, Ne.symm hZ⟩
        have hZl : Linked S₁ Y Z := ⟨hYZ₀, hnl⟩
        have hZN : Z ∉ N := fun h => hNi Y hY Z h (Ne.symm hZ) (.inl hZl)
        have hZB : Z ∉ belowCut S F c := fun h => ((hN Y hY).2.2.2 Z h).1 hZl
        -- whatever is linked to `Z` from above is linked to `Y`
        have habove : ∀ b, Linked S₁ Z b → Linked S₁ Y b := fun b hb => by
          refine ⟨hYZ₀.trans hb.1, fun hl => hb.2 fun t ht m hm hmb => ?_⟩
          exact (memZ.1 ht).2.trans_lt (hl δ hδ m hm hmb)
        by_cases hf : FreeBelow S F c Z
        · obtain ⟨b, hb, h | h, hcard⟩ := hNd Z (Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 hZS, hf⟩) hZN
          · exact hNi Y hY b hb (hYZ₀.trans h.1).ne (.inl (habove b h))
          · exact (Finset.card_lt_card h.1).not_ge hcard
        · simp only [FreeBelow, not_and, not_forall] at hf
          obtain ⟨T, hT, h⟩ := hf (fun hl => hnl fun t ht => hl t (hYZ ht)) hZB
          by_cases h1 : Linked S₁ Z T
          · exact ((hN Y hY).2.2.2 T hT).1 (habove T h1)
          · obtain ⟨hTZ, hl⟩ := not_not.1 (h h1)
            simp only [Low, not_forall] at hl
            obtain ⟨u, hu, m, hm, hmZ, hum⟩ := hl
            have hTG : T ⊆ g Y := fun y hy => (memZ.1 (hTZ.subset hy)).1
            obtain ⟨-, w, hw, hcw⟩ := hgc Y hY
            refine hum (hF.low T (mem_belowCut.1 hT).1 _ (hgF Y hY)
              (Finset.ssubset_iff_subset_ne.2 ⟨hTG, fun h => ?_⟩) u hu m (m1.1 hm).1 fun h =>
              hmZ (memZ.2 ⟨h, (not_lt.1 hum).trans (memZ.1 (hTZ.subset hu)).2⟩))
            exact (m1.1 ((mem_belowCut.1 hT).2 (h ▸ hw))).2.not_gt hcw
    intro Y hY Y' hY' hg
    have hne : ∀ Y ∈ N, Y.Nonempty := fun Y hY => by
      obtain ⟨t, ht, -⟩ := hgl Y hY
      exact ⟨t, ht⟩
    have h1 := (Y.max'_mem (hne Y hY))
    have h2 := (Y'.max'_mem (hne Y' hY'))
    rcases le_total (Y'.max' (hne Y' hY')) (Y.max' (hne Y hY)) with h | h
    · exact key Y hY Y' hY' hg _ h1 (fun y hy => Y.le_max' y hy)
        fun y hy => (Y'.le_max' y hy).trans h
    · exact (key Y' hY' Y hY hg.symm _ h2 (fun y hy => Y'.le_max' y hy)
        fun y hy => (Y.le_max' y hy).trans h).symm

open Classical in
/-- **Counting at a cut.** Whatever sets are added on the two sides, the cores of the two families
have at most as many members as the core of `F` without the crossing members, and the added sets.
So a cut is good if fewer sets are added than members cross. -/
theorem card_core_cut_le (S : Finset α) (F : Finset (Finset α)) (c : α)
    (N₁ N₂ : Finset (Finset α)) :
    (core (S.filter (· ≤ c)) (belowCut S F c ∪ N₁)).card +
      (core (S.filter (c < ·)) (aboveCut S F c ∪ N₂)).card +
        ((core S F).filter (Crosses S c)).card ≤ (core S F).card + N₁.card + N₂.card := by
  classical
  set S₁ := S.filter (· ≤ c) with hS₁
  set S₂ := S.filter (c < ·) with hS₂
  have m1 : ∀ {y}, y ∈ S₁ ↔ y ∈ S ∧ y ≤ c := by simp [hS₁]
  have m2 : ∀ {y}, y ∈ S₂ ↔ y ∈ S ∧ c < y := by simp [hS₂]
  set B := (core S F).filter (· ⊆ S₁)
  set A := (core S F).filter fun T => S₁ ⊆ T
  set C := (core S F).filter (Crosses S c)
  have h1 : core S₁ (belowCut S F c ∪ N₁) ⊆ B ∪ N₁ := fun W hW => by
    obtain ⟨hW, hl⟩ := mem_core.1 hW
    refine Finset.mem_union.2 ((Finset.mem_union.1 hW).imp_left fun hW => ?_)
    obtain ⟨hWF, hWs⟩ := mem_belowCut.1 hW
    exact Finset.mem_filter.2 ⟨mem_core.2 ⟨hWF, fun h => hl (low_of_filter h)⟩, hWs⟩
  have h2 : core S₂ (aboveCut S F c ∪ N₂) ⊆ (A.image fun T => T.filter (c < ·)) ∪ N₂ :=
    fun W hW => by
      obtain ⟨hW, hl⟩ := mem_core.1 hW
      refine Finset.mem_union.2 ((Finset.mem_union.1 hW).imp_left fun hW => ?_)
      obtain ⟨T, hT, hsT, rfl⟩ := mem_aboveCut.1 hW
      refine Finset.mem_image.2 ⟨T, Finset.mem_filter.2 ⟨mem_core.2 ⟨hT, fun h => hl
        fun t ht m hm hmT => ?_⟩, hsT⟩, rfl⟩
      exact h t (Finset.mem_filter.1 ht).1 m (m2.1 hm).1 fun h =>
        hmT (Finset.mem_filter.2 ⟨h, (m2.1 hm).2⟩)
  have hAB : Disjoint B A := by
    refine Finset.disjoint_left.2 fun T h h' => ?_
    obtain ⟨hT, hs⟩ := Finset.mem_filter.1 h
    have : T = S₁ := hs.antisymm (Finset.mem_filter.1 h').2
    subst this
    refine (mem_core.1 hT).2 fun t ht m hm hmT => ?_
    exact (m1.1 ht).2.trans_lt (not_le.1 fun h => hmT (m1.2 ⟨hm, h⟩))
  have hC : Disjoint (B ∪ A) C := by
    refine Finset.disjoint_left.2 fun T h h' => ?_
    obtain ⟨⟨m, hm, hmT, hmc⟩, t, ht, hct⟩ := (Finset.mem_filter.1 h').2
    rcases Finset.mem_union.1 h with h | h
    · exact (m1.1 ((Finset.mem_filter.1 h).2 ht)).2.not_gt hct
    · exact hmT ((Finset.mem_filter.1 h).2 (m1.2 ⟨hm, hmc⟩))
  have h3 : B ∪ A ∪ C ⊆ core S F := Finset.union_subset (Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have h4 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint hC, Finset.card_union_of_disjoint hAB] at h4
  have h5 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h6 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h7 : (A.image fun T => T.filter (c < ·)).card ≤ A.card := Finset.card_image_le
  omega

section CommonCut

/-- `G` is a member of the core that contains all of `S₁` except `i`. -/
def Row (S : Finset α) (F : Finset (Finset α)) (c i : α) (G : Finset α) : Prop :=
  G ∈ core S F ∧ i ∉ G ∧ ∀ y ∈ S, y ≤ c → y ≠ i → y ∈ G

/-- `G` is a member of the core whose only point above the cut is `j`. -/
def Col (S : Finset α) (F : Finset (Finset α)) (c j : α) (G : Finset α) : Prop :=
  G ∈ core S F ∧ j ∈ G ∧ ∀ y ∈ G, c < y → y = j

variable {i i' j j' : α}

theorem Row.eq (h : Row S F c i G) (h' : Row S F c i' G) (hi : i ∈ S) (hic : i ≤ c) : i = i' := by
  by_contra hne
  exact h.2.1 (h'.2.2 i hi hic hne)

theorem Col.eq (h : Col S F c j G) (h' : Col S F c j' G) (hj : c < j) : j = j' :=
  h'.2.2 j h.2.1 hj

/-- A crossing member that contains `S₁ ∖ i` is a row member. -/
theorem row_of_crosses (hG : G ∈ core S F) (hc : Crosses S c G)
    (h : ∀ y ∈ S, y ≤ c → y ≠ i → y ∈ G) : Row S F c i G := by
  obtain ⟨⟨m, hm, hmG, hmc⟩, -⟩ := hc
  refine ⟨hG, ?_, h⟩
  have : m = i := by_contra fun hne => hmG (h m hm hmc hne)
  exact this ▸ hmG

/-- **All members cross one cut.** If a cut is crossed by every member of the core, the core has at
least `|S| - 1` members. -/
theorem IsMaximal.card_le_of_common_cut (hF : IsMaximal S F) (hc : c ∈ S) (hd : ∃ d ∈ S, c < d)
    (hcr : ∀ G ∈ core S F, Crosses S c G) : S.card ≤ (core S F).card + 1 := by
  classical
  set S₁ := S.filter (· ≤ c) with hS₁
  set S₂ := S.filter (c < ·) with hS₂
  have m1 : ∀ {y}, y ∈ S₁ ↔ y ∈ S ∧ y ≤ c := by simp [hS₁]
  have m2 : ∀ {y}, y ∈ S₂ ↔ y ∈ S ∧ c < y := by simp [hS₂]
  have hsum : S₁.card + S₂.card = S.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ c)
    simpa only [not_le] using this
  have hcS₁ : c ∈ S₁ := m1.2 ⟨hc, le_rfl⟩
  obtain ⟨d, hdS₂, hmin⟩ : ∃ d ∈ S₂, ∀ y ∈ S₂, d ≤ y := by
    obtain ⟨d, hd, hcd⟩ := hd
    exact ⟨_, S₂.min'_mem ⟨d, m2.2 ⟨hd, hcd⟩⟩, fun y hy => S₂.min'_le y hy⟩
  obtain ⟨hdS, hcd⟩ := m2.1 hdS₂
  -- the pair `(i, j)`: the set `(S₁ ∖ i) ∪ {j}`
  have hpair : ∀ i ∈ S₁, ∀ j ∈ S₂,
      (∃ G, Row S F c i G ∧ j ∈ G) ∨ ∃ G, Col S F c j G ∧ i ∉ G := by
    intro i hi j hj
    obtain ⟨hiS, hic⟩ := m1.1 hi
    obtain ⟨hjS, hcj⟩ := m2.1 hj
    let X := insert j (S₁.erase i)
    have memX : ∀ {y}, y ∈ X ↔ y = j ∨ y ≠ i ∧ y ∈ S ∧ y ≤ c := by simp [X, m1]
    have hiX : i ∉ X := fun h => (memX.1 h).elim (fun h => (h ▸ hic).not_gt hcj) fun h => h.1 rfl
    have hjX : j ∈ X := memX.2 (.inl rfl)
    have hXc : Crosses S c X := ⟨⟨i, hiS, hiX, hic⟩, j, hjX, hcj⟩
    have hXS : X ⊆ S := fun y hy => (memX.1 hy).elim (fun h => h ▸ hjS) fun h => h.2.1
    by_cases hXF : X ∈ F
    · have := mem_core.2 ⟨hXF, hXc.not_low⟩
      exact .inl ⟨X, row_of_crosses this hXc fun y hy hyc hne => memX.2 (.inr ⟨hne, hy, hyc⟩), hjX⟩
    · obtain ⟨G, hG, h | h⟩ := hF.cover X hXS hXF
      · have hGc := mem_core.2 ⟨hG, h.not_low_right⟩
        exact .inl ⟨G, row_of_crosses hGc (hcr G hGc) fun y hy hyc hne =>
          h.1.subset (memX.2 (.inr ⟨hne, hy, hyc⟩)), h.1.subset hjX⟩
      · have hGc := mem_core.2 ⟨hG, h.not_low_left⟩
        have hone : ∀ y ∈ G, c < y → y = j := fun y hy hcy =>
          (memX.1 (h.1.subset hy)).resolve_right fun h => h.2.2.not_gt hcy
        obtain ⟨-, t, ht, hct⟩ := hcr G hGc
        exact .inr ⟨G, ⟨hGc, hone t ht hct ▸ ht, hone⟩, fun hi => hiX (h.1.subset hi)⟩
  -- every row but the last, every column but the first
  have hrow : ∀ i ∈ S₁, i ≠ c → ∃ G, Row S F c i G := by
    intro i hi hne
    obtain ⟨hiS, hic⟩ := m1.1 hi
    have memX : ∀ {y}, y ∈ S₁.erase i ↔ y ≠ i ∧ y ∈ S ∧ y ≤ c := by simp [m1]
    have hXl : ¬ Low S (S₁.erase i) (S₁.erase i) := fun hl =>
      (hl c (memX.2 ⟨hne.symm, hc, le_rfl⟩) i hiS fun h => (memX.1 h).1 rfl).not_ge hic
    have hno : ∀ G ∈ core S F, ¬ G ⊆ S₁.erase i := fun G hG hs => by
      obtain ⟨-, t, ht, hct⟩ := hcr G hG
      exact (memX.1 (hs ht)).2.2.not_gt hct
    obtain ⟨G, hG, h | h⟩ := hF.cover (S₁.erase i)
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
      fun h => hno _ (mem_core.2 ⟨h, hXl⟩) (Finset.Subset.refl _)
    · have hGc := mem_core.2 ⟨hG, h.not_low_right⟩
      exact ⟨G, row_of_crosses hGc (hcr G hGc) fun y hy hyc hne =>
        h.1.subset (memX.2 ⟨hne, hy, hyc⟩)⟩
    · exact absurd h.1.subset (hno G (mem_core.2 ⟨hG, h.not_low_left⟩))
  have hcol : ∀ j ∈ S₂, j ≠ d → ∃ G, Col S F c j G := by
    intro j hj hne
    obtain ⟨hjS, hcj⟩ := m2.1 hj
    have memX : ∀ {y}, y ∈ insert j S₁ ↔ y = j ∨ y ∈ S ∧ y ≤ c := by simp [m1]
    have hdX : d ∉ insert j S₁ := fun h =>
      (memX.1 h).elim (fun h => hne h.symm) fun h => h.2.not_gt hcd
    have hXl : ¬ Low S (insert j S₁) (insert j S₁) := fun hl =>
      (hl j (memX.2 (.inl rfl)) d hdS hdX).not_ge (hmin j hj)
    have hno : ∀ G ∈ core S F, ¬ insert j S₁ ⊆ G := fun G hG hs => by
      obtain ⟨⟨m, hm, hmG, hmc⟩, -⟩ := hcr G hG
      exact hmG (hs (memX.2 (.inr ⟨hm, hmc⟩)))
    obtain ⟨G, hG, h | h⟩ := hF.cover (insert j S₁)
      (Finset.insert_subset hjS (Finset.filter_subset _ _))
      fun h => hno _ (mem_core.2 ⟨h, hXl⟩) (Finset.Subset.refl _)
    · exact absurd h.1.subset (hno G (mem_core.2 ⟨hG, h.not_low_right⟩))
    · have hGc := mem_core.2 ⟨hG, h.not_low_left⟩
      have hone : ∀ y ∈ G, c < y → y = j := fun y hy hcy =>
        (memX.1 (h.1.subset hy)).resolve_right fun h => h.2.not_gt hcy
      obtain ⟨-, t, ht, hct⟩ := hcr G hGc
      exact ⟨G, hGc, hone t ht hct ▸ ht, hone⟩
  set I := S₁.filter fun i => ∃ G, Row S F c i G with hI
  set J := S₂.filter fun j => ∃ G, Col S F c j G with hJ
  have hI1 : S₁.erase c ⊆ I := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
    exact Finset.mem_filter.2 ⟨h2, hrow i h2 h1⟩
  have hJ1 : S₂.erase d ⊆ J := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
    exact Finset.mem_filter.2 ⟨h2, hcol j h2 h1⟩
  have hI2 := Finset.card_le_card hI1
  have hJ2 := Finset.card_le_card hJ1
  rw [Finset.card_erase_of_mem hcS₁] at hI2
  rw [Finset.card_erase_of_mem hdS₂] at hJ2
  have hI3 : c ∈ I → S₁.card ≤ I.card := fun h => Finset.card_le_card fun i hi => by
    by_cases hic : i = c
    · exact hic ▸ h
    · exact hI1 (Finset.mem_erase.2 ⟨hic, hi⟩)
  have hJ3 : d ∈ J → S₂.card ≤ J.card := fun h => Finset.card_le_card fun j hj => by
    by_cases hjd : j = d
    · exact hjd ▸ h
    · exact hJ1 (Finset.mem_erase.2 ⟨hjd, hj⟩)
  have hor : c ∈ I ∨ d ∈ J := (hpair c hcS₁ d hdS₂).imp
    (fun ⟨G, h, _⟩ => Finset.mem_filter.2 ⟨hcS₁, G, h⟩)
    fun ⟨G, h, _⟩ => Finset.mem_filter.2 ⟨hdS₂, G, h⟩
  have hIS : ∀ {i}, i ∈ I → i ∈ S ∧ i ≤ c := fun h => m1.1 (Finset.mem_filter.1 h).1
  have hJS : ∀ {j}, j ∈ J → j ∈ S ∧ c < j := fun h => m2.1 (Finset.mem_filter.1 h).1
  -- one member for each row and each column; count the members used twice
  have count : ∀ r k : α → Finset α, (∀ i ∈ I, Row S F c i (r i)) → (∀ j ∈ J, Col S F c j (k j)) →
      I.card + J.card ≤ (core S F).card + (I.image r ∩ J.image k).card := by
    intro r k hr hk
    have h1 : (I.image r).card = I.card := Finset.card_image_of_injOn fun i hi i' hi' h => by
      have h2 := hr i' hi'
      rw [← show r i = r i' from h] at h2
      exact (hr i hi).eq h2 (hIS hi).1 (hIS hi).2
    have h2 : (J.image k).card = J.card := Finset.card_image_of_injOn fun j hj j' hj' h => by
      have h2 := hk j' hj'
      rw [← show k j = k j' from h] at h2
      exact (hk j hj).eq h2 (hJS hj).2
    have h3 : I.image r ∪ J.image k ⊆ core S F := Finset.union_subset
      (Finset.image_subset_iff.2 fun i hi => (hr i hi).1)
      (Finset.image_subset_iff.2 fun j hj => (hk j hj).1)
    have h4 := Finset.card_union_add_card_inter (I.image r) (J.image k)
    have h5 := Finset.card_le_card h3
    omega
  have hrI : ∀ i ∈ I, ∃ G, Row S F c i G := fun i hi => (Finset.mem_filter.1 hi).2
  have hkJ : ∀ j ∈ J, ∃ G, Col S F c j G := fun j hj => (Finset.mem_filter.1 hj).2
  by_cases hI₀ : ∃ i ∈ I, ∀ G, Row S F c i G → ∃ j, Col S F c j G
  · by_cases hJ₀ : ∃ j ∈ J, ∀ G, Col S F c j G → ∃ i, Row S F c i G
    · obtain ⟨i₁, hi₁, hi₁'⟩ := hI₀
      obtain ⟨j₁, hj₁, hj₁'⟩ := hJ₀
      -- a row and a column of this kind meet in a member
      have hmeet : ∀ i ∈ I, (∀ G, Row S F c i G → ∃ j, Col S F c j G) → ∀ j ∈ J,
          (∀ G, Col S F c j G → ∃ i, Row S F c i G) → ∃ G, Row S F c i G ∧ Col S F c j G := by
        intro i hi hi' j hj hj'
        rcases hpair i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 with
          ⟨G, hG, hjG⟩ | ⟨G, hG, hiG⟩
        · obtain ⟨j', h⟩ := hi' G hG
          exact ⟨G, hG, (h.2.2 j hjG (hJS hj).2) ▸ h⟩
        · obtain ⟨i', h⟩ := hj' G hG
          have : i = i' := by_contra fun hne => hiG (h.2.2 i (hIS hi).1 (hIS hi).2 hne)
          exact ⟨G, this ▸ h, hG⟩
      have hdJ : d ∈ J := by
        rcases hpair i₁ (Finset.mem_filter.1 hi₁).1 d hdS₂ with ⟨G, hG, hdG⟩ | ⟨G, hG, -⟩
        · obtain ⟨j', h⟩ := hi₁' G hG
          exact Finset.mem_filter.2 ⟨hdS₂, G, (h.2.2 d hdG hcd) ▸ h⟩
        · exact Finset.mem_filter.2 ⟨hdS₂, G, hG⟩
      have hcI : c ∈ I := by
        rcases hpair c hcS₁ j₁ (Finset.mem_filter.1 hj₁).1 with ⟨G, hG, -⟩ | ⟨G, hG, hcG⟩
        · exact Finset.mem_filter.2 ⟨hcS₁, G, hG⟩
        · obtain ⟨i', h⟩ := hj₁' G hG
          have : c = i' := by_contra fun hne => hcG (h.2.2 c hc le_rfl hne)
          exact Finset.mem_filter.2 ⟨hcS₁, G, this ▸ h⟩
      have hr : ∀ i ∈ I, ∃ G, Row S F c i G ∧ (Col S F c j₁ G ∨ ∀ j, ¬ Col S F c j G) := by
        intro i hi
        by_cases h : ∀ G, Row S F c i G → ∃ j, Col S F c j G
        · obtain ⟨G, h1, h2⟩ := hmeet i hi h j₁ hj₁ hj₁'
          exact ⟨G, h1, .inl h2⟩
        · push Not at h
          obtain ⟨G, h1, h2⟩ := h
          exact ⟨G, h1, .inr h2⟩
      have hk : ∀ j ∈ J, ∃ G, Col S F c j G ∧ (Row S F c i₁ G ∨ ∀ i, ¬ Row S F c i G) := by
        intro j hj
        by_cases h : ∀ G, Col S F c j G → ∃ i, Row S F c i G
        · obtain ⟨G, h1, h2⟩ := hmeet i₁ hi₁ hi₁' j hj h
          exact ⟨G, h2, .inl h1⟩
        · push Not at h
          obtain ⟨G, h1, h2⟩ := h
          exact ⟨G, h1, .inr h2⟩
      choose! r hr1 hr2 using hr
      choose! k hk1 hk2 using hk
      have hcap : (I.image r ∩ J.image k).card ≤ 1 := by
        rw [Finset.card_le_one]
        have : ∀ G ∈ I.image r ∩ J.image k, G = r i₁ := by
          intro G hG
          obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hG
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
          have h3 := hk2 j hj
          rw [h] at h3
          have h4 := h3.resolve_right fun h => h i (hr1 i hi)
          rw [(hr1 i hi).eq h4 (hIS hi).1 (hIS hi).2]
        intro G hG G' hG'
        rw [this G hG, this G' hG']
      have := count r k hr1 hk1
      have := hI3 hcI
      have := hJ3 hdJ
      omega
    · -- each column has a member that is in no row
      push Not at hJ₀
      choose! r hr using hrI
      choose! k hk hk' using hJ₀
      have hcap : I.image r ∩ J.image k = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
        intro G h1 h2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
        exact hk' j hj i (h ▸ hr i hi)
      have h1 := count r k hr hk
      rw [hcap, Finset.card_empty] at h1
      have hp₁ := Finset.card_pos.2 ⟨c, hcS₁⟩
      have hp₂ := Finset.card_pos.2 ⟨d, hdS₂⟩
      rcases hor with h | h
      · have := hI3 h
        omega
      · have := hJ3 h
        omega
  · -- each row has a member that is in no column
    push Not at hI₀
    choose! k hk using hkJ
    choose! r hr hr' using hI₀
    have hcap : I.image r ∩ J.image k = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
      intro G h1 h2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h2
      exact hr' i hi j (h ▸ hk j hj)
    have h1 := count r k hr hk
    rw [hcap, Finset.card_empty] at h1
    have hp₁ := Finset.card_pos.2 ⟨c, hcS₁⟩
    have hp₂ := Finset.card_pos.2 ⟨d, hdS₂⟩
    rcases hor with h | h
    · have := hI3 h
      omega
    · have := hJ3 h
      omega

end CommonCut

section Classes

variable {β : Type*} {v : α → β} {p : α}

/-- `v` divides the points into classes; the least missing point of `G` and some later point of `G`
are in different classes. -/
def MeetsTwo (S : Finset α) (v : α → β) (G : Finset α) : Prop :=
  ∃ g, Mex S G g ∧ ∃ u ∈ G, g < u ∧ v u ≠ v g

/-- A set that can only be linked to members that meet two classes, or be such a member. -/
theorem meetsTwo_of_free (hp : Mex S X p) (hpt : ∃ t ∈ X, p < t)
    (h1 : ∀ t ∈ X, p < t → ∀ m ∈ S, m ≤ p → v t ≠ v m)
    (h2 : ∀ h ∈ S, h ∉ X → ∀ t ∈ X, h < t → ∃ u ∈ X, h < u ∧ v u ≠ v h)
    (hG : G = X ∨ Linked S X G ∨ Linked S G X) : MeetsTwo S v G := by
  rcases hG with rfl | h | h
  · obtain ⟨t, ht, hpt⟩ := hpt
    exact ⟨p, hp, t, ht, hpt, h1 t ht hpt p hp.1 le_rfl⟩
  · obtain ⟨g, hg⟩ := exists_mex h.2
    have := h.2
    rw [hg.low_iff] at this
    push Not at this
    obtain ⟨t, ht, hgt⟩ := this
    have hgX : g ∉ X := fun h' => hg.2.1 (h.1.subset h')
    obtain ⟨u, hu, hgu, hne⟩ := h2 g hg.1 hgX t ht (lt_of_le_of_ne hgt fun h => hgX (h ▸ ht))
    exact ⟨g, hg, u, h.1.subset hu, hgu, hne⟩
  · have := h.2
    rw [hp.low_iff] at this
    push Not at this
    obtain ⟨t, ht, hpt⟩ := this
    have hpG : p ∉ G := fun h' => hp.2.1 (h.1.subset h')
    have hpt : p < t := lt_of_le_of_ne hpt fun h' => hpG (h' ▸ ht)
    obtain ⟨g, hg⟩ := exists_mex (W := G) (S := S) (T := G) fun hl =>
      (hl t ht p hp.1 hpG).not_gt hpt
    have hgp : g ≤ p := not_lt.1 fun h' => hpG (hg.2.2 p hp.1 h')
    exact ⟨g, hg, t, ht, hgp.trans_lt hpt, h1 t (h.1.subset ht) hpt g hg.1 hgp⟩

/-- **Three classes.** If `v` takes at least three values on `S`, at least two members meet two
classes. -/
theorem IsMaximal.exists_two_meetsTwo (hF : IsMaximal S F) {x y z : α} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hxy : v x ≠ v y) (hxz : v x ≠ v z) (hyz : v y ≠ v z) :
    ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ MeetsTwo S v G ∧ MeetsTwo S v H := by
  classical
  have hleast : ∀ T : Finset α, T.Nonempty → ∃ m ∈ T, ∀ y ∈ T, m ≤ y := fun T hT =>
    ⟨T.min' hT, T.min'_mem hT, fun y hy => T.min'_le y hy⟩
  -- the first point `a`, the first point `b` of another class, the first point `d` of a third one
  obtain ⟨a, ha, hamin⟩ := hleast S ⟨x, hx⟩
  obtain ⟨b, hb, hbmin⟩ := hleast (S.filter fun u => v u ≠ v a) (by
    by_cases h : v x = v a
    · exact ⟨y, Finset.mem_filter.2 ⟨hy, fun h' => hxy (h.trans h'.symm)⟩⟩
    · exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩)
  obtain ⟨hbS, hba⟩ := Finset.mem_filter.1 hb
  obtain ⟨d, hd, hdmin⟩ := hleast (S.filter fun u => v u ≠ v a ∧ v u ≠ v b) (by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h3 : ∀ u ∈ S, v u = v a ∨ v u = v b := fun u hu => by
      have := hne hu
      by_contra h
      push Not at h
      exact this h
    rcases h3 x hx with h | h <;> rcases h3 y hy with h' | h' <;> rcases h3 z hz with h'' | h'' <;>
      simp_all)
  obtain ⟨hdS, hda, hdb⟩ := Finset.mem_filter.1 hd
  have below_b : ∀ u ∈ S, u < b → v u = v a := fun u hu hub => by
    by_contra h
    exact (hbmin u (Finset.mem_filter.2 ⟨hu, h⟩)).not_gt hub
  have below_d : ∀ u ∈ S, u < d → v u = v a ∨ v u = v b := fun u hu hud => by
    by_contra h
    push Not at h
    exact (hdmin u (Finset.mem_filter.2 ⟨hu, h⟩)).not_gt hud
  have hab : a < b := lt_of_le_of_ne (hamin b hbS) fun h => hba (h ▸ rfl)
  have hbd : b < d := not_le.1 fun h => by
    rcases h.lt_or_eq with h | h
    · exact hda (below_b d hdS h)
    · exact hdb (h ▸ rfl)
  -- the point `q` before `b`
  obtain ⟨q, hqS, hqb, hqmax⟩ : ∃ q ∈ S, q < b ∧ ∀ u ∈ S, u < b → u ≤ q := by
    have hne : (S.filter (· < b)).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((S.filter (· < b)).max'_mem hne)
    exact ⟨_, h1, h2, fun u hu hub => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hu, hub⟩)⟩
  -- a set `[r) ∪ {e}` is linked to a member that meets two classes, or is one
  have main : ∀ r ∈ S, ∀ e ∈ S, r < e → (∀ m ∈ S, m < e → v e ≠ v m) →
      ∃ G ∈ F, MeetsTwo S v G ∧ (G = insert e (S.filter (· < r)) ∨
        Linked S (insert e (S.filter (· < r))) G ∨ Linked S G (insert e (S.filter (· < r)))) := by
    intro r hr e he hre hve
    set X := insert e (S.filter (· < r)) with hX
    have memX : ∀ {u}, u ∈ X ↔ u = e ∨ u ∈ S ∧ u < r := by simp [hX]
    have hrX : Mex S X r := ⟨hr, fun h => (memX.1 h).elim hre.ne fun h => h.2.false,
      fun m hm hmr => memX.2 (.inr ⟨hm, hmr⟩)⟩
    have hXS : X ⊆ S := fun u hu => (memX.1 hu).elim (fun h => h ▸ he) And.left
    have hfree : ∀ G, G = X ∨ Linked S X G ∨ Linked S G X → MeetsTwo S v G := fun G =>
      meetsTwo_of_free hrX ⟨e, memX.2 (.inl rfl), hre⟩
        (fun t ht hrt m hm hmr => by
          obtain rfl := (memX.1 ht).resolve_right fun h => h.2.not_gt hrt
          exact hve m hm (hmr.trans_lt hre))
        fun h hh hhX t ht hht => by
          have hte : t = e := (memX.1 ht).resolve_right fun h' =>
            hhX (memX.2 (.inr ⟨hh, hht.trans h'.2⟩))
          subst hte
          exact ⟨t, ht, hht, hve h hh hht⟩
    by_cases hXF : X ∈ F
    · exact ⟨X, hXF, hfree X (.inl rfl), .inl rfl⟩
    · obtain ⟨G, hG, h⟩ := hF.cover X hXS hXF
      exact ⟨G, hG, hfree G (.inr h), .inr h⟩
  obtain ⟨G, hG, hG2, hGX⟩ := main q hqS b hbS hqb fun m hm hmb h =>
    hba (h.trans (below_b m hm hmb))
  obtain ⟨H, hH, hH2, hHX⟩ := main b hbS d hdS hbd fun m hm hmd h =>
    (below_d m hm hmd).elim (fun h' => hda (h.trans h')) fun h' => hdb (h.trans h')
  refine ⟨G, hG, H, hH, ?_, hG2, hH2⟩
  rintro rfl
  -- `b ∈ G` and `q ∉ G` from the first set
  have hbG : b ∈ G ∧ q ∉ G := by
    have hqX : q ∉ insert b (S.filter (· < q)) := by simp [hqb.ne]
    rcases hGX with h | h | h
    · exact h ▸ ⟨Finset.mem_insert_self _ _, hqX⟩
    · have hbG := h.1.subset (Finset.mem_insert_self _ _)
      refine ⟨hbG, fun hqG => h.2 fun t ht m hm hmG => ?_⟩
      have hbm : b < m := by
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with h' | h'
        · rcases (hqmax m hm h').lt_or_eq with h'' | h''
          · exact hmG (h.1.subset (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hm, h''⟩)))
          · exact hmG (h'' ▸ hqG)
        · exact hmG (h' ▸ hbG)
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hbm
      · exact ((Finset.mem_filter.1 ht).2.trans hqb).trans hbm
    · refine ⟨?_, fun hq => hqX (h.1.subset hq)⟩
      by_contra hbG
      refine h.2 fun t ht m hm hmX => ?_
      have htq := (Finset.mem_filter.1 ((Finset.mem_insert.1 (h.1.subset ht)).resolve_left
        fun h' => hbG (h' ▸ ht))).2
      exact not_le.1 fun hmt => hmX (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hm, hmt.trans_lt htq⟩))
  -- the second set contains `q` and misses `b`
  have hqX : q ∈ insert d (S.filter (· < b)) :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hqS, hqb⟩)
  have hbX : b ∉ insert d (S.filter (· < b)) := by simp [hbd.ne]
  rcases hHX with h | h | h
  · exact hbG.2 (h ▸ hqX)
  · exact hbG.2 (h.1.subset hqX)
  · exact hbX (h.1.subset hbG.1)

end Classes

end TwoChains
