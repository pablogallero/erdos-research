module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card

/-!
# Maximal families for the `2C₂` problem: removing a point, and splitting

By `TwoChains.Saturated.exists_maxChain` the question "how small is a `2C₂`-saturated family?" is a
question about families `F` of subsets of a linearly ordered finite set `S` that are maximal with

> (P) `T ⊂ W` in `F` implies that every point of `T` lies below every point missing from `W`.

Here `Low S T W` is the conclusion of (P), `Low S W W` says that `W` is an initial segment of `S`,
and `X`, `G` are *linked* if one is strictly inside the other and (P) fails for them. The members
that are not initial segments form `core S F`; the conjecture is that there are at least `|S| - 1`.

* `IsMaximal.exists_removable`: if `core S F` is not empty, there are a point `z`, above the least
  missing point of every member of the core, and a member `G ∋ z` of the core such that `G ∖ {z}` is
  an initial segment, or a member, or linked to a member other than `G`.
* `IsMaximal.exists_erase`: for such a point `z` there is a maximal family on `S ∖ {z}` whose core
  is not larger, and it is smaller by the number of members `G ∋ z` that no free set needs.
* `IsMaximal.exists_split`: if `{v}` and `S ∖ {v}` are in the core, the family splits into maximal
  families on the points below `v` and on the points above `v`, and two members are left over.
* `IsMaximal.mem_of_noLoss`: if removing a point above every least missing point is never a gain,
  the lexicographically least member of the core contains all those points or none of them.

These are steps of an attempt to prove `|F| ≥ 2n` by induction (`notes/two-chains-induction.md`).
That lower bound is **not** proved here.
-/

@[expose] public section

namespace TwoChains

variable {α : Type*} [LinearOrder α] {S T U V W X G : Finset α} {F : Finset (Finset α)} {x : α}

/-- Every point of `T` lies below every point of `S` that is missing from `W`. -/
def Low (S T W : Finset α) : Prop := ∀ t ∈ T, ∀ m ∈ S, m ∉ W → t < m

/-- `T` is strictly inside `W`, and (P) fails for them. -/
def Linked (S T W : Finset α) : Prop := T ⊂ W ∧ ¬ Low S T W

/-- `F` is a maximal family of subsets of `S` with property (P). -/
structure IsMaximal (S : Finset α) (F : Finset (Finset α)) : Prop where
  sub : ∀ W ∈ F, W ⊆ S
  low : ∀ T ∈ F, ∀ W ∈ F, T ⊂ W → Low S T W
  cover : ∀ X ⊆ S, X ∉ F → ∃ G ∈ F, Linked S X G ∨ Linked S G X

/-- `x` is the least point of `S` missing from `W`. -/
def Mex (S W : Finset α) (x : α) : Prop := x ∈ S ∧ x ∉ W ∧ ∀ m ∈ S, m < x → m ∈ W

theorem exists_mex (h : ¬ Low S T W) : ∃ x, Mex S W x := by
  simp only [Low, not_forall] at h
  obtain ⟨t, -, m, hm, hmW, -⟩ := h
  have hne : (S \ W).Nonempty := ⟨m, Finset.mem_sdiff.2 ⟨hm, hmW⟩⟩
  have hx := Finset.mem_sdiff.1 ((S \ W).min'_mem hne)
  refine ⟨(S \ W).min' hne, hx.1, hx.2, fun k hk hlt => ?_⟩
  by_contra hkW
  exact (Finset.min'_le _ _ (Finset.mem_sdiff.2 ⟨hk, hkW⟩)).not_gt hlt

theorem Mex.low_iff (h : Mex S W x) : Low S T W ↔ ∀ t ∈ T, t < x := by
  refine ⟨fun hl t ht => hl t ht x h.1 h.2.1, fun hl t ht m hm hmW => (hl t ht).trans_le ?_⟩
  by_contra hlt
  exact hmW (h.2.2 m hm (not_le.1 hlt))

/-- A set above which something is linked, or below which something is linked, is not an initial
segment. -/
theorem Linked.not_low_right (h : Linked S T W) : ¬ Low S W W := fun hl =>
  h.2 fun t ht => hl t (h.1.subset ht)

theorem Linked.not_low_left (h : Linked S T W) : ¬ Low S T T := fun hl =>
  h.2 fun t ht m hm hmW => hl t ht m hm fun hmT => hmW (h.1.subset hmT)

/-- **A point whose removal is not free.** -/
theorem IsMaximal.exists_removable (hF : IsMaximal S F)
    (hne : ∃ G ∈ F, ¬ Low S G G) :
    ∃ z ∈ S, (∀ G ∈ F, ¬ Low S G G → ∃ m ∈ S, m ∉ G ∧ m < z) ∧
      ∃ G ∈ F, ¬ Low S G G ∧ z ∈ G ∧
        (Low S (G.erase z) (G.erase z) ∨ G.erase z ∈ F ∨
          ∃ G' ∈ F, G' ≠ G ∧ (Linked S (G.erase z) G' ∨ Linked S G' (G.erase z))) := by
  classical
  have hsub := hF.sub
  by_contra hcon
  -- `q` is the largest least-missing point, `A` a member that attains it
  let M := S.filter fun x => ∃ G ∈ F, ¬ Low S G G ∧ Mex S G x
  have hM : M.Nonempty := by
    obtain ⟨G, hG, hl⟩ := hne
    obtain ⟨x, hx⟩ := exists_mex hl
    exact ⟨x, Finset.mem_filter.2 ⟨hx.1, G, hG, hl, hx⟩⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = M.max' hM := ⟨_, rfl⟩
  have hqM : q ∈ M := hqdef ▸ M.max'_mem hM
  obtain ⟨hqS, A, hA, hAl, hAq⟩ := Finset.mem_filter.1 hqM
  have hmax : ∀ G ∈ F, ¬ Low S G G → ∀ x, Mex S G x → x ≤ q := fun G hG hl x hx =>
    hqdef ▸ M.le_max' x (Finset.mem_filter.2 ⟨hx.1, G, hG, hl, hx⟩)
  -- the negation of the statement, for points above `q`
  have H : ∀ z, q < z → ∀ G ∈ F, ¬ Low S G G → z ∈ G →
      ¬ Low S (G.erase z) (G.erase z) ∧ G.erase z ∉ F ∧
        ∀ G' ∈ F, (Linked S (G.erase z) G' ∨ Linked S G' (G.erase z)) → G' = G := by
    intro z hz G hG hl hzG
    refine ⟨fun h => hcon ?_, fun h => hcon ?_, fun G' hG' h => ?_⟩
    all_goals try by_contra hGG
    all_goals try refine hcon ?_
    all_goals
      refine ⟨z, hsub G hG hzG, fun K hK hKl => ?_, G, hG, hl, hzG, ?_⟩
      · obtain ⟨x, hx⟩ := exists_mex hKl
        exact ⟨x, hx.1, hx.2.1, (hmax K hK hKl x hx).trans_lt hz⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨G', hG', hGG, h⟩)
  -- a member other than `A` whose points above `q` are in `A` contains `q` or stays below `q`
  have star : ∀ V ∈ F, V ≠ A → (∀ t ∈ V, q < t → t ∈ A) → q ∉ V → ∀ t ∈ V, t < q := by
    intro V hV hVA hup hqV
    refine hAq.low_iff.1 (hF.low V hV A hA (Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, hVA⟩))
    rcases lt_trichotomy t q with h | rfl | h
    · exact hAq.2.2 t (hsub V hV ht) h
    · exact absurd ht hqV
    · exact hup t ht h
  -- `A` has two points above `q`
  obtain ⟨z, hzA, hqz⟩ : ∃ z ∈ A, q < z := by
    by_contra h
    push Not at h
    exact hAl (hAq.low_iff.2 fun t ht => (h t ht).lt_of_ne fun he => hAq.2.1 (he ▸ ht))
  have hmexer : ∀ z, q < z → Mex S (A.erase z) q := fun z hz =>
    ⟨hqS, fun h => hAq.2.1 (Finset.mem_of_mem_erase h), fun m hm hlt =>
      Finset.mem_erase.2 ⟨(hlt.trans hz).ne, hAq.2.2 m hm hlt⟩⟩
  obtain ⟨z', hz'A, hz'z, hqz'⟩ : ∃ z' ∈ A, z' ≠ z ∧ q < z' := by
    by_contra h
    push Not at h
    refine (H z hqz A hA hAl hzA).1 ((hmexer z hqz).low_iff.2 fun t ht => ?_)
    obtain ⟨htz, htA⟩ := Finset.mem_erase.1 ht
    exact (h t htA htz).lt_of_ne fun he => hAq.2.1 (he ▸ htA)
  obtain ⟨c, d, hcA, hdA, hqc, hcd⟩ : ∃ c d, c ∈ A ∧ d ∈ A ∧ q < c ∧ c < d := by
    rcases lt_or_gt_of_ne hz'z with h | h
    · exact ⟨z', z, hz'A, hzA, hqz', h⟩
    · exact ⟨z, z', hzA, hz'A, hqz, h⟩
  -- a member `W ∋ q` with a point `a` above `q`, inside `A` above `q`, that misses `b ∈ A`
  obtain ⟨W, hW, hWl, hqW, a, haW, hqa, hWA, b, hbA, hqb, hbW⟩ : ∃ W ∈ F, ¬ Low S W W ∧ q ∈ W ∧
      ∃ a ∈ W, q < a ∧ (∀ t ∈ W, q < t → t ∈ A) ∧ ∃ b ∈ A, q < b ∧ b ∉ W := by
    let X := insert q (A.erase c)
    have hcX : c ∉ X := by simp [X, hqc.ne']
    have hdX : d ∈ X := by simp [X, hcd.ne', hdA]
    have hXS : X ⊆ S := Finset.insert_subset hqS ((Finset.erase_subset _ _).trans (hsub A hA))
    have hXq : ∀ m ∈ S, m ≤ q → m ∈ X := fun m hm hle => by
      rcases hle.lt_or_eq with h | rfl
      · exact Finset.mem_insert_of_mem ((hmexer c hqc).2.2 m hm h)
      · exact Finset.mem_insert_self _ _
    have hXl : ¬ Low S X X := fun h => (h d hdX c (hsub A hA hcA) hcX).not_gt hcd
    have big : ∀ K ∈ F, X ⊆ K → ¬ Low S K K → False := fun K hK hXK hKl => by
      obtain ⟨x, hx⟩ := exists_mex hKl
      exact hx.2.1 (hXK (hXq x hx.1 (hmax K hK hKl x hx)))
    obtain ⟨V, hV, h | h⟩ := hF.cover X hXS fun h => big X h subset_rfl hXl
    · exact (big V hV h.1.subset h.not_low_right).elim
    · have hl := h.2
      simp only [Low, not_forall] at hl
      obtain ⟨a, ha, m, hm, hmX, ham⟩ := hl
      have hqa : q < a := (not_le.1 fun hle => hmX (hXq m hm hle)).trans_le (not_lt.1 ham)
      have hcV : c ∉ V := fun hc => hcX (h.1.subset hc)
      have hup : ∀ t ∈ V, q < t → t ∈ A := fun t ht hqt => by
        rcases Finset.mem_insert.1 (h.1.subset ht) with rfl | h'
        · exact absurd hqt (lt_irrefl _)
        · exact Finset.mem_of_mem_erase h'
      refine ⟨V, hV, h.not_low_left, ?_, a, ha, hqa, hup, c, hcA, hqc, hcV⟩
      by_contra hqV
      exact (star V hV (fun he => hcV (he ▸ hcA)) hup hqV a ha).not_gt hqa
  -- the exchange: `Y = (W ∖ {a}) ∪ {b}`
  obtain ⟨x, hx⟩ := exists_mex hWl
  have hxq : x < q := (hmax W hW hWl x hx).lt_of_ne fun he => hx.2.1 (he ▸ hqW)
  obtain ⟨-, hUF, hUu⟩ := H a hqa W hW hWl haW
  have hqU : q ∈ W.erase a := Finset.mem_erase.2 ⟨hqa.ne, hqW⟩
  have hUx : Mex S (W.erase a) x := ⟨hx.1, fun h => hx.2.1 (Finset.mem_of_mem_erase h),
    fun m hm hlt => Finset.mem_erase.2 ⟨(hlt.trans (hxq.trans hqa)).ne, hx.2.2 m hm hlt⟩⟩
  have hbU : b ∉ W.erase a := fun h => hbW (Finset.mem_of_mem_erase h)
  have hab : a ≠ b := fun h => hbW (h ▸ haW)
  let Y := insert b (W.erase a)
  have hUY : W.erase a ⊂ Y := Finset.ssubset_insert hbU
  have hYx : Mex S Y x := ⟨hx.1, fun h => by
      rcases Finset.mem_insert.1 h with h | h
      · exact (hxq.trans hqb).ne h
      · exact hUx.2.1 h, fun m hm hlt => Finset.mem_insert_of_mem (hUx.2.2 m hm hlt)⟩
  have haY : a ∉ Y := by simp [Y, hab]
  have hYF : Y ∉ F := fun h => hbW <| hUu Y h (Or.inl ⟨hUY, fun hl =>
    (hYx.low_iff.1 hl q hqU).not_gt hxq⟩) ▸ Finset.mem_insert_self b _
  obtain ⟨V, hV, h | h⟩ := hF.cover Y (Finset.insert_subset (hsub A hA hbA)
    ((Finset.erase_subset _ _).trans (hsub W hW))) hYF
  · -- `Y` is below `V`: then `W ∖ {a}` is linked to `V`
    obtain ⟨y, hy⟩ := exists_mex h.not_low_right
    have hyq := hmax V hV h.not_low_right y hy
    have := hUu V hV (Or.inl ⟨hUY.trans h.1, fun hl => (hy.low_iff.1 hl q hqU).not_ge hyq⟩)
    exact hbW (this ▸ h.1.subset (Finset.mem_insert_self b _))
  · have haV : a ∉ V := fun ha => haY (h.1.subset ha)
    by_cases hbV : b ∈ V
    · have hVU : V.erase b ⊆ W.erase a := fun t ht => by
        obtain ⟨htb, htV⟩ := Finset.mem_erase.1 ht
        exact (Finset.mem_insert.1 (h.1.subset htV)).resolve_left htb
      have hup : ∀ t ∈ V, q < t → t ∈ A := fun t ht hqt => by
        rcases Finset.mem_insert.1 (h.1.subset ht) with rfl | h'
        · exact hbA
        · exact hWA t (Finset.mem_of_mem_erase h') hqt
      have hqV : q ∈ V := by
        by_contra hqV
        exact (star V hV (fun he => haV (he ▸ hWA a haW hqa)) hup hqV b hbV).not_gt hqb
      have hsW : V.erase b ⊂ W := hVU.trans_ssubset (Finset.erase_ssubset haW)
      have := (H b hqb V hV h.not_low_left hbV).2.2 W hW (Or.inl ⟨hsW, fun hl =>
        (hx.low_iff.1 hl q (Finset.mem_erase.2 ⟨hqb.ne, hqV⟩)).not_gt hxq⟩)
      exact hbW (this ▸ hbV)
    · have hVU : V ⊆ W.erase a := fun t ht =>
        (Finset.mem_insert.1 (h.1.subset ht)).resolve_left fun he => hbV (he ▸ ht)
      have hne : V ≠ W.erase a := fun he => hUF (he ▸ hV)
      have := hUu V hV (Or.inr ⟨Finset.ssubset_iff_subset_ne.2 ⟨hVU, hne⟩, fun hl =>
        h.2 (hYx.low_iff.2 (hUx.low_iff.1 hl))⟩)
      exact haV (this ▸ haW)

/-- The members that are not initial segments of `S`. The initial segments are always members. -/
def core (S : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter fun G => ¬ ∀ t ∈ G, ∀ m ∈ S, m ∉ G → t < m

theorem mem_core : G ∈ core S F ↔ G ∈ F ∧ ¬ Low S G G := by simp [core, Low]

/-- Greedy choice: from a finite set `P` one can choose pairwise unrelated elements so that every
other element is related to a chosen one of at least the same cardinality. -/
theorem exists_greedy (r : Finset α → Finset α → Prop) (hr : ∀ a b, r a b → r b a)
    (P : Finset (Finset α)) : ∃ T ⊆ P, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ r a b) ∧
      ∀ a ∈ P, a ∉ T → ∃ b ∈ T, r a b ∧ a.card ≤ b.card := by
  classical
  induction P using Finset.induction_on_max_value (fun Q : Finset α => OrderDual.toDual Q.card) with
  | empty => exact ⟨∅, by simp⟩
  | insert a P ha hmax ih =>
    obtain ⟨T, hTP, hT, hdom⟩ := ih
    by_cases h : ∃ b ∈ T, r a b
    · obtain ⟨b, hb, hab⟩ := h
      refine ⟨T, hTP.trans (Finset.subset_insert _ _), hT, fun c hc hcT => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ⟨b, hb, hab, OrderDual.toDual_le_toDual.1 (hmax b (hTP hb))⟩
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

/-- `Q` can be added when `z` is removed: it is not an initial segment, not a member, and not
linked to a member that misses `z`. -/
def Free' (S : Finset α) (F : Finset (Finset α)) (z : α) (Q : Finset α) : Prop :=
  Q ⊆ S.erase z ∧ ¬ Low (S.erase z) Q Q ∧ Q ∉ F ∧
    ∀ G ∈ F, z ∉ G → ¬ Linked (S.erase z) Q G ∧ ¬ Linked (S.erase z) G Q

theorem Mex.erase {z : α} (h : Mex S W x) (hz : x < z) : Mex (S.erase z) W x :=
  ⟨Finset.mem_erase.2 ⟨hz.ne, h.1⟩, h.2.1, fun m hm => h.2.2 m (Finset.mem_of_mem_erase hm)⟩

theorem Mex.erase_erase {z : α} (h : Mex S W x) (hz : x < z) : Mex (S.erase z) (W.erase z) x :=
  ⟨Finset.mem_erase.2 ⟨hz.ne, h.1⟩, fun hx => h.2.1 (Finset.mem_of_mem_erase hx), fun m hm hlt =>
    Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hm).1, h.2.2 m (Finset.mem_of_mem_erase hm) hlt⟩⟩

variable {z : α} {Q : Finset α}

/-- Every free set lies inside a member that contains `z`, and (P) fails there. -/
theorem IsMaximal.exists_above (hF : IsMaximal S F) (hzS : z ∈ S)
    (hz : ∀ G ∈ F, ¬ Low S G G → ∃ m ∈ S, m ∉ G ∧ m < z) (hQ : Free' S F z Q) :
    ∃ G ∈ F, ¬ Low S G G ∧ z ∈ G ∧ Q ⊆ G.erase z ∧ ¬ Low (S.erase z) Q (G.erase z) := by
  obtain ⟨hQS, hQl, hQF, hQG⟩ := hQ
  have hzQ : z ∉ Q := fun h => (Finset.mem_erase.1 (hQS h)).1 rfl
  have hQS' : Q ⊆ S := hQS.trans (Finset.erase_subset _ _)
  have mexlt : ∀ G ∈ F, ¬ Low S G G → ∃ y, Mex S G y ∧ y < z := fun G hG hl => by
    obtain ⟨y, hy⟩ := exists_mex hl
    obtain ⟨m, hm, hmG, hmz⟩ := hz G hG hl
    exact ⟨y, hy, (not_lt.1 fun h => hmG (hy.2.2 m hm h)).trans_lt hmz⟩
  obtain ⟨e, he⟩ := exists_mex hQl
  rcases lt_or_gt_of_ne (Finset.mem_erase.1 he.1).1 with hez | hez
  · -- the least missing point of `Q` is below `z`
    have heS : Mex S Q e := ⟨Finset.mem_of_mem_erase he.1, he.2.1, fun m hm hlt =>
      he.2.2 m (Finset.mem_erase.2 ⟨(hlt.trans hez).ne, hm⟩) hlt⟩
    obtain ⟨G, hG, h | h⟩ := hF.cover Q hQS' hQF
    · obtain ⟨y, hy, hyz⟩ := mexlt G hG h.not_low_right
      have hl : ¬ ∀ t ∈ Q, t < y := fun h' => h.2 (hy.low_iff.2 h')
      by_cases hzG : z ∈ G
      · exact ⟨G, hG, h.not_low_right, hzG, fun t ht => Finset.mem_erase.2
          ⟨fun h' => hzQ (h' ▸ ht), h.1.subset ht⟩, fun h' =>
            hl ((hy.erase_erase hyz).low_iff.1 h')⟩
      · exact absurd ⟨h.1, fun h' => hl ((hy.erase hyz).low_iff.1 h')⟩ (hQG G hG hzG).1
    · exact absurd ⟨h.1, fun h' => h.2 (heS.low_iff.2 (he.low_iff.1 h'))⟩
        (hQG G hG fun h' => hzQ (h.1.subset h')).2
  · -- `Q` contains every point below `z`: some member below `Q` would be linked to it
    exfalso
    have hbelow : ∀ m ∈ S, m < z → m ∈ Q := fun m hm hlt =>
      he.2.2 m (Finset.mem_erase.2 ⟨hlt.ne, hm⟩) (hlt.trans hez)
    let X := Q.filter fun t => t < z ∨ e < t
    have hXQ : X ⊆ Q := Finset.filter_subset _ _
    have hXz : Mex S X z := ⟨hzS, fun h => hzQ (hXQ h), fun m hm hlt =>
      Finset.mem_filter.2 ⟨hbelow m hm hlt, Or.inl hlt⟩⟩
    obtain ⟨t, htQ, het⟩ : ∃ t ∈ Q, e < t := by
      by_contra h
      push Not at h
      exact hQl (he.low_iff.2 fun t ht => (h t ht).lt_of_ne fun h' => he.2.1 (h' ▸ ht))
    have hXl : ¬ Low S X X := fun h => (hXz.low_iff.1 h t
      (Finset.mem_filter.2 ⟨htQ, Or.inr het⟩)).not_gt (hez.trans het)
    have big : ∀ K ∈ F, X ⊆ K → ¬ Low S K K → False := fun K hK hXK hKl => by
      obtain ⟨m, hm, hmK, hmz⟩ := hz K hK hKl
      exact hmK (hXK (hXz.2.2 m hm hmz))
    obtain ⟨V, hV, h | h⟩ := hF.cover X (hXQ.trans hQS') fun h => big X h subset_rfl hXl
    · exact big V hV h.1.subset h.not_low_right
    · have hVQ : V ⊆ Q := h.1.subset.trans hXQ
      obtain ⟨m, hm, hmV, hmz⟩ := hz V hV h.not_low_left
      refine (hQG V hV fun h' => hzQ (hVQ h')).2 ⟨Finset.ssubset_iff_subset_ne.2
        ⟨hVQ, fun h' => hmV (h' ▸ hbelow m hm hmz)⟩, fun hl => h.2 (hXz.low_iff.2 fun u hu => ?_)⟩
      rcases (Finset.mem_filter.1 (h.1.subset hu)).2 with h' | h'
      · exact h'
      · exact absurd (he.low_iff.1 hl u hu) h'.not_gt

/-- **Removing a point.** If `z` lies above the least missing point of every member that is not an
initial segment, there is a maximal family on `S ∖ {z}` with at most as many members that are not
initial segments. The members `G ∋ z` with no free set inside `G ∖ {z}` are lost. -/
theorem IsMaximal.exists_erase (hF : IsMaximal S F) (hzS : z ∈ S)
    (hz : ∀ G ∈ F, ¬ Low S G G → ∃ m ∈ S, m ∉ G ∧ m < z) :
    ∃ F', IsMaximal (S.erase z) F' ∧ ∀ B ⊆ core S F, (∀ G ∈ B, z ∈ G ∧ ∀ Q, Free' S F z Q →
      Q ⊆ G.erase z → Low (S.erase z) Q (G.erase z)) →
        (core (S.erase z) F').card + B.card ≤ (core S F).card := by
  classical
  have mono : ∀ {T W : Finset α}, Low S T W → Low (S.erase z) T W := fun h t ht m hm =>
    h t ht m (Finset.mem_of_mem_erase hm)
  let r : Finset α → Finset α → Prop := fun a b => Linked (S.erase z) a b ∨ Linked (S.erase z) b a
  obtain ⟨T, hTP, hT, hdom⟩ := exists_greedy r (fun a b => Or.symm)
    ((S.erase z).powerset.filter (Free' S F z))
  have hTfree : ∀ Q ∈ T, Free' S F z Q := fun Q hQ => (Finset.mem_filter.1 (hTP hQ)).2
  let F' := ((S.erase z).powerset.filter fun Q => Low (S.erase z) Q Q) ∪
    ((core S F).filter fun G => z ∉ G) ∪ T
  have hF'mem : ∀ {Q}, Q ∈ F' ↔ ((Q ⊆ S.erase z ∧ Low (S.erase z) Q Q) ∨
      ((Q ∈ F ∧ ¬ Low S Q Q) ∧ z ∉ Q)) ∨ Q ∈ T := by
    intro Q
    simp only [F', Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, mem_core]
  have hsub : ∀ Q ∈ F, z ∉ Q → Q ⊆ S.erase z := fun Q hQ hzQ t ht =>
    Finset.mem_erase.2 ⟨fun h => hzQ (h ▸ ht), hF.sub Q hQ ht⟩
  refine ⟨F', ⟨fun Q hQ => ?_, fun A hA B hB hAB => ?_, fun X hX hXF' => ?_⟩, fun B hB hBfree => ?_⟩
  · rcases hF'mem.1 hQ with (h | h) | h
    · exact h.1
    · exact hsub Q h.1.1 h.2
    · exact (hTfree Q h).1
  · by_contra hl
    have hlink : Linked (S.erase z) A B := ⟨hAB, hl⟩
    rcases hF'mem.1 hA with (h | h) | h
    · exact hlink.not_low_left h.2
    · rcases hF'mem.1 hB with (h' | h') | h'
      · exact hlink.not_low_right h'.2
      · exact hl (mono (hF.low A h.1.1 B h'.1.1 hAB))
      · exact ((hTfree B h').2.2.2 A h.1.1 h.2).2 hlink
    · rcases hF'mem.1 hB with (h' | h') | h'
      · exact hlink.not_low_right h'.2
      · exact ((hTfree A h).2.2.2 B h'.1.1 h'.2).1 hlink
      · exact hT A h B h' hAB.ne (Or.inl hlink)
  · have h1 : ¬ Low (S.erase z) X X := fun h => hXF' (hF'mem.2 (Or.inl (Or.inl ⟨hX, h⟩)))
    have hzX : z ∉ X := fun h => (Finset.mem_erase.1 (hX h)).1 rfl
    have h2 : X ∉ F := fun h => hXF' (hF'mem.2 (Or.inl (Or.inr ⟨⟨h, fun h' => h1 (mono h')⟩, hzX⟩)))
    by_cases hfree : Free' S F z X
    · obtain ⟨R, hR, h, -⟩ := hdom X
        (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hX, hfree⟩)
        fun h => hXF' (hF'mem.2 (Or.inr h))
      exact ⟨R, hF'mem.2 (Or.inr hR), h⟩
    · have : ∃ G ∈ F, z ∉ G ∧ (Linked (S.erase z) X G ∨ Linked (S.erase z) G X) := by
        by_contra hno
        push Not at hno
        exact hfree ⟨hX, h1, h2, fun G hG hzG => hno G hG hzG⟩
      obtain ⟨G, hG, hzG, h⟩ := this
      have hGl : ¬ Low S G G := fun h' => h.elim (fun h => h.not_low_right (mono h'))
        fun h => h.not_low_left (mono h')
      exact ⟨G, hF'mem.2 (Or.inl (Or.inr ⟨⟨hG, hGl⟩, hzG⟩)), h⟩
  · -- counting: a chosen set determines the member above it
    have hab : ∀ Q : Finset α, ∃ G, Q ∈ T → (G ∈ F ∧ ¬ Low S G G ∧ z ∈ G ∧ Q ⊆ G.erase z ∧
        ¬ Low (S.erase z) Q (G.erase z)) := fun Q => by
      by_cases hQ : Q ∈ T
      · obtain ⟨G, hG, h⟩ := hF.exists_above hzS hz (hTfree Q hQ)
        exact ⟨G, fun _ => ⟨hG, h⟩⟩
      · exact ⟨∅, fun h => absurd h hQ⟩
    choose g hg using hab
    -- a chosen set is the part of `g Q ∖ {z}` up to its largest point
    have hcut : ∀ Q ∈ T, ∀ t ∈ (g Q).erase z, (∃ u ∈ Q, t ≤ u) → t ∈ Q := by
      intro Q hQ
      obtain ⟨hG, hGl, hzG, hQG, hl⟩ := hg Q hQ
      let C := ((g Q).erase z).filter fun t => ∃ u ∈ Q, t ≤ u
      have hQC : Q ⊆ C := fun t ht => Finset.mem_filter.2 ⟨hQG ht, t, ht, le_rfl⟩
      have hCG : C ⊆ (g Q).erase z := Finset.filter_subset _ _
      suffices h : C = Q from fun t ht hu => h ▸ Finset.mem_filter.2 ⟨ht, hu⟩
      by_contra hne
      have hss : Q ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨hQC, fun h => hne h.symm⟩
      -- (P) fails for `Q` and `K` as soon as it fails for `C` and `K`
      have same : ∀ K, ¬ Low (S.erase z) C K → ¬ Low (S.erase z) Q K := fun K hK h => hK
        fun t ht m hm hmK => by
          obtain ⟨u, hu, htu⟩ := (Finset.mem_filter.1 ht).2
          exact htu.trans_lt (h u hu m hm hmK)
      have anti : ∀ {A K K' : Finset α}, K ⊆ K' → Low (S.erase z) A K → Low (S.erase z) A K' :=
        fun h hl t ht m hm hmK => hl t ht m hm fun h' => hmK (h h')
      have hQC' : Linked (S.erase z) Q C := ⟨hss, fun h => hl (anti hCG h)⟩
      have hzC : z ∉ C := fun h => (Finset.mem_erase.1 (hCG h)).1 rfl
      have hfree : Free' S F z C := by
        refine ⟨hCG.trans (Finset.erase_subset_erase _ (hF.sub _ hG)), hQC'.not_low_right,
          fun h => ((hTfree Q hQ).2.2.2 C h hzC).1 hQC', fun K hK hzK => ⟨fun h => ?_, fun h => ?_⟩⟩
        · exact ((hTfree Q hQ).2.2.2 K hK hzK).1 ⟨hss.trans h.1, same K h.2⟩
        · -- a member below `C` is below `g Q`, against (P)
          have hKG : K ⊂ g Q := (h.1.trans_subset hCG).trans (Finset.erase_ssubset hzG)
          exact h.2 fun t ht m hm hmC => by
            by_contra hlt
            have hlow := hF.low K hK _ hG hKG
            obtain ⟨y, hy⟩ := exists_mex hGl
            have hyK := hy.low_iff.1 hlow
            obtain ⟨u, hu, hyu⟩ : ∃ u ∈ Q, y ≤ u := by
              by_contra hno
              push Not at hno
              refine hl fun u hu m hm hmG => (hno u hu).trans_le ?_
              by_contra hmy
              exact hmG (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hm).1,
                hy.2.2 m (Finset.mem_of_mem_erase hm) (not_le.1 hmy)⟩)
            have hmy : m < y := (not_lt.1 hlt).trans_lt (hyK t ht)
            exact hmC (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hm).1,
              hy.2.2 m (Finset.mem_of_mem_erase hm) hmy⟩, u, hu, hmy.le.trans hyu⟩)
      by_cases hCT : C ∈ T
      · exact hT Q hQ C hCT hss.ne (Or.inl hQC')
      · obtain ⟨R, hR, h | h, hcard⟩ := hdom C (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 hfree.1, hfree⟩) hCT
        · exact hT Q hQ R hR (hss.trans h.1).ne (Or.inl ⟨hss.trans h.1, same R h.2⟩)
        · exact (Finset.card_lt_card h.1).not_ge hcard
    have hinj : Set.InjOn g (T : Set (Finset α)) := by
      intro Q hQ R hR hQR
      have key : ∀ Q ∈ T, ∀ R ∈ T, g Q = g R → (∃ u ∈ R, ∀ t ∈ Q, t ≤ u) → Q ⊆ R :=
        fun Q hQ R hR h ⟨u, hu, hQu⟩ t ht =>
          hcut R hR t (h ▸ (hg Q hQ).2.2.2.1 ht) ⟨u, hu, hQu t ht⟩
      have hnested : Q ⊆ R ∨ R ⊆ Q := by
        by_cases h : ∃ u ∈ R, ∀ t ∈ Q, t ≤ u
        · exact Or.inl (key Q hQ R hR hQR h)
        · push Not at h
          refine Or.inr fun u hu => ?_
          obtain ⟨t, ht, hut⟩ := h u hu
          exact hcut Q hQ u (hQR ▸ (hg R hR).2.2.2.1 hu) ⟨t, ht, hut.le⟩
      have no : ∀ Q ∈ T, ∀ R ∈ T, g Q = g R → Q ⊆ R → Q = R := fun Q hQ R hR h hs => by
        by_contra hne
        refine hT Q hQ R hR hne (Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨hs, hne⟩, fun hl => ?_⟩)
        exact (hg Q hQ).2.2.2.2 fun t ht m hm hmG => hl t ht m hm fun hmR =>
          hmG (h ▸ (hg R hR).2.2.2.1 hmR)
      exact hnested.elim (no Q hQ R hR hQR) fun h => (no R hR Q hQ hQR.symm h).symm
    have hcore : core (S.erase z) F' ⊆ ((core S F).filter fun G => z ∉ G) ∪ T := fun Q hQ => by
      obtain ⟨h, hl⟩ := mem_core.1 hQ
      rcases hF'mem.1 h with (h | h) | h
      · exact absurd h.2 hl
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_core.2 h.1, h.2⟩)
      · exact Finset.mem_union_right _ h
    have himg : T.image g ⊆ ((core S F).filter fun G => z ∈ G) \ B := fun G hG => by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hG
      obtain ⟨h1, h2, h3, h4, h5⟩ := hg Q hQ
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨mem_core.2 ⟨h1, h2⟩, h3⟩,
        fun h => h5 ((hBfree _ h).2 Q (hTfree Q hQ) h4)⟩
    have hBsub : B ⊆ (core S F).filter fun G => z ∈ G := fun G hG =>
      Finset.mem_filter.2 ⟨hB hG, (hBfree G hG).1⟩
    have h1 := (Finset.card_le_card hcore).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hBsub] at h2
    have h3 := Finset.card_le_card hBsub
    have h4 := Finset.card_filter_add_card_filter_not (s := core S F) (fun G => z ∈ G)
    omega

theorem Low.of_subset {S' : Finset α} (hS : S' ⊆ S) (h : Low S T W) : Low S' T W :=
  fun t ht m hm => h t ht m (hS hm)

/-- **Splitting.** If `{v}` and `S ∖ {v}` are members (and not initial segments), the other members
lie below `v` or contain every point up to `v`, and they form two independent maximal families. -/
theorem IsMaximal.exists_split {v : α} (hF : IsMaximal S F) (hv : v ∈ S)
    (h1 : {v} ∈ core S F) (h2 : S.erase v ∈ core S F) :
    ∃ F₁ F₂, IsMaximal (S.filter (· < v)) F₁ ∧ IsMaximal (S.filter (v < ·)) F₂ ∧
      (core (S.filter (· < v)) F₁).card + (core (S.filter (v < ·)) F₂).card + 2 ≤
        (core S F).card := by
  classical
  obtain ⟨h1F, h1l⟩ := mem_core.1 h1
  obtain ⟨h2F, h2l⟩ := mem_core.1 h2
  set L := S.filter (· < v) with hL
  set R := S.filter (v < ·) with hR
  have memL : ∀ {t}, t ∈ L ↔ t ∈ S ∧ t < v := Finset.mem_filter
  have memR : ∀ {t}, t ∈ R ↔ t ∈ S ∧ v < t := Finset.mem_filter
  have hLS : L ⊆ S := Finset.filter_subset _ _
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hvL : v ∉ L := fun h => lt_irrefl v (memL.1 h).2
  obtain ⟨l, hl⟩ : ∃ l, l ∈ L := by
    simp only [Low, not_forall] at h1l
    obtain ⟨t, ht, m, hm, hmv, htm⟩ := h1l
    rw [Finset.mem_singleton] at ht hmv
    exact ⟨m, memL.2 ⟨hm, lt_of_le_of_ne (ht ▸ not_lt.1 htm) hmv⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, r ∈ R := by
    simp only [Low, not_forall] at h2l
    obtain ⟨t, ht, m, hm, hmv, htm⟩ := h2l
    have : m = v := by
      by_contra h
      exact hmv (Finset.mem_erase.2 ⟨h, hm⟩)
    exact ⟨t, memR.2 ⟨Finset.mem_of_mem_erase ht,
      lt_of_le_of_ne (this ▸ not_lt.1 htm) (Finset.mem_erase.1 ht).1.symm⟩⟩
  have withv : ∀ G ∈ F, v ∈ G → G = {v} ∨ L ⊆ G := fun G hG hvG => by
    by_cases h : G = {v}
    · exact Or.inl h
    · refine Or.inr fun m hm => ?_
      by_contra hmG
      exact (hF.low _ h1F G hG (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.singleton_subset_iff.2 hvG, fun h' => h h'.symm⟩) v (Finset.mem_singleton_self v)
          m (hLS hm) hmG).not_gt (memL.1 hm).2
  have nov : ∀ G ∈ F, v ∉ G → G = S.erase v ∨ G ⊆ L := fun G hG hvG => by
    by_cases h : G = S.erase v
    · exact Or.inl h
    · refine Or.inr fun t ht => memL.2 ⟨hF.sub G hG ht, ?_⟩
      exact hF.low G hG _ h2F (Finset.ssubset_iff_subset_ne.2 ⟨fun u hu =>
        Finset.mem_erase.2 ⟨fun h' => hvG (h' ▸ hu), hF.sub G hG hu⟩, h⟩) t ht v hv
          (Finset.notMem_erase v S)
  let D := S.filter (· ≤ v)
  have memD : ∀ {t}, t ∈ D ↔ t ∈ S ∧ t ≤ v := Finset.mem_filter
  let F₁ := F.filter (· ⊆ L)
  let F₂ := R.powerset.filter fun Y => D ∪ Y ∈ F
  have mem₁ : ∀ {G}, G ∈ F₁ ↔ G ∈ F ∧ G ⊆ L := Finset.mem_filter
  have mem₂ : ∀ {Y}, Y ∈ F₂ ↔ Y ⊆ R ∧ D ∪ Y ∈ F := by simp [F₂]
  -- a member that contains `D` comes from the second family
  have lift : ∀ G ∈ F, v ∈ G → L ⊆ G → D ∪ G.filter (v < ·) = G := fun G hG hvG hLG => by
    ext t
    simp only [Finset.mem_union, memD, Finset.mem_filter]
    refine ⟨?_, fun ht => ?_⟩
    · rintro (⟨htS, ht⟩ | ⟨ht, -⟩)
      · rcases ht.lt_or_eq with h | rfl
        · exact hLG (memL.2 ⟨htS, h⟩)
        · exact hvG
      · exact ht
    · rcases le_or_gt t v with h | h
      · exact Or.inl ⟨hF.sub G hG ht, h⟩
      · exact Or.inr ⟨ht, h⟩
  have big : ∀ {m Y}, m ∈ S → m ∉ D ∪ Y → m ∈ R := fun {m Y} hm h => memR.2 ⟨hm, not_le.1 fun h' =>
    h (Finset.mem_union_left _ (memD.2 ⟨hm, h'⟩))⟩
  have disj : ∀ {t}, t ∈ R → t ∉ D := fun ht h => (memR.1 ht).2.not_ge (memD.1 h).2
  refine ⟨F₁, F₂, ⟨fun G hG => (mem₁.1 hG).2, fun A hA B hB hAB =>
    (hF.low A (mem₁.1 hA).1 B (mem₁.1 hB).1 hAB).of_subset hLS, fun X hX hXF => ?_⟩,
    ⟨fun Y hY => (mem₂.1 hY).1, fun A hA B hB hAB => ?_, fun Y hY hYF => ?_⟩, ?_⟩
  · -- the first family is maximal
    have hXF' : X ∉ F := fun h => hXF (mem₁.2 ⟨h, hX⟩)
    obtain ⟨G, hG, ⟨hs, hl'⟩ | ⟨hs, hl'⟩⟩ := hF.cover X (hX.trans hLS) hXF'
    all_goals
      simp only [Low, not_forall] at hl'
      obtain ⟨t, ht, m, hm, hmG, htm⟩ := hl'
    · have hmL : m ∈ L := memL.2 ⟨hm, (not_lt.1 htm).trans_lt (memL.1 (hX ht)).2⟩
      have hvG : v ∉ G := fun h => by
        rcases withv G hG h with rfl | h'
        · exact hvL (Finset.mem_singleton.1 (hs.subset ht) ▸ hX ht)
        · exact hmG (h' hmL)
      rcases nov G hG hvG with rfl | h'
      · exact absurd (Finset.mem_erase.2 ⟨(memL.1 hmL).2.ne, hm⟩) hmG
      · exact ⟨G, mem₁.2 ⟨hG, h'⟩, Or.inl ⟨hs, fun h => htm (h t ht m hmL hmG)⟩⟩
    · have hGL := hs.subset.trans hX
      exact ⟨G, mem₁.2 ⟨hG, hGL⟩, Or.inr ⟨hs, fun h => htm (h t ht m
        (memL.2 ⟨hm, (not_lt.1 htm).trans_lt (memL.1 (hGL ht)).2⟩) hmG)⟩⟩
  · -- the second family satisfies (P)
    obtain ⟨hAR, hAF⟩ := mem₂.1 hA
    obtain ⟨hBR, hBF⟩ := mem₂.1 hB
    have hss : D ∪ A ⊂ D ∪ B := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.union_subset_union_right hAB.subset, fun h => ?_⟩
      refine hAB.2 fun t ht => ?_
      exact (Finset.mem_union.1 (h ▸ Finset.mem_union_right D ht)).resolve_left (disj (hBR ht))
    exact fun t ht m hm hmB => hF.low _ hAF _ hBF hss t (Finset.mem_union_right _ ht) m (hRS hm)
      fun h => (Finset.mem_union.1 h).elim (disj hm) hmB
  · -- the second family is maximal
    have hXF : D ∪ Y ∉ F := fun h => hYF (mem₂.2 ⟨hY, h⟩)
    have hXS : D ∪ Y ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (hY.trans hRS)
    have hvD : v ∈ D := memD.2 ⟨hv, le_rfl⟩
    have hLD : L ⊆ D := fun t ht => memD.2 ⟨hLS ht, (memL.1 ht).2.le⟩
    obtain ⟨G, hG, ⟨hs, hl'⟩ | ⟨hs, hl'⟩⟩ := hF.cover _ hXS hXF
    all_goals
      simp only [Low, not_forall] at hl'
      obtain ⟨t, ht, m, hm, hmG, htm⟩ := hl'
    · have hDG : D ⊆ G := Finset.subset_union_left.trans hs.subset
      have hG' := lift G hG (hDG hvD) (hLD.trans hDG)
      have hGR : G.filter (v < ·) ⊆ R := fun u hu =>
        memR.2 ⟨hF.sub G hG (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
      have hmR : m ∈ R := big (Y := G) hm fun h => (Finset.mem_union.1 h).elim (fun h => hmG (hDG h)) hmG
      have htY : t ∈ Y := (Finset.mem_union.1 ht).resolve_left fun h =>
        ((memR.1 hmR).2.trans_le (not_lt.1 htm)).not_ge (memD.1 h).2
      refine ⟨G.filter (v < ·), mem₂.2 ⟨hGR, hG'.symm ▸ hG⟩, Or.inl ⟨Finset.ssubset_iff_subset_ne.2
        ⟨fun u hu => Finset.mem_filter.2 ⟨hs.subset (Finset.mem_union_right _ hu),
          (memR.1 (hY hu)).2⟩, fun h => hs.ne (h ▸ hG')⟩, fun h => ?_⟩⟩
      exact htm (h t htY m hmR fun h' => hmG (Finset.mem_filter.1 h').1)
    · have hmR : m ∈ R := big hm hmG
      have hvt : v < t := (memR.1 hmR).2.trans_le (not_lt.1 htm)
      have hvG : v ∈ G := by
        by_contra h
        rcases nov G hG h with rfl | h'
        · exact hmG (hs.subset (Finset.mem_erase.2 ⟨(memR.1 hmR).2.ne', hm⟩))
        · exact (memL.1 (h' ht)).2.not_gt hvt
      have hLG : L ⊆ G := (withv G hG hvG).resolve_left fun h =>
        hvt.ne' (Finset.mem_singleton.1 (h ▸ ht))
      have hG' := lift G hG hvG hLG
      have hGY : G.filter (v < ·) ⊆ Y := fun u hu => by
        obtain ⟨huG, hu'⟩ := Finset.mem_filter.1 hu
        exact (Finset.mem_union.1 (hs.subset huG)).resolve_left fun h => hu'.not_ge (memD.1 h).2
      refine ⟨G.filter (v < ·), mem₂.2 ⟨hGY.trans hY, hG'.symm ▸ hG⟩,
        Or.inr ⟨Finset.ssubset_iff_subset_ne.2 ⟨hGY, fun h => hs.ne (h ▸ hG').symm⟩, fun h => ?_⟩⟩
      exact htm (h t (Finset.mem_filter.2 ⟨ht, hvt⟩) m hmR
        fun h' => hmG (Finset.mem_union_right _ h'))
  · -- counting
    have c₁ : core L F₁ ⊆ core S F := fun G hG => by
      obtain ⟨h, hl'⟩ := mem_core.1 hG
      exact mem_core.2 ⟨(mem₁.1 h).1, fun h' => hl' (h'.of_subset hLS)⟩
    have c₂ : (core R F₂).image (D ∪ ·) ⊆ core S F := fun G hG => by
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hG
      obtain ⟨h, hl'⟩ := mem_core.1 hY
      exact mem_core.2 ⟨(mem₂.1 h).2, fun h' => hl' fun t ht m hm hmY =>
        h' t (Finset.mem_union_right _ ht) m (hRS hm) fun h'' =>
          (Finset.mem_union.1 h'').elim (disj hm) hmY⟩
    have hvD : v ∈ D := memD.2 ⟨hv, le_rfl⟩
    have hlD : l ∈ D := memD.2 ⟨hLS hl, (memL.1 hl).2.le⟩
    have inj : Set.InjOn (D ∪ ·) (core R F₂ : Set (Finset α)) := fun A hA B hB h => by
      have hAR := (mem₂.1 (mem_core.1 hA).1).1
      have hBR := (mem₂.1 (mem_core.1 hB).1).1
      have h : D ∪ A = D ∪ B := h
      ext t
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · exact (Finset.mem_union.1 (h ▸ Finset.mem_union_right D ht)).resolve_left (disj (hAR ht))
      · exact (Finset.mem_union.1 (h ▸ Finset.mem_union_right D ht)).resolve_left (disj (hBR ht))
    have d₁ : Disjoint (core L F₁) ((core R F₂).image (D ∪ ·)) :=
      Finset.disjoint_left.2 fun G hG hG' => by
        obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 hG'
        exact hvL ((mem₁.1 (mem_core.1 hG).1).2 (Finset.mem_union_left _ hvD))
    have hne : ({v} : Finset α) ≠ S.erase v := fun h =>
      Finset.notMem_erase v S (h ▸ Finset.mem_singleton_self v)
    have d₂ : Disjoint (core L F₁ ∪ (core R F₂).image (D ∪ ·)) {{v}, S.erase v} := by
      refine Finset.disjoint_left.2 fun G hG hG' => ?_
      rcases Finset.mem_union.1 hG with h | h
      · have hGL := (mem₁.1 (mem_core.1 h).1).2
        rcases Finset.mem_insert.1 hG' with rfl | h'
        · exact hvL (hGL (Finset.mem_singleton_self v))
        · rw [Finset.mem_singleton] at h'
          exact (memL.1 (hGL (h' ▸ Finset.mem_erase.2 ⟨(memR.1 hr).2.ne', hRS hr⟩))).2.not_gt
            (memR.1 hr).2
      · obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 h
        rcases Finset.mem_insert.1 hG' with h' | h'
        · exact (memL.1 hl).2.ne (Finset.mem_singleton.1 (h' ▸ Finset.mem_union_left Y hlD))
        · rw [Finset.mem_singleton] at h'
          exact Finset.notMem_erase v S (h' ▸ Finset.mem_union_left Y hvD)
    have hsub := Finset.card_le_card (Finset.union_subset (Finset.union_subset c₁ c₂)
      (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)))
    rwa [Finset.card_union_of_disjoint d₂, Finset.card_union_of_disjoint d₁,
      Finset.card_image_of_injOn inj, Finset.card_pair hne] at hsub

/-- There is no loss at `z`: every member `G ∋ z` that is not an initial segment has a free set
inside `G ∖ {z}` for which (P) fails. -/
def NoLoss (S : Finset α) (F : Finset (Finset α)) (z : α) : Prop :=
  ∀ G ∈ F, ¬ Low S G G → z ∈ G →
    ∃ Q, Free' S F z Q ∧ Q ⊆ G.erase z ∧ ¬ Low (S.erase z) Q (G.erase z)

/-- `z` is above the least missing point of every member that is not an initial segment. -/
def Above (S : Finset α) (F : Finset (Finset α)) (z : α) : Prop :=
  ∀ G ∈ F, ¬ Low S G G → ∃ m ∈ S, m ∉ G ∧ m < z

/-- `W` is the lexicographically least member that is not an initial segment: at the first point
where another one differs from `W`, the other one has the point. -/
def LexLeast (F : Finset (Finset α)) (S W : Finset α) : Prop :=
  ∀ G ∈ F, ¬ Low S G G → G ≠ W → ∃ d ∈ G, d ∉ W ∧ ∀ x < d, x ∈ G ↔ x ∈ W

/-- The lexicographically least member misses the least point of `S`. -/
theorem IsMaximal.exists_bot (hF : IsMaximal S F) (hWl : ¬ Low S W W)
    (hlex : LexLeast F S W) : ∃ b ∈ S, b ∉ W ∧ ∀ x ∈ S, b ≤ x := by
  obtain ⟨c, hc⟩ := exists_mex hWl
  have hne : S.Nonempty := ⟨c, hc.1⟩
  refine ⟨S.min' hne, S.min'_mem hne, fun hbW => ?_, fun x hx => S.min'_le x hx⟩
  set b := S.min' hne with hb
  have hbS : b ∈ S := S.min'_mem hne
  have hle : ∀ x ∈ S, b ≤ x := fun x hx => S.min'_le x hx
  have hall : ∀ G ∈ F, ¬ Low S G G → b ∈ G := fun G hG hGl => by
    by_cases h : G = W
    · exact h ▸ hbW
    · obtain ⟨d, hdG, hdW, hd⟩ := hlex G hG hGl h
      have : b ≠ d := fun h' => hdW (h' ▸ hbW)
      exact (hd b (lt_of_le_of_ne (hle d (hF.sub G hG hdG)) this)).2 hbW
  have hcb : c ≠ b := fun h => hc.2.1 (h ▸ hbW)
  have hXl : ¬ Low S (S.erase b) (S.erase b) := fun h =>
    (h c (Finset.mem_erase.2 ⟨hcb, hc.1⟩) b hbS (Finset.notMem_erase b S)).not_ge (hle c hc.1)
  have hXF : S.erase b ∉ F := fun h => Finset.notMem_erase b S (hall _ h hXl)
  obtain ⟨G, hG, h | h⟩ := hF.cover _ (Finset.erase_subset b S) hXF
  · refine h.not_low_right fun t _ m hm hmG => absurd ?_ hmG
    by_cases hmb : m = b
    · exact hmb ▸ hall G hG h.not_low_right
    · exact h.1.subset (Finset.mem_erase.2 ⟨hmb, hm⟩)
  · exact Finset.notMem_erase b S (h.1.subset (hall G hG h.not_low_left))

/-- The main step for the lexicographically least member `W`: take out `z ∈ W` and put in `y ∉ W`.
Without a loss at `z`, there is a member that misses `z`, contains `y` and agrees with `W` below
`y`. -/
theorem IsMaximal.exists_exchange (hF : IsMaximal S F) (hW : W ∈ F) (hWl : ¬ Low S W W)
    (hlex : LexLeast F S W) (hz : Above S F z) (hn : NoLoss S F z) (hzW : z ∈ W) {y : α}
    (hyS : y ∈ S) (hyW : y ∉ W) (hy : ∃ m ∈ S, m < y) :
    ∃ K ∈ F, ¬ Low S K K ∧ z ∉ K ∧ y ∈ K ∧ (∀ x < y, x ∈ K ↔ x ∈ W) ∧
      ∀ x ∈ K, x ∈ W ∨ x = y ∨ x < z := by
  classical
  obtain ⟨b, hbS, hbW, hb⟩ := hF.exists_bot hWl hlex
  have hzS : z ∈ S := hF.sub W hW hzW
  have hbz : b ≠ z := fun h => hbW (h ▸ hzW)
  have hby : b ≠ y := by
    obtain ⟨m, hm, hmy⟩ := hy
    exact ((hb m hm).trans_lt hmy).ne
  have hbS' : b ∈ S.erase z := Finset.mem_erase.2 ⟨hbz, hbS⟩
  obtain ⟨Q, ⟨hQS, -, hQF, hQ⟩, hQW, hQl⟩ := hn W hW hWl hzW
  obtain ⟨t₀, ht₀⟩ : ∃ t, t ∈ Q := by
    simp only [Low, not_forall] at hQl
    obtain ⟨t, ht, -⟩ := hQl
    exact ⟨t, ht⟩
  -- a member that contains `Q` and misses `z` contains the least point
  have hQb : ∀ H ∈ F, z ∉ H → Q ⊆ H → b ∈ H := fun H hH hzH hQH => by
    by_contra hbH
    have hss : Q ⊂ H := Finset.ssubset_iff_subset_ne.2 ⟨hQH, fun h => hQF (h ▸ hH)⟩
    refine (hQ H hH hzH).1 ⟨hss, fun hl => ?_⟩
    exact (hl t₀ ht₀ b hbS' hbH).not_ge (hb t₀ (Finset.mem_of_mem_erase (hQS ht₀)))
  let Y := insert y (W.erase z ∪ S.filter fun x => x < z ∧ ∀ t ∈ Q, t < x)
  have memY : ∀ {x}, x ∈ Y ↔ x = y ∨ (x ≠ z ∧ x ∈ W) ∨ (x ∈ S ∧ x < z ∧ ∀ t ∈ Q, t < x) := by
    simp [Y]
  have hyz : y ≠ z := fun h => hyW (h ▸ hzW)
  have hzY : z ∉ Y := fun h => by
    rcases memY.1 h with h | h | h
    · exact hyz h.symm
    · exact h.1 rfl
    · exact lt_irrefl z h.2.1
  have hbY : b ∉ Y := fun h => by
    rcases memY.1 h with h | h | h
    · exact hby h
    · exact hbW h.2
    · exact (h.2.2 t₀ ht₀).not_ge (hb t₀ (Finset.mem_of_mem_erase (hQS ht₀)))
  have hWY : ∀ x ∈ W, x ≠ z → x ∈ Y := fun x hx h => memY.2 (Or.inr (Or.inl ⟨h, hx⟩))
  have hQY : Q ⊆ Y := fun x hx =>
    hWY x (Finset.mem_of_mem_erase (hQW hx)) (Finset.mem_erase.1 (hQW hx)).1
  have hYS : Y ⊆ S := fun x hx => by
    rcases memY.1 hx with h | h | h
    · exact h ▸ hyS
    · exact hF.sub W hW h.2
    · exact h.1
  have hYF : Y ∉ F := fun h => hbY (hQb Y h hzY hQY)
  obtain ⟨H, hH, h | h⟩ := hF.cover Y hYS hYF
  · -- nothing covers `Y` from above
    exfalso
    obtain ⟨m, hm, hmH, hmz⟩ := hz H hH h.not_low_right
    by_cases hzH : z ∈ H
    · have hWH : W ⊂ H := Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => by
        by_cases hxz : x = z
        · exact hxz ▸ hzH
        · exact h.1.subset (hWY x hx hxz), fun h' => hyW (h' ▸ h.1.subset (memY.2 (Or.inl rfl)))⟩
      exact (hF.low W hW H hH hWH z hzW m hm hmH).not_gt hmz
    · have hss : Q ⊂ H := (hQY.trans_ssubset h.1)
      have hl : Low (S.erase z) Q H := by
        by_contra hl
        exact (hQ H hH hzH).1 ⟨hss, hl⟩
      exact hmH (h.1.subset (memY.2 (Or.inr (Or.inr ⟨hm, hmz, fun t ht =>
        hl t ht m (Finset.mem_erase.2 ⟨hmz.ne, hm⟩) hmH⟩))))
  · -- a member below `Y`
    have hzH : z ∉ H := fun h' => hzY (h.1.subset h')
    obtain ⟨d, hdH, hdW, hd⟩ := hlex H hH h.not_low_left fun h' => hzH (h' ▸ hzW)
    have hdy : d = y := by
      rcases memY.1 (h.1.subset hdH) with h' | h' | h'
      · exact h'
      · exact absurd h'.2 hdW
      · exact absurd (h.1.subset (hQb H hH hzH fun t ht =>
          (hd t (h'.2.2 t ht)).2 (Finset.mem_of_mem_erase (hQW ht)))) hbY
    subst hdy
    refine ⟨H, hH, h.not_low_left, hzH, hdH, hd, fun x hx => ?_⟩
    rcases memY.1 (h.1.subset hx) with h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'.2
    · exact Or.inr (Or.inr h'.2.1)

/-- Without losses above every `mex`, the lexicographically least member contains all the points
above every `mex` or none of them. -/
theorem IsMaximal.mem_of_noLoss (hF : IsMaximal S F) (hW : W ∈ F) (hWl : ¬ Low S W W)
    (hlex : LexLeast F S W) (hn : ∀ z ∈ S, Above S F z → NoLoss S F z) (hzW : z ∈ W)
    (hz : Above S F z) {w : α} (hwS : w ∈ S) (hw : Above S F w) : w ∈ W := by
  classical
  by_contra hwW
  have hzS : z ∈ S := hF.sub W hW hzW
  have low_pt : ∀ {u}, Above S F u → ∃ m ∈ S, m < u := fun hu => by
    obtain ⟨m, hm, -, h⟩ := hu W hW hWl
    exact ⟨m, hm, h⟩
  rcases lt_trichotomy z w with h | h | h
  · obtain ⟨K, -, -, hzK, -, hK, -⟩ :=
      hF.exists_exchange hW hWl hlex hz (hn z hzS hz) hzW hwS hwW (low_pt hw)
    exact hzK ((hK z h).2 hzW)
  · exact hwW (h ▸ hzW)
  · -- the largest point below `z` that is missing from `W`
    have hne : (S.filter fun x => x ∉ W ∧ x < z).Nonempty :=
      ⟨w, Finset.mem_filter.2 ⟨hwS, hwW, h⟩⟩
    obtain ⟨haS, haW, haz⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    set a := (S.filter fun x => x ∉ W ∧ x < z).max' hne with ha
    have hle : ∀ x ∈ S, x ∉ W → x < z → x ≤ a := fun x hx h1 h2 =>
      Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, h1, h2⟩)
    have haA : Above S F a := fun G hG hGl => by
      obtain ⟨m, hm, hmG, hlt⟩ := hw G hG hGl
      exact ⟨m, hm, hmG, hlt.trans_le (hle w hwS hwW h)⟩
    obtain ⟨K, hKF, hKl, hzK, haK, hK, hKx⟩ :=
      hF.exists_exchange hW hWl hlex hz (hn z hzS hz) hzW haS haW (low_pt haA)
    obtain ⟨Q, ⟨hQS, -, -, hQ⟩, hQK, hQl⟩ := hn a haS haA K hKF hKl haK
    obtain ⟨b, hbS, hbW, hb⟩ := hF.exists_bot hWl hlex
    obtain ⟨t, ht⟩ : ∃ t, t ∈ Q := by
      simp only [Low, not_forall] at hQl
      obtain ⟨t, ht, -⟩ := hQl
      exact ⟨t, ht⟩
    have hQW : Q ⊆ W := fun x hx => by
      obtain ⟨hxa, hxK⟩ := Finset.mem_erase.1 (hQK hx)
      by_contra hxW
      rcases hKx x hxK with h' | h' | h'
      · exact hxW h'
      · exact hxa h'
      · exact hxW ((hK x (lt_of_le_of_ne (hle x (hF.sub K hKF hxK) hxW h') hxa)).1 hxK)
    have hzQ : z ∉ Q := fun h' => hzK (Finset.mem_of_mem_erase (hQK h'))
    have hba : b ≠ a := by
      obtain ⟨m, hm, hma⟩ := low_pt haA
      exact ((hb m hm).trans_lt hma).ne
    refine (hQ W hW haW).1 ⟨Finset.ssubset_iff_subset_ne.2 ⟨hQW, fun h' => hzQ (h' ▸ hzW)⟩,
      fun hl => ?_⟩
    exact (hl t ht b (Finset.mem_erase.2 ⟨hba, hbS⟩) hbW).not_ge
      (hb t (Finset.mem_of_mem_erase (hQS ht)))

end TwoChains
