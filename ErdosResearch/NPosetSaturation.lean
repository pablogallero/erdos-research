module
public import ErdosResearch.PosetSaturationSpan
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Finite

/-!
# Saturated families for the poset `N` have at least `n + 1` members

`N` is the poset `a < c`, `b < c`, `b < d`. This file proves (`exists_pair`) that in an `N`-saturated family of
subsets of `[n]` there are, for every `i`, two members that differ exactly by `i`. So the family has at least
`n + 1` members (`add_one_le_card`). The published lower bound is `(n + 6) / 4` (Ivan and Wang,
arXiv:2511.08965); the published upper bound is `2 n`. It is not claimed that `n + 1` is best possible.

**The proof** (in prose: `paper/n-poset-saturation-draft.md`). A finite poset without `N` that is connected and
has two points is a series sum of two parts (`exists_split`). `GB Q R` says that every new set below `R` that
contains a member of `Q` creates an `N` with `Q`; the dual notion is the same definition in the dual order.
By induction on the size of `Q` (`main`), such a `Q` with sets with and without `i` has, together with `R`,
two sets that differ by `i`. If no set of `Q` with `i` is comparable to one without `i`, these are `R ∖ {i}`
and `R`. Otherwise a component of `Q` has both kinds, it is a series sum, and either the pair lies between the
two parts, or one of the parts is again a smaller family of the same type (`caseA` and its dual).
-/

@[expose] public section

namespace NPoset
variable {α : Type*}

def IsN [PartialOrder α] (a b c d : α) : Prop :=
  a < c ∧ b < c ∧ b < d ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ d ∧ ¬ d ≤ a ∧ ¬ c ≤ d ∧ ¬ d ≤ c

def NF [PartialOrder α] (K : Set α) : Prop := ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ d ∈ K, ¬ IsN a b c d

section order
variable [PartialOrder α] {A B K : Set α}

theorem NF.mono (h : NF B) (hAB : A ⊆ B) : NF A :=
  fun a ha b hb c hc d hd => h a (hAB ha) b (hAB hb) c (hAB hc) d (hAB hd)

theorem NF.dual (h : NF K) : NF (α := αᵒᵈ) K := by
  intro a ha b hb c hc d hd hN
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN
  exact h d hd c hc b hb a ha ⟨h3, h2, h1, h8, h9, h6, h7, h4, h5⟩

theorem nf_single (x : α) : NF ({x} : Set α) := by
  rintro a rfl b rfl c rfl d _ ⟨h, -⟩
  exact lt_irrefl _ h

theorem nf_series (hA : NF A) (hB : NF B) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : NF (A ∪ B) := by
  rintro a ha b hb c hc d hd hN
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hN
  rcases ha with ha | ha
  · have hb' : b ∈ A := hb.resolve_right fun hb => h4 (h a ha b hb).le
    have hd' : d ∈ A := hd.resolve_right fun hd => h6 (h a ha d hd).le
    have hc' : c ∈ A := hc.resolve_right fun hc => h9 (h d hd' c hc).le
    exact hA a ha b hb' c hc' d hd' hN
  · have hb' : b ∈ B := hb.resolve_left fun hb => h5 (h b hb a ha).le
    have hd' : d ∈ B := hd.resolve_left fun hd => h7 (h d hd a ha).le
    have hc' : c ∈ B := hc.resolve_left fun hc => h8 (h c hc d hd').le
    exact hB a ha b hb' c hc' d hd' hN

theorem nf_par (hA : NF A) (hB : NF B) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ a ≤ b ∧ ¬ b ≤ a) : NF (A ∪ B) := by
  rintro a ha b hb c hc d hd hN
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hN
  rcases ha with ha | ha
  · have hc' : c ∈ A := hc.resolve_right fun hc => (h a ha c hc).1 h1.le
    have hb' : b ∈ A := hb.resolve_right fun hb => (h c hc' b hb).2 h2.le
    have hd' : d ∈ A := hd.resolve_right fun hd => (h b hb' d hd).1 h3.le
    exact hA a ha b hb' c hc' d hd' hN
  · have hc' : c ∈ B := hc.resolve_left fun hc => (h c hc a ha).2 h1.le
    have hb' : b ∈ B := hb.resolve_left fun hb => (h b hb c hc').1 h2.le
    have hd' : d ∈ B := hd.resolve_left fun hd => (h d hd b hb').2 h3.le
    exact hB a ha b hb' c hc' d hd' hN

/-- A connected finite poset without `N`, with two points, is a series sum of two parts. -/
theorem exists_split [Finite α] (hK : NF K) (h2 : ∃ x ∈ K, ∃ y ∈ K, x ≠ y)
    (hc : ∀ C ⊆ K, C.Nonempty → (∀ x ∈ C, ∀ y ∈ K, (x ≤ y ∨ y ≤ x) → y ∈ C) → K ⊆ C) :
    ∃ A B : Set α, A ∪ B = K ∧ A.Nonempty ∧ B.Nonempty ∧ ∀ a ∈ A, ∀ b ∈ B, a < b := by
  classical
  have hmax : ∀ z ∈ K, ∃ m, z ≤ m ∧ Maximal (· ∈ K) m := fun z hz => (Set.toFinite K).exists_le_maximal hz
  have hM : ∀ {m m'}, Maximal (· ∈ K) m → Maximal (· ∈ K) m' → m ≤ m' → m = m' :=
    fun hm hm' h => le_antisymm h (hm.2 hm'.1 h)
  let U : α → Set α := fun z => {m | Maximal (· ∈ K) m ∧ z ≤ m}
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := h2
  obtain ⟨y, hy', hymax'⟩ := (Set.toFinite K).toFinset.exists_max_image (fun z => (U z).ncard) ⟨x0, by simpa using hx0⟩
  have hy : y ∈ K := by simpa using hy'
  have hymax : ∀ b ∈ K, (U b).ncard ≤ (U y).ncard := fun b hb => hymax' b (by simpa using hb)
  have hlam : ∀ z ∈ K, ∀ m, m ∈ U z → m ∈ U y → U z ⊆ U y := by
    intro z hz m hmz hmy
    by_contra hnot
    obtain ⟨m2, hm2, hm2'⟩ := Set.not_subset.1 hnot
    have : ¬ U y ⊆ U z := fun hs => by
      have := Set.ncard_lt_ncard (show U y ⊂ U z from ⟨hs, hnot⟩) (Set.toFinite _)
      exact absurd (hymax z hz) (not_le.2 this)
    obtain ⟨m3, hm3, hm3'⟩ := Set.not_subset.1 this
    have e1 : ¬ z ≤ m3 := fun h => hm3' ⟨hm3.1, h⟩
    have e2 : ¬ y ≤ m2 := fun h => hm2' ⟨hm2.1, h⟩
    have e3 : ¬ z ≤ y := fun h => e1 (h.trans hm3.2)
    have e4 : ¬ y ≤ z := fun h => e2 (h.trans hm2.2)
    have e5 : m ≠ m3 := fun h => e1 (h ▸ hmz.2)
    refine hK z hz y hy m hmz.1.1 m3 hm3.1.1 ⟨lt_of_le_of_ne hmz.2 ?_, lt_of_le_of_ne hmy.2 ?_,
      lt_of_le_of_ne hm3.2 ?_, e3, e4, e1, ?_, fun h => e5 (hM hmz.1 hm3.1 h), fun h => e5 (hM hm3.1 hmz.1 h).symm⟩
    · rintro rfl; exact e4 hmy.2
    · rintro rfl; exact e3 hmz.2
    · rintro rfl; exact e5 (hM hm3.1 hmy.1 hmy.2).symm
    · exact fun h => e5 (hM hm3.1 hmz.1 (h.trans hmz.2)).symm
  have hC := hc {z | z ∈ K ∧ U z ⊆ U y} (fun z hz => hz.1) ⟨y, hy, subset_rfl⟩ (by
    rintro x ⟨hx, hxU⟩ z hz (h | h)
    · exact ⟨hz, fun m hm => hxU ⟨hm.1, h.trans hm.2⟩⟩
    · obtain ⟨m, hxm, hm⟩ := hmax x hx
      exact ⟨hz, hlam z hz m ⟨hm, h.trans hxm⟩ (hxU ⟨hm, hxm⟩)⟩)
  have hyall : ∀ m, Maximal (· ∈ K) m → y ≤ m := fun m hm => ((hC hm.1).2 ⟨hm, le_rfl⟩).2
  refine ⟨{a | a ∈ K ∧ ∀ m, Maximal (· ∈ K) m → a < m}, {b | b ∈ K ∧ ¬ ∀ m, Maximal (· ∈ K) m → b < m}, ?_, ?_, ?_, ?_⟩
  · ext z; constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases h' : ∀ m, Maximal (· ∈ K) m → z < m
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · by_cases hym : Maximal (· ∈ K) y
    · have : ∃ x ∈ K, x ≠ y := by
        by_cases h : x0 = y
        · exact ⟨y0, hy0, fun h' => hxy0 (h.trans h'.symm)⟩
        · exact ⟨x0, hx0, h⟩
      obtain ⟨x, hx, hxy⟩ := this
      refine ⟨x, hx, fun m hm => ?_⟩
      obtain ⟨m', hxm, hm'⟩ := hmax x hx
      have e1 := hM hym hm' (hyall m' hm')
      have e2 := hM hym hm (hyall m hm)
      rw [← e2]; exact lt_of_le_of_ne (e1 ▸ hxm) hxy
    · exact ⟨y, hy, fun m hm => lt_of_le_of_ne (hyall m hm) fun h => hym (h ▸ hm)⟩
  · obtain ⟨m, -, hm⟩ := hmax x0 hx0
    exact ⟨m, hm.1, fun h => lt_irrefl _ (h m hm)⟩
  · rintro a ⟨ha, haM⟩ b ⟨hb, hbM⟩
    push Not at hbM
    obtain ⟨m0, hm0, hbm0⟩ := hbM
    obtain ⟨m1, hbm1, hm1⟩ := hmax b hb
    by_cases hb1 : b = m1
    · exact hb1 ▸ haM m1 hm1
    by_cases hb0 : b = m0
    · exact hb0 ▸ haM m0 hm0
    by_contra hab
    have e1 : ¬ b ≤ m0 := fun h => hbm0 (lt_of_le_of_ne h hb0)
    have e2 : ¬ a ≤ b := fun h => (lt_or_eq_of_le h).elim hab fun h => hbm0 (h ▸ haM m0 hm0)
    have e3 : m1 ≠ m0 := fun h => e1 (h ▸ hbm1)
    exact hK b hb a ha m1 hm1.1 m0 hm0.1 ⟨lt_of_le_of_ne hbm1 hb1, haM m1 hm1, haM m0 hm0,
      fun h => hbm0 (lt_of_le_of_lt h (haM m0 hm0)), e2, e1, fun h => hb0 (hM hm0 (by
        have := hm0.2 hb h; exact (le_antisymm h this) ▸ hm0) h).symm,
      fun h => e3 (hM hm1 hm0 h), fun h => e3 (hM hm0 hm1 h).symm⟩

end order

section lattice
variable [Lattice α]

/-- Every new `X` below `R` that contains a member of `Q` makes an `N` with `Q`. -/
def GB (Q : Set α) (R : α) : Prop :=
  (∀ x ∈ Q, x < R) ∧ ∀ X ∉ Q, X < R → (∃ b ∈ Q, b ≤ X) → ¬ NF (Q ∪ {X})

def Pair (e f : α) (Q : Set α) : Prop :=
  ∃ S ∈ Q, ∃ T ∈ Q, S ≤ f ∧ e ≤ T ∧ S ≤ T ∧ T ≤ S ⊔ e ∧ T ⊓ f ≤ S

theorem Pair.mono {e f : α} {Q Q' : Set α} (h : Pair e f Q) (hQ : Q ⊆ Q') : Pair e f Q' := by
  obtain ⟨S, hS, T, hT, h⟩ := h
  exact ⟨S, hQ hS, T, hQ hT, h⟩

variable {e f : α} {Q K A B : Set α}

theorem betw (hAB : A ∪ B = K) (hA : A.Nonempty) (hB : B.Nonempty) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hK : NF K) (hKQ : K ⊆ Q)
    (hin : ∀ X ∉ Q, (∃ b ∈ K, b ≤ X) → (∃ t ∈ K, X ≤ t) → ¬ NF (K ∪ {X}))
    {X : α} (h1 : ∀ a ∈ A, a ≤ X) (h2 : ∀ b ∈ B, X ≤ b) : X ∈ Q := by
  subst hAB
  by_contra hX
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine hin X hX ⟨a, Or.inl ha, h1 a ha⟩ ⟨b, Or.inr hb, h2 b hb⟩ ?_
  have hAX : ∀ a ∈ A, a < X := fun a ha => lt_of_le_of_ne (h1 a ha) fun h => hX (h ▸ hKQ (Or.inl ha))
  have hXB : ∀ b ∈ B, X < b := fun b hb => lt_of_le_of_ne (h2 b hb) fun h => hX (h ▸ hKQ (Or.inr hb))
  have := nf_series (nf_series (hK.mono Set.subset_union_left) (nf_single X) (by
    rintro a ha _ rfl; exact hAX a ha)) (hK.mono Set.subset_union_right) (by
    rintro a (ha | rfl) b hb
    · exact hlt a ha b hb
    · exact hXB b hb)
  refine this.mono ?_
  rintro x ((h | h) | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

theorem caseA (hL : ∀ A : Set α, ∃ s, IsLUB A s) (hG : ∀ A : Set α, ∃ s, IsGLB A s)
    (hne : ¬ e ≤ f) (h1 : ∀ S, S ≤ f → (S ⊔ e) ⊓ f ≤ S) (hef : ∀ x : α, e ≤ x ∨ x ≤ f)
    (hAB : A ∪ B = K) (hB : B.Nonempty) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hK : NF K) (hKQ : K ⊆ Q)
    (hin : ∀ X ∉ Q, (∃ b ∈ K, b ≤ X) → (∃ t ∈ K, X ≤ t) → ¬ NF (K ∪ {X}))
    (hcl : ∀ x ∈ K, ∀ y ∈ Q, (x ≤ y ∨ y ≤ x) → y ∈ K)
    (IH : ∀ (Q' : Set α) (R' : α), Q' ⊂ Q → R' ∈ Q → GB Q' R' → NF Q' → (∃ o ∈ Q', o ≤ f) →
      (∃ t ∈ Q', e ≤ t) → Pair e f Q)
    (ho : ∃ o ∈ K, o ≤ f) (ht : ∃ t ∈ A, e ≤ t) : Pair e f Q := by
  subst hAB
  obtain ⟨t, htA, het⟩ := ht
  obtain ⟨o, hoK, hof⟩ := ho
  have hoA : o ∈ A := hoK.resolve_right fun h => hne ((het.trans (hlt t htA o h).le).trans hof)
  obtain ⟨R, hR⟩ := hG B
  have hAR : ∀ a ∈ A, a ≤ R := fun a ha => hR.2 fun b hb => (hlt a ha b hb).le
  have hRB : ∀ b ∈ B, R ≤ b := fun b hb => hR.1 hb
  have hRQ : R ∈ Q := betw rfl ⟨t, htA⟩ hB hlt hK hKQ hin hAR hRB
  have hRK : R ∈ A ∪ B := hcl t (Or.inl htA) R hRQ (Or.inl (hAR t htA))
  have heR : e ≤ R := het.trans (hAR t htA)
  have hoR : o ≠ R := fun h => hne (heR.trans (h ▸ hof))
  have hA'B' : ∀ a ∈ A \ {R}, ∀ b ∈ B ∪ {R}, a < b := by
    rintro a ⟨ha, haR⟩ b (hb | rfl)
    · exact hlt a ha b hb
    · exact lt_of_le_of_ne (hAR a ha) haR
  have hunion : (A \ {R}) ∪ (B ∪ {R}) = A ∪ B := by
    ext x; constructor
    · rintro (h | h | h)
      · exact Or.inl h.1
      · exact Or.inr h
      · exact h ▸ hRK
    · rintro (h | h)
      · by_cases hx : x = R
        · exact Or.inr (Or.inr hx)
        · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (Or.inl h)
  have hB'K : NF (B ∪ {R}) := hK.mono (hunion ▸ Set.subset_union_right)
  by_cases hA' : ∃ t ∈ A \ {R}, e ≤ t
  · obtain ⟨b, hb⟩ := hB
    refine IH (A \ {R}) R ⟨fun x hx => hKQ (Or.inl hx.1), fun h => ?_⟩ hRQ ⟨fun a ha => hA'B' a ha R (Or.inr rfl), ?_⟩
      (hK.mono fun x hx => Or.inl hx.1) ⟨o, ⟨hoA, hoR⟩, hof⟩ hA'
    · exact lt_irrefl _ (hlt b (h (hKQ (Or.inr hb))).1 b hb)
    · rintro X hX hXR ⟨a, ha, haX⟩ hNF
      have hXK : X ∉ Q := fun h => by
        rcases hcl a (Or.inl ha.1) X h (Or.inl haX) with h | h
        · exact hX ⟨h, hXR.ne⟩
        · exact absurd (hRB X h) hXR.not_ge
      refine hin X hXK ⟨a, Or.inl ha.1, haX⟩ ⟨R, hRK, hXR.le⟩ ?_
      refine (nf_series hNF hB'K ?_).mono ?_
      · rintro x (hx | rfl) b (hb | rfl)
        · exact hA'B' x hx b (Or.inl hb)
        · exact hA'B' x hx _ (Or.inr rfl)
        · exact hXR.trans_le (hRB b hb)
        · exact hXR
      · rw [← hunion]
        rintro x ((h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
  · push Not at hA'
    obtain ⟨S, hS⟩ := hL (A \ {R})
    have hSf : S ≤ f := hS.2 fun a ha => (hef a).resolve_left (hA' a ha)
    have hSR : S ≤ R := hS.2 fun a ha => hAR a ha.1
    have key : ∀ X, S ≤ X → X ≤ R → X ∈ Q := fun X hSX hXR =>
      betw hunion ⟨o, hoA, hoR⟩ ⟨R, Or.inr rfl⟩ hA'B' hK hKQ hin (fun a ha => (hS.1 ha).trans hSX) (by
        rintro b (hb | rfl)
        · exact hXR.trans (hRB b hb)
        · exact hXR)
    exact ⟨S, key S le_rfl hSR, S ⊔ e, key _ le_sup_left (sup_le hSR heR), hSf, le_sup_right, le_sup_left, le_rfl,
      h1 S hSf⟩

theorem GB.dual' {R : α} (h : GB (α := αᵒᵈ) Q R) :
    (∀ x ∈ Q, R < x) ∧ ∀ X ∉ Q, R < X → (∃ b ∈ Q, X ≤ b) → ¬ NF (α := α) (Q ∪ {X}) :=
  ⟨h.1, fun X hX hR hb hN => h.2 X hX hR hb hN.dual⟩

/-- One step of the induction. -/
theorem step [Finite α] (hL : ∀ A : Set α, ∃ s, IsLUB A s) (hG : ∀ A : Set α, ∃ s, IsGLB A s)
    (hne : ¬ e ≤ f) (h1 : ∀ S, S ≤ f → (S ⊔ e) ⊓ f ≤ S) (h2 : ∀ T, e ≤ T → T ≤ (T ⊓ f) ⊔ e)
    (hef : ∀ x : α, e ≤ x ∨ x ≤ f) {R : α} (hQ : NF Q) (hR : GB Q R)
    (IH1 : ∀ (Q' : Set α) (R' : α), Q' ⊂ Q → R' ∈ Q → GB Q' R' → NF Q' → (∃ o ∈ Q', o ≤ f) →
      (∃ t ∈ Q', e ≤ t) → Pair e f Q)
    (IH2 : ∀ (Q' : Set α) (R' : α), Q' ⊂ Q → R' ∈ Q → GB (α := αᵒᵈ) Q' R' → NF Q' → (∃ o ∈ Q', o ≤ f) →
      (∃ t ∈ Q', e ≤ t) → Pair e f Q)
    (ho : ∃ o ∈ Q, o ≤ f) (ht : ∃ t ∈ Q, e ≤ t) : Pair e f (Q ∪ {R}) := by
  by_cases h : ∃ o ∈ Q, ∃ t ∈ Q, o ≤ f ∧ e ≤ t ∧ (o ≤ t ∨ t ≤ o)
  · refine Pair.mono ?_ Set.subset_union_left
    clear ho ht
    obtain ⟨o, hoQ, t, htQ, hof, het, hot⟩ := h
    let K : Set α := {x | x ∈ Q ∧ ∀ C ⊆ Q, (∀ x ∈ C, ∀ y ∈ Q, (x ≤ y ∨ y ≤ x) → y ∈ C) → o ∈ C → x ∈ C}
    have hKQ : K ⊆ Q := fun x hx => hx.1
    have hcl : ∀ x ∈ K, ∀ y ∈ Q, (x ≤ y ∨ y ≤ x) → y ∈ K :=
      fun x hx y hy hxy => ⟨hy, fun C hC hCc hoC => hCc x (hx.2 C hC hCc hoC) y hy hxy⟩
    have hoK : o ∈ K := ⟨hoQ, fun C _ _ h => h⟩
    have htK : t ∈ K := hcl o hoK t htQ hot
    have hK : NF K := hQ.mono hKQ
    obtain ⟨A, B, hAB, hA, hB, hlt⟩ := exists_split hK
      ⟨o, hoK, t, htK, fun h => hne (het.trans (h ▸ hof))⟩ (by
        intro C hCK ⟨c, hc⟩ hCc x hx
        have hCQ : ∀ x ∈ C, ∀ y ∈ Q, (x ≤ y ∨ y ≤ x) → y ∈ C :=
          fun x hx y hy hxy => hCc x hx y (hcl x (hCK hx) y hy hxy) hxy
        by_cases hoC : o ∈ C
        · exact hx.2 C (hCK.trans hKQ) hCQ hoC
        · exact absurd hc ((hCK hc).2 (Q \ C) Set.sdiff_subset (fun x hx y hy hxy =>
            ⟨hy, fun hyC => hx.2 (hCQ y hyC x hx.1 hxy.symm)⟩) ⟨hoQ, hoC⟩).2)
    have hin : ∀ X ∉ Q, (∃ b ∈ K, b ≤ X) → (∃ t ∈ K, X ≤ t) → ¬ NF (K ∪ {X}) := by
      rintro X hX ⟨b, hb, hbX⟩ ⟨t, ht, hXt⟩ hNF
      refine hR.2 X hX (hXt.trans_lt (hR.1 t (hKQ ht))) ⟨b, hKQ hb, hbX⟩ ?_
      refine (nf_par hNF (hQ.mono (Set.sdiff_subset (t := K))) ?_).mono ?_
      · rintro x (hx | rfl) y ⟨hy, hyK⟩
        · exact ⟨fun h => hyK (hcl x hx y hy (Or.inl h)), fun h => hyK (hcl x hx y hy (Or.inr h))⟩
        · exact ⟨fun h => hyK (hcl b hb y hy (Or.inl (hbX.trans h))),
            fun h => hyK (hcl t ht y hy (Or.inr (h.trans hXt)))⟩
      · rintro x (hx | hx)
        · by_cases hxK : x ∈ K
          · exact Or.inl (Or.inl hxK)
          · exact Or.inr ⟨hx, hxK⟩
        · exact Or.inl (Or.inr hx)
    by_cases hc1 : ∃ t ∈ A, e ≤ t
    · exact caseA hL hG hne h1 hef hAB hB hlt hK hKQ hin hcl IH1 ⟨o, hoK, hof⟩ hc1
    by_cases hc2 : ∃ o ∈ B, o ≤ f
    · have hBA : B ∪ A = K := by rw [Set.union_comm]; exact hAB
      have := caseA (α := αᵒᵈ) (e := f) (f := e) (A := B) (B := A) (K := K) (Q := Q) hG hL hne h2
        (fun x => (hef x).symm) hBA hA (fun a ha b hb => hlt b hb a ha) hK.dual hKQ
        (fun X hX hb ht hN => hin X hX ht hb hN.dual) (fun x hx y hy hxy => hcl x hx y hy hxy.symm)
        (fun Q' R' hQ' hR' hG' hN' ho' ht' => by
          obtain ⟨S, hS, T, hT, a1, a2, a3, a4, a5⟩ := IH2 Q' R' hQ' hR' hG' hN'.dual ht' ho'
          exact ⟨T, hT, S, hS, a2, a1, a3, a5, a4⟩) ⟨t, htK, het⟩ hc2
      obtain ⟨T, hT, S, hS, a2, a1, a3, a5, a4⟩ := this
      exact ⟨S, hS, T, hT, a1, a2, a3, a4, a5⟩
    push Not at hc1 hc2
    obtain ⟨S, hS⟩ := hL A
    have hSf : S ≤ f := hS.2 fun a ha => (hef a).resolve_left (hc1 a ha)
    have hSB : ∀ b ∈ B, S ⊔ e ≤ b := fun b hb =>
      sup_le (hS.2 fun a ha => (hlt a ha b hb).le) ((hef b).resolve_right (hc2 b hb))
    exact ⟨S, betw hAB hA hB hlt hK hKQ hin (fun a ha => hS.1 ha) fun b hb => le_sup_left.trans (hSB b hb),
      S ⊔ e, betw hAB hA hB hlt hK hKQ hin (fun a ha => (hS.1 ha).trans le_sup_left) hSB,
      hSf, le_sup_right, le_sup_left, le_rfl, h1 S hSf⟩
  · push Not at h
    obtain ⟨o, hoQ, hof⟩ := ho
    obtain ⟨t, htQ, het⟩ := ht
    have heR : e ≤ R := het.trans (hR.1 t htQ).le
    have hXR : R ⊓ f < R := lt_of_le_of_ne inf_le_left fun h => hne (heR.trans (h ▸ inf_le_right))
    have hX : R ⊓ f ∈ Q := by
      by_contra hX
      refine hR.2 _ hX hXR ⟨o, hoQ, le_inf (hR.1 o hoQ).le hof⟩ ?_
      refine (nf_par (A := {x | x ∈ Q ∧ x ≤ f} ∪ {R ⊓ f}) (B := {x | x ∈ Q ∧ e ≤ x})
        (nf_series (hQ.mono fun x hx => hx.1) (nf_single _) ?_) (hQ.mono fun x hx => hx.1) ?_).mono ?_
      · rintro a ⟨ha, haf⟩ _ rfl
        exact lt_of_le_of_ne (le_inf (hR.1 a ha).le haf) fun h => hX (h ▸ ha)
      · rintro a (⟨ha, haf⟩ | rfl) b ⟨hb, heb⟩
        · exact h a ha b hb haf heb
        · exact ⟨fun h' => (h o hoQ b hb hof heb).1 ((le_inf (hR.1 o hoQ).le hof).trans h'),
            fun h' => hne (heb.trans (h'.trans inf_le_right))⟩
      · rintro x (hx | hx)
        · rcases hef x with h' | h'
          · exact Or.inr ⟨hx, h'⟩
          · exact Or.inl (Or.inl ⟨hx, h'⟩)
        · exact Or.inl (Or.inr hx)
    exact ⟨R ⊓ f, Or.inl hX, R, Or.inr rfl, inf_le_right, heR, inf_le_left, h2 R heR, le_rfl⟩

/-- The induction: a good family with sets on both sides has a pair. -/
theorem main [Finite α] (hL : ∀ A : Set α, ∃ s, IsLUB A s) (hG : ∀ A : Set α, ∃ s, IsGLB A s)
    (hne : ¬ e ≤ f) (h1 : ∀ S, S ≤ f → (S ⊔ e) ⊓ f ≤ S) (h2 : ∀ T, e ≤ T → T ≤ (T ⊓ f) ⊔ e)
    (hef : ∀ x : α, e ≤ x ∨ x ≤ f) (k : ℕ) : ∀ (Q : Set α) (R : α), Q.ncard ≤ k → NF Q →
      (∃ o ∈ Q, o ≤ f) → (∃ t ∈ Q, e ≤ t) →
      (GB Q R → Pair e f (Q ∪ {R})) ∧ (GB (α := αᵒᵈ) Q R → Pair e f (Q ∪ {R})) := by
  induction k with
  | zero =>
    rintro Q R hk - ⟨o, ho, -⟩
    rw [Nat.le_zero, Set.ncard_eq_zero (Set.toFinite Q)] at hk
    exact absurd ho (hk ▸ Set.notMem_empty o)
  | succ k ih =>
    intro Q R hk hQ ho ht
    have hsub : ∀ (Q' : Set α) (R' : α), Q' ⊂ Q → R' ∈ Q → Q' ∪ {R'} ⊆ Q := by
      rintro Q' R' h hR' x (hx | rfl)
      · exact h.1 hx
      · exact hR'
    have hcard : ∀ Q' : Set α, Q' ⊂ Q → Q'.ncard ≤ k := fun Q' h =>
      Nat.le_of_lt_succ ((Set.ncard_lt_ncard h (Set.toFinite Q)).trans_le hk)
    have I1 : ∀ (Q' : Set α) (R' : α), Q' ⊂ Q → R' ∈ Q → GB Q' R' → NF Q' → (∃ o ∈ Q', o ≤ f) →
        (∃ t ∈ Q', e ≤ t) → Pair e f Q := fun Q' R' h hR' hg hn ho ht =>
      ((ih Q' R' (hcard Q' h) hn ho ht).1 hg).mono (hsub Q' R' h hR')
    have I2 : ∀ (Q' : Set α) (R' : α), Q' ⊂ Q → R' ∈ Q → GB (α := αᵒᵈ) Q' R' → NF Q' → (∃ o ∈ Q', o ≤ f) →
        (∃ t ∈ Q', e ≤ t) → Pair e f Q := fun Q' R' h hR' hg hn ho ht =>
      ((ih Q' R' (hcard Q' h) hn ho ht).2 hg).mono (hsub Q' R' h hR')
    refine ⟨fun hR => step hL hG hne h1 h2 hef hQ hR I1 I2 ho ht, fun hR => ?_⟩
    have swap : ∀ {Q'' : Set α}, Pair e f Q'' → Pair (α := αᵒᵈ) f e Q'' := by
      rintro Q'' ⟨S, hS, T, hT, a1, a2, a3, a4, a5⟩
      exact ⟨T, hT, S, hS, a2, a1, a3, a5, a4⟩
    have := step (α := αᵒᵈ) (e := f) (f := e) (Q := Q) (R := R) hG hL hne h2 h1 (fun x => (hef x).symm) hQ.dual hR
      (fun Q' R' h hR' hg hn ho ht => swap (I2 Q' R' h hR' hg hn.dual ht ho))
      (fun Q' R' h hR' hg hn ho ht => swap (I1 Q' R' h hR' hg hn.dual ht ho)) ht ho
    obtain ⟨T, hT, S, hS, a2, a1, a3, a5, a4⟩ := this
    exact ⟨S, hS, T, hT, a1, a2, a3, a4, a5⟩

end lattice

section family
open Finset PosetSaturation

/-- The four points of `N`. -/
inductive NPos
  | a | b | c | d

instance : PartialOrder NPos where
  le x y := x = y ∨ x = .a ∧ y = .c ∨ x = .b ∧ (y = .c ∨ y = .d)
  le_refl _ := Or.inl rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp
  le_antisymm x y := by cases x <;> cases y <;> simp

theorem NPos.le_def (x y : NPos) : x ≤ y ↔ x = y ∨ x = .a ∧ y = .c ∨ x = .b ∧ (y = .c ∨ y = .d) := Iff.rfl

variable {n : ℕ} {F : Finset (Finset (Fin n))}

theorem hasCopy_iff (F : Finset (Finset (Fin n))) :
    HasCopy NPos F ↔ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, IsN a b c d := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h : ∀ x y : NPos, φ x ≤ φ y ↔ x ≤ y := fun x y => φ.le_iff_le
    refine ⟨_, hφ .a, _, hφ .b, _, hφ .c, _, hφ .d, ?_⟩
    simp [IsN, lt_iff_le_not_ge, h, NPos.le_def]
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    let g : NPos → Finset (Fin n) := fun x => match x with
      | .a => a | .b => b | .c => c | .d => d
    refine ⟨OrderEmbedding.ofMapLEIff g fun x y => ?_, fun x => ?_⟩
    · cases x <;> cases y <;>
        simp only [g, NPos.le_def, h1.le, h2.le, h3.le, h1.not_ge, h2.not_ge, h3.not_ge, h4, h5, h6, h7, h8, h9, le_refl] <;>
        simp
    · cases x <;> simp [g, ha, hb, hc, hd]

/-- A set comparable to every member is a member. -/
theorem mem_of_comparable (hF : Saturated NPos F) {X : Finset (Fin n)} (h : ∀ T ∈ F, X ≤ T ∨ T ≤ X) : X ∈ F := by
  by_contra hX
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hN⟩ := (hasCopy_iff _).1 (hF.2 X hX)
  have key : ∀ x ∈ insert X F, ∀ y ∈ insert X F, ¬ x ≤ y → ¬ y ≤ x → x ∈ F := by
    intro x hx y hy h1 h2
    refine (mem_insert.1 hx).resolve_left ?_
    rintro rfl
    rcases mem_insert.1 hy with rfl | hy
    · exact h1 le_rfl
    · exact (h y hy).elim h1 h2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hN
  exact hF.1 ((hasCopy_iff _).2 ⟨a, key a ha b hb h4 h5, b, key b hb a ha h5 h4, c, key c hc d hd h8 h9,
    d, key d hd c hc h9 h8, hN⟩)

/-- **Pairs.** In an `N`-saturated family there are, for every `i`, two members that differ exactly by `i`. -/
theorem exists_pair (hF : Saturated NPos F) (i : Fin n) : ∃ S ∈ F, i ∉ S ∧ insert i S ∈ F := by
  classical
  have h0 : ∅ ∈ F := mem_of_comparable hF fun T _ => Or.inl (empty_subset T)
  have hU : univ ∈ F := mem_of_comparable hF fun T _ => Or.inr (subset_univ T)
  let Q : Set (Finset (Fin n)) := {x | x ∈ F ∧ x ≠ ∅ ∧ x ≠ univ}
  by_cases ho : ∃ o ∈ Q, i ∉ o
  swap
  · push Not at ho
    refine ⟨∅, h0, notMem_empty i, mem_of_comparable hF fun T hT => ?_⟩
    by_cases h1 : T = ∅
    · exact Or.inr (by rw [h1]; exact empty_subset _)
    by_cases h2 : T = univ
    · exact Or.inl (by rw [h2]; exact subset_univ _)
    · exact Or.inl (insert_subset (ho T ⟨hT, h1, h2⟩) (empty_subset _))
  by_cases ht : ∃ t ∈ Q, i ∈ t
  swap
  · push Not at ht
    refine ⟨univ.erase i, mem_of_comparable hF fun T hT => ?_, notMem_erase i _, ?_⟩
    · by_cases h1 : T = ∅
      · exact Or.inr (by rw [h1]; exact empty_subset _)
      by_cases h2 : T = univ
      · exact Or.inl (by rw [h2]; exact subset_univ _)
      · exact Or.inr (subset_erase.2 ⟨subset_univ _, ht T ⟨hT, h1, h2⟩⟩)
    · rwa [insert_erase (mem_univ i)]
  have hin : ∀ x : Finset (Fin n), {i} ≤ x ↔ i ∈ x := fun x => singleton_subset_iff
  have hout : ∀ x : Finset (Fin n), x ≤ univ.erase i ↔ i ∉ x := fun x =>
    ⟨fun h hi => notMem_erase i _ (h hi), fun h => subset_erase.2 ⟨subset_univ _, h⟩⟩
  have hNF : NF Q := fun a ha b hb c hc d hd hN =>
    hF.1 ((hasCopy_iff _).2 ⟨a, ha.1, b, hb.1, c, hc.1, d, hd.1, hN⟩)
  have hGB : GB Q (univ : Finset (Fin n)) := by
    refine ⟨fun x hx => lt_of_le_of_ne (subset_univ x) hx.2.2, ?_⟩
    rintro X hX hXU ⟨b, hb, hbX⟩ hNF'
    have hXF : X ∉ F := fun h => hX ⟨h, fun h' => hb.2.1 (subset_empty.1 (h' ▸ hbX)), hXU.ne⟩
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hN⟩ := (hasCopy_iff _).1 (hF.2 X hXF)
    have key : ∀ x ∈ insert X F, ∀ y : Finset (Fin n), ¬ x ≤ y → ¬ y ≤ x → x ∈ Q ∪ {X} := by
      intro x hx y h1 h2
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl ⟨hx, fun h => h1 (h ▸ empty_subset y), fun h => h2 (h ▸ subset_univ y)⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hN
    exact hNF' a (key a ha b h4 h5) b (key b hb a h5 h4) c (key c hc d h8 h9) d (key d hd c h9 h8) hN
  obtain ⟨o, hoQ, ho⟩ := ho
  obtain ⟨t, htQ, ht⟩ := ht
  obtain ⟨S, hS, T, hT, a1, a2, a3, a4, -⟩ := (main (e := {i}) (f := univ.erase i)
    (fun A => ⟨univ.filter fun x => ∃ a ∈ A, x ∈ a, fun a ha x hx => mem_filter.2 ⟨mem_univ x, a, ha, hx⟩,
      fun u hu x hx => by obtain ⟨a, ha, hxa⟩ := (mem_filter.1 hx).2; exact hu ha hxa⟩)
    (fun A => ⟨univ.filter fun x => ∀ a ∈ A, x ∈ a, fun a ha x hx => (mem_filter.1 hx).2 a ha,
      fun u hu x hx => mem_filter.2 ⟨mem_univ x, fun a ha => hu ha hx⟩⟩)
    (fun h => (hout _).1 h (mem_singleton_self i))
    (fun S hS x hx => by
      have hx' := mem_inter.1 hx
      exact (mem_union.1 hx'.1).resolve_right fun h => (mem_erase.1 hx'.2).1 (mem_singleton.1 h))
    (fun T _ x hx => by
      by_cases h : x = i
      · exact mem_union_right _ (mem_singleton.2 h)
      · exact mem_union_left _ (mem_inter.2 ⟨hx, mem_erase.2 ⟨h, mem_univ x⟩⟩))
    (fun x => by rw [hin, hout]; exact em _) Q.ncard Q univ le_rfl hNF ⟨o, hoQ, (hout o).2 ho⟩
    ⟨t, htQ, (hin t).2 ht⟩).1 hGB
  have hmem : ∀ x ∈ Q ∪ {univ}, x ∈ F := by
    rintro x (hx | rfl)
    · exact hx.1
    · exact hU
  have hST : insert i S = T := by
    refine Subset.antisymm (insert_subset ((hin T).1 a2) a3) fun x hx => ?_
    rcases mem_union.1 (a4 hx) with h | h
    · exact mem_insert_of_mem h
    · exact mem_insert.2 (Or.inl (mem_singleton.1 h))
  exact ⟨S, hmem S hS, (hout S).1 a1, hST ▸ hmem T hT⟩

/-- **The bound.** An `N`-saturated family of subsets of `[n]` has at least `n + 1` members. -/
theorem add_one_le_card (hF : Saturated NPos F) : n + 1 ≤ F.card := by
  classical
  have h0 : ∅ ∈ F := mem_of_comparable hF fun T _ => Or.inl (empty_subset T)
  have h := le_card_add_card_of_forall (F.erase ∅) ∅ fun a ha _ => funext fun i => by
    have hz : ∀ S ∈ F, ∑ j ∈ S, a j = 0 := fun S hS => by
      by_cases h : S = ∅
      · rw [h, sum_empty]
      · exact ha S (mem_erase.2 ⟨h, hS⟩)
    obtain ⟨S, hS, hi, hiS⟩ := exists_pair hF i
    have := hz _ hiS
    rwa [sum_insert hi, hz S hS, add_zero] at this
  rw [card_erase_of_mem h0, card_empty, add_zero] at h
  have := card_pos.2 ⟨_, h0⟩
  omega

end family
end NPoset
