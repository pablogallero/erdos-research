module
public import ErdosResearch.DiamondInteriorTree

/-!
# Interior diamond-saturated families: `3n/2` in the full case

`F` is a diamond-saturated family of subsets of `[n]` without `∅` and `[n]`. The notation is that of
`ErdosResearch.DiamondInteriorTree`: `𝒜`, `𝒵` are the minimal and the maximal members, `ℳ` the
middle sets over the maximal bottoms, `ℋ` the dual of `ℳ`, `W = unc F`, `W' = unc (dual F)`.

The halves `𝒜 ∪ ℳ` and `𝒵 ∪ ℋ` have at least `n + 1 - |W|` and `n + 1 - |W'|` members. If they are
disjoint, `|F| ≥ 2n + 2 - |W| - |W'| + |N|`, where `N` are the members outside both (`count_two`).
The members above one minimal member and those below one maximal member give elements of `N`.

* `three_mul_le_of_full`: `2|F| ≥ 3n - 1` if every maximal member that contains a member of `ℋ`
  contains `W`, and the same for the complements (`Full F` and `Full (dual F)`).

`ErdosResearch.DiamondInteriorTwin` treats the other case.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- `x` is not in the lower half `𝒜 ∪ ℳ` and not in the upper half `𝒵 ∪ ℋ`. -/
def New (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Prop :=
  x ∉ famA F ∪ famM F ∧ xᶜ ∉ famA (dual F) ∪ famM (dual F)

theorem New.dual {x : Finset (Fin n)} (h : New (dual F) x) : New F xᶜ := by
  refine ⟨?_, by rw [compl_compl]; exact h.1⟩
  have := h.2
  rwa [dual_dual] at this

/-- Two disjoint families of new members, on top of the two halves. -/
theorem count_two (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ)
    {𝒩 𝒩' : Finset (Finset (Fin n))} (h𝒩 : 𝒩 ⊆ F) (h𝒩' : 𝒩' ⊆ dual F)
    (hnew : ∀ x ∈ 𝒩, New F x) (hnew' : ∀ x ∈ 𝒩', New (dual F) x)
    (hd : ∀ x ∈ 𝒩, xᶜ ∉ 𝒩') :
    2 * n + 2 + 𝒩.card + 𝒩'.card ≤
      F.card + max 1 (unc F).card + max 1 (unc (dual F)).card := by
  classical
  have h2 : Disjoint 𝒩 (dual 𝒩') :=
    Finset.disjoint_left.2 fun x hx hx' => hd x hx (mem_dual.1 hx')
  have h3 := card_halves_add hiso hdis (𝒩 := 𝒩 ∪ dual 𝒩')
    (Finset.union_subset h𝒩 fun p hp => compl_mem_dual.1 (h𝒩' (mem_dual.1 hp))) fun p hp => by
      rcases Finset.mem_union.1 hp with hp | hp
      · exact hnew p hp
      · have := (hnew' _ (mem_dual.1 hp)).dual
        rwa [compl_compl] at this
  rw [Finset.card_union_of_disjoint h2, card_dual] at h3
  have h4 := card_lower' hF h0
  have h5 := card_lower' hF.dual (by simpa [mem_dual] using h1)
  omega

/-- The new members above `A` when no member of `ℋ` contains `A`: nothing is lost. -/
theorem exists_extra_free (hF : DiamondSaturated F) {A P : Finset (Fin n)} (hA : InA F A)
    (hP : P ∈ F) (hAP : A ⊆ P) (hWP : unc F ⊆ P) (hno : ∀ q, InM (dual F) qᶜ → ¬ A ⊆ q) :
    ∃ 𝒩 ⊆ F, (unc F).card ≤ 𝒩.card + 1 ∧ ∀ p ∈ 𝒩, A ⊆ p ∧ New F p := by
  classical
  have hWA : Disjoint (unc F) A := Finset.disjoint_left.2 fun x hx hxA =>
    (Finset.mem_filter.1 hx).2 ⟨A, mem_famA.2 hA, hxA⟩
  have h1 := card_le_card_nodes hF A (unc F) P hA.1 hP hAP hWP subset_rfl hWA
  have h2 := Finset.pred_card_le_card_erase (s := nodes F A (unc F)) (a := A)
  refine ⟨(nodes F A (unc F)).erase A,
    fun p hp => (mem_nodes.1 (Finset.mem_of_mem_erase hp)).1, by omega, fun p hp => ?_⟩
  obtain ⟨hpA, hp⟩ := Finset.mem_erase.1 hp
  obtain ⟨-, hAp, hVp, hpm⟩ := mem_nodes.1 hp
  refine ⟨hAp, fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.1 h with h | h
    · exact hpA ((mem_famA.1 h).2 A hA.1 hAp).symm
    · exact hVp (unc_subset_of_inM hF (mem_famM.1 h))
  · rcases Finset.mem_union.1 h with h | h
    · exact hpm (mem_maxM_iff.2 (mem_famA.1 h))
    · exact hno p (mem_famM.1 h) hAp

/-- The new members above a member `f` of `ℋ` with no other member of `ℋ` above it. -/
theorem exists_extra_high (hF : DiamondSaturated F) {f z : Finset (Fin n)}
    (hf : InM (dual F) fᶜ) (hmax : ∀ q, InM (dual F) qᶜ → f ⊆ q → q = f) (hz : z ∈ F)
    (hfz : f ⊆ z) (hWz : unc F ⊆ z) :
    ∃ 𝒩 ⊆ F, (unc F).card ≤ 𝒩.card + 1 + (unc F ∩ f).card ∧ ∀ p ∈ 𝒩, f ⊆ p ∧ New F p := by
  classical
  have hfF : f ∈ F := compl_mem_dual.1 hf.1
  have h1 := card_le_card_nodes hF f (unc F \ f) z hfF hz hfz (Finset.sdiff_subset.trans hWz)
    Finset.sdiff_subset Finset.sdiff_disjoint
  have h2 := Finset.pred_card_le_card_erase (s := nodes F f (unc F \ f)) (a := f)
  have h3 := Finset.card_sdiff_add_card_inter (unc F) f
  have hfA : ¬ InA F f := by
    have := not_inA_dual_of_inM hf
    rwa [dual_dual, compl_compl] at this
  refine ⟨(nodes F f (unc F \ f)).erase f,
    fun p hp => (mem_nodes.1 (Finset.mem_of_mem_erase hp)).1, by omega, fun p hp => ?_⟩
  obtain ⟨hpf, hp⟩ := Finset.mem_erase.1 hp
  obtain ⟨-, hfp, hVp, hpm⟩ := mem_nodes.1 hp
  refine ⟨hfp, fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.1 h with h | h
    · exact hpf ((mem_famA.1 h).2 f hfF hfp).symm
    · exact hVp (Finset.sdiff_subset.trans (unc_subset_of_inM hF (mem_famM.1 h)))
  · rcases Finset.mem_union.1 h with h | h
    · exact hpm (mem_maxM_iff.2 (mem_famA.1 h))
    · exact hpf (hmax p (mem_famM.1 h) hfp)

/-- Above a member of `ℋ` there is one with no other member of `ℋ` above it. -/
theorem exists_terminal {q : Finset (Fin n)} (hq : InM (dual F) qᶜ) :
    ∃ f, InM (dual F) fᶜ ∧ q ⊆ f ∧ ∀ q', InM (dual F) q'ᶜ → f ⊆ q' → q' = f := by
  classical
  obtain ⟨f, hqf, hf⟩ := (dual (famM (dual F))).exists_le_maximal
    (mem_dual.2 (mem_famM.2 hq))
  exact ⟨f, mem_famM.1 (mem_dual.1 hf.prop), hqf, fun q' hq' h =>
    le_antisymm (hf.le_of_ge (mem_dual.2 (mem_famM.2 hq')) h) h⟩

/-- Two members of `ℳ` inside one member, with no member inside both. -/
theorem exists_pair_inM (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    ∃ P Q r, InM F P ∧ InM F Q ∧ r ∈ F ∧ P ⊆ r ∧ Q ⊆ r ∧ ∀ X ∈ F, X ⊆ P → ¬ X ⊆ Q := by
  obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA h => h0 (Finset.subset_empty.1 h ▸ hA.1)
  obtain ⟨p, hp, q, hq, r, hr, h⟩ := hB.1
  have hpq : p ∩ q = B := by
    refine hB.2 _ ⟨p, hp, q, hq, r, hr, ?_, ?_, h.2.2⟩
      (Finset.subset_inter h.1.subset h.2.1.subset)
    · exact lt_of_le_of_ne Finset.inter_subset_left
        fun e => h.2.2.2.2.1 (Finset.inter_eq_left.1 e)
    · exact lt_of_le_of_ne Finset.inter_subset_right
        fun e => h.2.2.2.2.2 (Finset.inter_eq_right.1 e)
  exact ⟨p, q, r, ⟨hp, B, hB, q, hq, r, hr, h⟩, ⟨hq, B, hB, p, hp, r, hr, h.swap⟩, hr,
    h.2.2.1.subset, h.2.2.2.1.subset, fun X hX hXp hXq =>
      not_subset_of_isBot hF hB.1 hX (hpq ▸ Finset.subset_inter hXp hXq)⟩

/-- Every maximal member above a member of `ℋ` contains `unc F`. -/
def Full (F : Finset (Finset (Fin n))) : Prop :=
  ∀ T ∈ maxM F, ∀ q, InM (dual F) qᶜ → q ⊆ T → unc F ⊆ T

/-- If `Full F`, a member `f` of `ℋ` gives `|unc F ∩ f|` maximal members that contain no member of
`ℋ`. -/
theorem Full.card_inter_add_leaves_le (hF : DiamondSaturated F) (hfull : Full F)
    {f A : Finset (Fin n)} (hf : InM (dual F) fᶜ) :
    (unc F ∩ f).card + (leaves F A ∅).card ≤ (maxM F).card := by
  classical
  obtain ⟨ζ, hζ, hinj⟩ := exists_miss hF hf
  have h1 : (unc F ∩ f).card ≤ ((maxM F) \ leaves F A ∅).card := by
    refine Finset.card_le_card_of_injOn ζ (fun y hy => ?_) (hinj.mono fun y hy =>
      (Finset.mem_inter.1 (Finset.mem_coe.1 hy)).2)
    obtain ⟨hyW, hyf⟩ := Finset.mem_inter.1 hy
    obtain ⟨h1, h2, -⟩ := hζ y hyf
    refine Finset.mem_sdiff.2 ⟨h1, fun h => ?_⟩
    obtain ⟨-, -, -, q, hq, hqz⟩ := mem_leaves.1 h
    exact h2 (hfull _ h1 q hq hqz hyW)
  have h2 : leaves F A ∅ ⊆ maxM F := fun _ hz => (mem_leaves.1 hz).1
  have h3 := Finset.card_sdiff_add_card_eq_card h2
  omega

theorem card_lt_card_maxM (hF : DiamondSaturated F) {f : Finset (Fin n)}
    (hf : InM (dual F) fᶜ) : f.card + 1 ≤ (maxM F).card := by
  obtain ⟨-, C, hC, _, -, _, -, h⟩ := hf
  have h1 := card_famA_of_maxBot hF.dual hC
  have h2 := Finset.card_lt_card h.1
  rw [Finset.card_compl, Fintype.card_fin] at h2
  rw [card_maxM]
  have := f.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- **The first case**: `Full` for `F` and for the complements. Then `2|F| ≥ 3n - 1`. -/
theorem three_mul_le_of_full (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ)
    (hfull : Full F) (hfull' : Full (dual F)) : 3 * n ≤ 2 * F.card + 1 := by
  classical
  have h0' : ∅ ∉ dual F := by simpa [mem_dual] using h1
  -- `T` contains two members `P₁`, `Q₁` of `ℳ`; `A` lies in two members `f₁`, `f₂` of `ℋ`
  obtain ⟨P, Q, r, hP, hQ, hr, hPr, hQr, hPQ⟩ := exists_pair_inM hF h0
  obtain ⟨p, q, s, hp, hq, hs, hps, hqs, hpq⟩ := exists_pair_inM hF.dual h0'
  obtain ⟨T, hT, hrT⟩ := exists_maxM hr
  have hTm := mem_maxM_iff.1 hT
  obtain ⟨A, hA, hAs⟩ := exists_inA (mem_dual.1 hs)
  -- choose `f`
  obtain ⟨f, hf, hmax, hAf, hfT⟩ : ∃ f, InM (dual F) fᶜ ∧
      (∀ q', InM (dual F) q'ᶜ → f ⊆ q' → q' = f) ∧ A ⊆ f ∧ ¬ f ⊆ T := by
    obtain ⟨f₁, a1, b1, c1⟩ := exists_terminal (F := F) (q := pᶜ) (by rwa [compl_compl])
    obtain ⟨f₂, a2, b2, c2⟩ := exists_terminal (F := F) (q := qᶜ) (by rwa [compl_compl])
    by_cases h : f₁ ⊆ T
    · refine ⟨f₂, a2, c2, (hAs.trans (compl_le_compl hqs)).trans b2, fun h' => ?_⟩
      exact hpq Tᶜ hTm.1 (by simpa using compl_le_compl (b1.trans h))
        (by simpa using compl_le_compl (b2.trans h'))
    · exact ⟨f₁, a1, c1, (hAs.trans (compl_le_compl hps)).trans b1, h⟩
  -- choose `P₀`
  obtain ⟨P₀, hP₀, hmin, hPT, hAP⟩ : ∃ P₀, InM (dual (dual F)) P₀ᶜᶜ ∧
      (∀ q', InM (dual (dual F)) q'ᶜ → P₀ᶜ ⊆ q' → q' = P₀ᶜ) ∧ P₀ ⊆ T ∧ ¬ A ⊆ P₀ := by
    obtain ⟨f₁, a1, b1, c1⟩ := exists_terminal (F := dual F) (q := Pᶜ)
      (by rwa [compl_compl, dual_dual])
    obtain ⟨f₂, a2, b2, c2⟩ := exists_terminal (F := dual F) (q := Qᶜ)
      (by rwa [compl_compl, dual_dual])
    have b1' : f₁ᶜ ⊆ P := by simpa using compl_le_compl b1
    have b2' : f₂ᶜ ⊆ Q := by simpa using compl_le_compl b2
    by_cases h : A ⊆ f₁ᶜ
    · exact ⟨f₂ᶜ, by rwa [compl_compl], by rwa [compl_compl], (b2'.trans hQr).trans hrT,
        fun h' => hPQ A hA.1 (h.trans b1') (h'.trans b2')⟩
    · exact ⟨f₁ᶜ, by rwa [compl_compl], by rwa [compl_compl], (b1'.trans hPr).trans hrT, h⟩
  have hfF : f ∈ F := compl_mem_dual.1 hf.1
  have hP₀F : P₀ᶜ ∈ dual F := compl_mem_dual.1 hP₀.1
  obtain ⟨z, hz, hfz⟩ := exists_maxM hfF
  obtain ⟨z', hz', hPz'⟩ := exists_maxM hP₀F
  obtain ⟨a₁, a₁F, ha₁, pa₁⟩ := exists_extra_high hF hf hmax (mem_maxM.1 hz).1 hfz
    (hfull z hz f hf hfz)
  obtain ⟨b₁, b₁F, hb₁, pb₁⟩ := exists_extra_high hF.dual hP₀ hmin (mem_maxM.1 hz').1 hPz'
    (hfull' z' hz' P₀ᶜ hP₀ hPz')
  obtain ⟨a₂, a₂F, ha₂, pa₂⟩ := exists_extra hF hA hfF hAf (V := unc F ∩ f)
    Finset.inter_subset_right Finset.inter_subset_left
  obtain ⟨b₂, b₂F, hb₂, pb₂⟩ := exists_extra hF.dual hTm hP₀F (compl_le_compl hPT)
    (V := unc (dual F) ∩ P₀ᶜ) Finset.inter_subset_right Finset.inter_subset_left
  have e1 := hfull.card_inter_add_leaves_le hF (A := A) hf
  have e2 := hfull'.card_inter_add_leaves_le hF.dual (A := Tᶜ) hP₀
  have d1 : Disjoint a₁ a₂ := Finset.disjoint_left.2 fun x hx hx' =>
    (pa₂ x hx').1.2 (Finset.inter_subset_right.trans (pa₁ x hx).1)
  have d2 : Disjoint b₁ b₂ := Finset.disjoint_left.2 fun x hx hx' =>
    (pb₂ x hx').1.2 (Finset.inter_subset_right.trans (pb₁ x hx).1)
  have c1 := count_two hF h0 h1 hiso hdis (𝒩 := a₁ ∪ a₂) (𝒩' := b₁)
    (Finset.union_subset a₁F a₂F) b₁F
    (fun x hx => (Finset.mem_union.1 hx).elim (fun h => (pa₁ x h).2) fun h => (pa₂ x h).2)
    (fun x hx => (pb₁ x hx).2) fun x hx hx' => by
      have h2 : x ⊆ P₀ := compl_le_compl_iff_le.1 (pb₁ _ hx').1
      rcases Finset.mem_union.1 hx with h | h
      · exact hAP ((hAf.trans (pa₁ x h).1).trans h2)
      · exact hAP ((pa₂ x h).1.1.trans h2)
  have c2 := count_two hF h0 h1 hiso hdis (𝒩 := a₁) (𝒩' := b₁ ∪ b₂) a₁F
    (Finset.union_subset b₁F b₂F) (fun x hx => (pa₁ x hx).2)
    (fun x hx => (Finset.mem_union.1 hx).elim (fun h => (pb₁ x h).2) fun h => (pb₂ x h).2)
    fun x hx hx' => by
      have h2 := (pa₁ x hx).1
      rcases Finset.mem_union.1 hx' with h | h
      · exact hAP ((hAf.trans h2).trans (compl_le_compl_iff_le.1 (pb₁ _ h).1))
      · exact hfT (h2.trans (compl_le_compl_iff_le.1 (pb₂ _ h).1.1))
  rw [Finset.card_union_of_disjoint d1] at c1
  rw [Finset.card_union_of_disjoint d2] at c2
  have g1 := add_card_maxM_le hF h0 hiso
  have g2 := add_card_famA_le hF h1 hiso
  have g3 := three_mul_add_one_le hF h0 h1
  rw [card_maxM (F := dual F), dual_dual] at e2
  omega

end DiamondSaturation
