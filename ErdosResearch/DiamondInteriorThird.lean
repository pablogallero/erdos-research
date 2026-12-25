module
public import ErdosResearch.DiamondInteriorLinear
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Interior diamond-saturated families have at least `4n/3` members

`F` is a diamond-saturated family of subsets of `[n]` that contains neither `∅` nor `[n]`. Ivan and
Jaffe conjecture `|F| ≥ 2n - c`. This file proves `4n ≤ 3|F|` (`four_mul_le`), with no condition on
`F`. It improves the constant `9/8` of `ErdosResearch.DiamondInteriorLinear` and uses its lemmas.

Notation: `|F| = n + k`; `𝒜` are the minimal members, `𝒵` the maximal ones, `ℳ` the middle sets over
the maximal bottoms, `ℋ` the dual of `ℳ` (middle sets under the minimal tops), `W = unc F` the points
in no minimal member, `W'` the points in all maximal members. A point of `W` is single if there is
only one edge of `F` in its direction.

1. **`ℳ ∩ ℋ` not empty** (`le_of_inM_inM`). Then `|𝒜| + |𝒵| ≥ n + 2`. What is needed besides is a
   bound for the points of a minimal top (`card_top_le`).
2. **`ℳ ∩ ℋ` empty.** The lower half `𝒜 ∪ ℳ` and the upper half `𝒵 ∪ ℋ` are disjoint, with at least
   `n + 1 - max 1 |W|` and `n + 1 - max 1 |W'|` members (`card_lower'`). To make up for `|W|` there
   is a set `𝒢` of at least `|W| - k` more members (`exists_low`): upper ends of the edges of single
   points and, when these are maximal, roots below them. All of them contain all minimal members,
   and none is maximal. The complements give a set `𝒢'` in the same way.
3. **`𝒢` and `𝒢'` have at most two common members** (`card_inter_low`). A common member contains all
   minimal members and lies in all maximal ones (`Trunk`), so it is comparable to every member.
4. **The special case** (`le_of_special`). `𝒢` can meet `ℋ` if a member of `ℋ` contains all minimal
   members. Then every point of `W'` is a point of `W` with two edges, so `|W'|` is small. The clique
   argument of the previous file, with a point of a minimal member left out of the diamond too
   (`Clique.card_le_or`), gives `|W| + |W'| ≤ 2k + 1` or `n ≤ 3k` (`card_unc_add_le_or`).

`card_maxM_le` is not used in the proof: at most `2k` members are maximal.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

theorem mem_maxM_iff {z : Finset (Fin n)} : z ∈ maxM F ↔ InA (dual F) zᶜ := by
  rw [mem_maxM, InA, compl_mem_dual]
  refine and_congr_right fun _ => ⟨fun h X hX hXz => ?_, fun h z' hz' hzz => ?_⟩
  · have := h Xᶜ (mem_dual.1 hX) (by simpa using compl_le_compl hXz)
    rw [← this, compl_compl]
  · exact compl_injective (h z'ᶜ (compl_mem_dual.2 hz') (compl_le_compl hzz))

theorem card_maxM : (maxM F).card = (famA (dual F)).card := by
  rw [← card_dual (famA (dual F))]
  congr 1
  ext z
  rw [mem_maxM_iff, mem_dual, mem_famA]

theorem exists_maxM {p : Finset (Fin n)} (hp : p ∈ F) : ∃ z ∈ maxM F, p ⊆ z := by
  obtain ⟨z, hpz, hz⟩ := F.exists_le_maximal hp
  exact ⟨z, mem_maxM.2 ⟨hz.prop, fun z' h' hle => le_antisymm (hz.le_of_ge h' hle) hle⟩, hpz⟩

/-- A member strictly above `p` on a way down to `p` is not a root. -/
theorem Reach.not_root (hF : DiamondSaturated F) {p q z : Finset (Fin n)} (hp : p ∈ F)
    (h : Reach F p z) (hpq : p ⊂ q) (hqz : q ⊆ z) (hz : z ∈ F) : ¬ Root F q := by
  classical
  intro hq
  obtain ⟨U, hpU, hU⟩ := (F.filter fun U => U ⊂ q).exists_le_maximal
    (Finset.mem_filter.2 ⟨hp, hpq⟩)
  obtain ⟨hUF, hUq⟩ := Finset.mem_filter.1 hU.prop
  obtain ⟨l, hl, hlU, hlF, hlz⟩ := h.next hF hp hUF hpU (hUq.trans_subset hqz)
  have e : insert l U = q := by
    rcases comparable hF hp hlF hq.1 hz (hpU.trans (Finset.subset_insert l U)) hpq.subset hlz hqz
      with h' | h'
    · by_contra hne
      exact hlU (hU.le_of_ge (Finset.mem_filter.2 ⟨hlF, lt_of_le_of_ne h' hne⟩)
        (Finset.subset_insert l U) (Finset.mem_insert_self l U))
    · refine le_antisymm (Finset.insert_subset ?_ hUq.subset) h'
      obtain ⟨x, hx, hxU⟩ := Finset.exists_of_ssubset hUq
      exact (Finset.mem_insert.1 (h' hx)).resolve_right hxU ▸ hx
  exact hq.2 l hl (e ▸ Finset.mem_insert_self l U) (by rwa [← e, Finset.erase_insert hlU])

/-- Two members `insert i X`, `insert j X` do not lie in one member. -/
theorem not_insert_insert (hF : DiamondSaturated F) {X z : Finset (Fin n)} {i j : Fin n}
    (hX : X ∈ F) (hiX : i ∉ X) (hjX : j ∉ X) (hij : i ≠ j) (hi : insert i X ∈ F)
    (hj : insert j X ∈ F) (hz : z ∈ F) (hiz : insert i X ⊆ z) (hjz : insert j X ⊆ z) : False := by
  classical
  rcases comparable hF hX hi hj hz (Finset.subset_insert _ _) (Finset.subset_insert _ _) hiz hjz
    with h | h
  · exact (Finset.mem_insert.1 (h (Finset.mem_insert_self i X))).elim hij hiX
  · exact (Finset.mem_insert.1 (h (Finset.mem_insert_self j X))).elim hij.symm hjX

/-- **The points of a minimal top.** Let `P ⊂ Y` with `P ∈ F` and `unc F ⊆ P`, and suppose that for
each `i ∈ Y` some maximal member contains `Y` without `i`, but not `i`. If `F` has at most `n + k`
members, then `|Y| ≤ k + |𝒟|` for a set `𝒟` of members that are neither minimal nor maximal, have a
common member below, and none of which contains another. -/
theorem card_top_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {P Y : Finset (Fin n)} (hP : P ∈ F) (hPY : P ⊂ Y)
    (hWP : unc F ⊆ P) (hY : ∀ i ∈ Y, ∃ z ∈ maxM F, i ∉ z ∧ Y.erase i ⊆ z) {k : ℕ}
    (hk : F.card ≤ n + k) :
    Y.card ≤ (maxM F).card ∧ ∃ 𝒟 ⊆ F, Y.card ≤ k + 𝒟.card ∧
      (∀ r ∈ 𝒟, r ∉ maxM F ∧ r ∉ famA F) ∧ (∃ A ∈ F, ∀ r ∈ 𝒟, A ⊆ r) ∧
      ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, p ⊆ q → p = q := by
  classical
  obtain ⟨A, hA, hAP⟩ := exists_inA hP
  obtain ⟨y₀, hy₀⟩ : Y.Nonempty := by
    obtain ⟨x, hx, -⟩ := Finset.exists_of_ssubset hPY
    exact ⟨x, hx⟩
  have : Nonempty (Fin n) := ⟨y₀⟩
  choose! ζ hζm hiζ hYζ using hY
  have hinj : Set.InjOn ζ Y := fun i hi j hj e => by
    by_contra hij
    exact hiζ j hj (e ▸ hYζ i hi (Finset.mem_erase.2 ⟨fun h => hij h.symm, hj⟩))
  have hcard : Y.card ≤ (maxM F).card := Finset.card_le_card_of_injOn ζ hζm hinj
  refine ⟨hcard, ?_⟩
  rcases (unc F).eq_empty_or_nonempty with hW | ⟨i₀, hi₀⟩
  · refine ⟨∅, Finset.empty_subset _, ?_, by simp, ⟨A, hA.1, by simp⟩, by simp⟩
    have h2 := card_lower hF h0
    have h3 := card_lower_add_max hiso
    rw [hW, Finset.card_empty] at h2
    rw [card_maxM] at hcard
    rw [Finset.card_empty]
    omega
  have hWY : unc F ⊆ Y := hWP.trans hPY.subset
  have hcount := card_extra hF h0 h1 hi₀
  have hζF : ∀ i ∈ unc F, ζ i ∈ F := fun i hi => (mem_maxM.1 (hζm i (hWY hi))).1
  -- the points outside `unc F`
  have h2 : (Y \ unc F).card ≤ (above F \ famM F).card := by
    refine Finset.card_le_card_of_injOn ζ (fun i hi => ?_)
      (hinj.mono (by exact_mod_cast Finset.sdiff_subset))
    obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
    refine Finset.mem_sdiff.2 ⟨mem_above.2 ⟨(mem_maxM.1 (hζm i hi)).1, fun x hx => hYζ i hi
      (Finset.mem_erase.2 ⟨fun e => hi' (e ▸ hx), hWY hx⟩)⟩, fun h => ?_⟩
    exact not_inA_dual_of_inM (mem_famM.1 h) (mem_maxM_iff.1 (hζm i hi))
  -- the points of `unc F`: go down to a root
  have key : ∀ i ∈ unc F, ∃ r, Root F r ∧ Reach F r (ζ i) := fun i hi => exists_reach _ (hζF i hi)
  choose! ρ hρ hρζ using key
  have hAρ : ∀ i ∈ unc F, A ⊆ ρ i := fun i hi x hx => by
    have hxW : x ∉ unc F := fun h => notMem_of_unc h hA hx
    have : x ∈ ζ i := hYζ i (hWY hi) (Finset.mem_erase.2
      ⟨fun e => hxW (e ▸ hi), hPY.subset (hAP hx)⟩)
    exact (Finset.mem_union.1 ((hρζ i hi).subset_union this)).resolve_right hxW
  have hmin : ∀ i ∈ unc F, ρ i ∉ famA F := fun i hi h => by
    have e : A = ρ i := (mem_famA.1 h).2 A hA.1 (hAρ i hi)
    refine hPY.2 fun x hx => ?_
    by_cases hxW : x ∈ unc F
    · exact hWP hxW
    · have : x ∈ ζ i := hYζ i (hWY hi) (Finset.mem_erase.2 ⟨fun e => hxW (e ▸ hi), hx⟩)
      exact hAP (e ▸ (Finset.mem_union.1 ((hρζ i hi).subset_union this)).resolve_right hxW)
  have hext : ∀ i ∈ unc F, ρ i ∈ extra F := fun i hi =>
    mem_extra.2 ⟨mem_roots.2 ⟨hmin i hi, hρ i hi⟩, fun h => hiζ i (hWY hi)
      ((mem_maxM.1 (hζm i (hWY hi))).2 _ h.2 (hρζ i hi).subset_union ▸
        Finset.mem_union_right _ hi)⟩
  have hWζ : ∀ i ∈ unc F, ∀ l ∈ unc F, l ∉ ζ i → l = i := fun i hi l hl h => by
    by_contra hne
    exact h (hYζ i (hWY hi) (Finset.mem_erase.2 ⟨hne, hWY hl⟩))
  -- the last member below `ζ i` that is also below `ζ j`
  have hbr : ∀ i ∈ unc F, ∀ j ∈ unc F, i ≠ j → ∀ s, s ⊆ ζ j → s ∈ F → ρ i ⊆ s → s ⊆ ζ i →
      ∃ X ∈ F, s ⊆ X ∧ X ⊆ ζ i ∧ X ⊆ ζ j ∧ j ∉ X ∧ insert j X ∈ F ∧ insert j X ⊆ ζ i := by
    intro i hi j hj hij s hsj hs his hsi
    obtain ⟨X, hsX, hX⟩ := (F.filter fun X => X ⊆ ζ i ∧ X ⊆ ζ j).exists_le_maximal
      (Finset.mem_filter.2 ⟨hs, hsi, hsj⟩)
    obtain ⟨hXF, hXi, hXj⟩ := Finset.mem_filter.1 hX.prop
    have hne : X ≠ ζ i := fun e => hij (hinj (hWY hi) (hWY hj)
      ((mem_maxM.1 (hζm i (hWY hi))).2 _ (hζF j hj) (e ▸ hXj)).symm)
    obtain ⟨l, hl, hlX, hlF, hlz⟩ := (hρζ i hi).next hF (hρ i hi).1 hXF (his.trans hsX)
      (lt_of_le_of_ne hXi hne)
    have : l = j := hWζ j hj l hl fun h => hlX (hX.le_of_ge (Finset.mem_filter.2
      ⟨hlF, hlz, Finset.insert_subset h hXj⟩) (Finset.subset_insert l X)
        (Finset.mem_insert_self l X))
    exact ⟨X, hXF, hsX, hXi, hXj, this ▸ hlX, this ▸ hlF, this ▸ hlz⟩
  -- three points do not lead to the same root
  have h3 : ∀ i ∈ unc F, ∀ j ∈ unc F, ∀ l ∈ unc F, i ≠ j → i ≠ l → j ≠ l → ρ i = ρ j →
      ρ i = ρ l → False := by
    intro i hi j hj l hl hij hil hjl e1 e2
    have hF1 := (hρ i hi).1
    obtain ⟨X, hXF, hrX, hXi, hXj, hjX, hjXF, hjXi⟩ := hbr i hi j hj hij (ρ i)
      (e1 ▸ (hρζ j hj).subset) hF1 subset_rfl (hρζ i hi).subset
    obtain ⟨X', hXF', hrX', hXi', hXl', hlX', hlXF', hlXi'⟩ := hbr i hi l hl hil (ρ i)
      (e2 ▸ (hρζ l hl).subset) hF1 subset_rfl (hρζ i hi).subset
    have hz := hζF i hi
    rcases comparable hF hF1 hXF hXF' hz hrX hrX' hXi hXi' with h | h
    · -- then `X ⊆ ζ l`; compare `insert j X` with the way to `ζ l`
      rcases h.eq_or_ssubset with e | h
      · subst e
        exact not_insert_insert hF hXF hjX hlX' hjl hjXF hlXF' hz hjXi hlXi'
      · -- `insert j X ⊆ X' ⊆ ζ l`, and the way to `ζ j` leaves `X` through `i`
        obtain ⟨V, hVF, hrV, hVj, hVi, hiV, hiVF, hiVj⟩ := hbr j hj i hi hij.symm X hXi hXF
          (e1 ▸ hrX) hXj
        have hjV : j ∉ V := fun h => hiζ j (hWY hj) (hVj h)
        have hVX : V = X := by
          rcases comparable hF hXF hVF hjXF hz hrV (Finset.subset_insert _ _) hVi hjXi with h' | h'
          · refine le_antisymm (fun x hx => ?_) hrV
            exact (Finset.mem_insert.1 (h' hx)).resolve_left fun e => hjV (e ▸ hx)
          · exact absurd (h' (Finset.mem_insert_self j X)) hjV
        subst hVX
        have hXl := h.subset.trans hXl'
        refine not_insert_insert hF hXF hiV hjX hij hiVF hjXF (hζF l hl)
          (Finset.insert_subset ?_ hXl) (Finset.insert_subset ?_ hXl)
        · by_contra hc; exact hil (hWζ l hl i hi hc)
        · by_contra hc; exact hjl (hWζ l hl j hj hc)
    · rcases h.eq_or_ssubset with e | h
      · subst e
        exact not_insert_insert hF hXF' hjX hlX' hjl hjXF hlXF' hz hjXi hlXi'
      · obtain ⟨V, hVF, hrV, hVl, hVi, hiV, hiVF, hiVl⟩ := hbr l hl i hi hil.symm X' hXi' hXF'
          (e2 ▸ hrX') hXl'
        have hlV : l ∉ V := fun h => hiζ l (hWY hl) (hVl h)
        have hVX : V = X' := by
          rcases comparable hF hXF' hVF hlXF' hz hrV (Finset.subset_insert _ _) hVi hlXi'
            with h' | h'
          · refine le_antisymm (fun x hx => ?_) hrV
            exact (Finset.mem_insert.1 (h' hx)).resolve_left fun e => hlV (e ▸ hx)
          · exact absurd (h' (Finset.mem_insert_self l X')) hlV
        subst hVX
        have hXj' := h.subset.trans hXj
        refine not_insert_insert hF hXF' hiV hlX' hil hiVF hlXF' (hζF j hj)
          (Finset.insert_subset ?_ hXj') (Finset.insert_subset ?_ hXj')
        · by_contra hc; exact hij (hWζ j hj i hi hc)
        · by_contra hc; exact hjl (hWζ j hj l hl hc).symm
  set 𝒟 := ((unc F).image ρ).filter fun r => ∃ i ∈ unc F, ∃ j ∈ unc F, i ≠ j ∧ ρ i = r ∧ ρ j = r
    with h𝒟
  have h4 : (unc F).card ≤ ((unc F).image ρ).card + 𝒟.card := by
    rw [Finset.card_eq_sum_card_image ρ (unc F), h𝒟, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h
    · by_contra hc
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
      rw [Finset.mem_filter] at ha hb hc
      exact h3 a ha.1 b hb.1 c hc.1 hab hac hbc (ha.2.trans hb.2.symm) (ha.2.trans hc.2.symm)
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      exact h ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
  have h5 : ((unc F).image ρ).card ≤ (extra F).card :=
    Finset.card_le_card (Finset.image_subset_iff.2 hext)
  have h6 := Finset.card_sdiff_add_card_eq_card hWY
  refine ⟨𝒟, fun r hr => ?_, by omega, fun r hr => ?_, ⟨A, hA.1, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨-, i, hi, -, -, -, rfl, -⟩ := Finset.mem_filter.1 hr
    exact (hρ i hi).1
  · obtain ⟨-, i, hi, j, hj, hij, rfl, e⟩ := Finset.mem_filter.1 hr
    refine ⟨fun h => hij (hinj (hWY hi) (hWY hj) ?_), hmin i hi⟩
    exact ((mem_maxM.1 h).2 _ (hζF i hi) (hρζ i hi).subset).trans
      ((mem_maxM.1 h).2 _ (hζF j hj) (e ▸ (hρζ j hj).subset)).symm
  · obtain ⟨-, i, hi, -, -, -, rfl, -⟩ := Finset.mem_filter.1 hr
    exact hAρ i hi
  · intro p hp q hq hpq
    by_contra hne
    obtain ⟨-, i, hi, -, -, -, rfl, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, j, hj, l, hl, hjl, rfl, e⟩ := Finset.mem_filter.1 hq
    have hF1 := (hρ i hi).1
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hil : i ≠ l := fun h => hne (h ▸ e)
    have hqj := (hρζ j hj).subset
    have hql : ρ j ⊆ ζ l := e ▸ (hρζ l hl).subset
    have hz := hζF i hi
    obtain ⟨V, hVF, hrV, hVi, hVj, hjV, hjVF, hjVi⟩ := hbr i hi j hj hij (ρ i) (hpq.trans hqj) hF1
      subset_rfl (hρζ i hi).subset
    obtain ⟨U, hUF, hrU, hUi, hUl, hlU, hlUF, hlUi⟩ := hbr i hi l hl hil (ρ i) (hpq.trans hql) hF1
      subset_rfl (hρζ i hi).subset
    have hno : ∀ X ∈ F, X ⊆ ζ i → ¬ ρ j ⊆ X := fun X _ hXi h =>
      (hρζ i hi).not_root hF hF1 (lt_of_le_of_ne hpq hne) (h.trans hXi) hz (hρ j hj)
    have hVq : V ⊆ ρ j := (comparable hF hF1 hVF (hρ j hj).1 (hζF j hj) hrV hpq hVj hqj).resolve_right
      (hno V hVF hVi)
    have hUq : U ⊆ ρ j := (comparable hF hF1 hUF (hρ j hj).1 (hζF l hl) hrU hpq hUl hql).resolve_right
      (hno U hUF hUi)
    have hjq : j ∉ ρ j := fun h => hiζ j (hWY hj) (hqj h)
    have hlq : l ∉ ρ j := fun h => hiζ l (hWY hl) (hql h)
    rcases comparable hF hF1 hVF hUF hz hrV hrU hVi hUi with h | h
    · rcases comparable hF hVF hjVF hUF hz (Finset.subset_insert _ _) h hjVi hUi with h' | h'
      · exact hjq (hUq (h' (Finset.mem_insert_self j V)))
      · have : U = V := le_antisymm (fun x hx => (Finset.mem_insert.1 (h' hx)).resolve_left
          fun e' => hjq (hUq (e' ▸ hx))) h
        subst this
        exact not_insert_insert hF hUF hjV hlU hjl hjVF hlUF hz hjVi hlUi
    · rcases comparable hF hUF hlUF hVF hz (Finset.subset_insert _ _) h hlUi hVi with h' | h'
      · exact hlq (hVq (h' (Finset.mem_insert_self l U)))
      · have : V = U := le_antisymm (fun x hx => (Finset.mem_insert.1 (h' hx)).resolve_left
          fun e' => hlq (hVq (e' ▸ hx))) h
        subst this
        exact not_insert_insert hF hVF hjV hlU hjl hjVF hlUF hz hjVi hlUi

/-- **The case of a common middle set.** If some member is in `ℳ` and in `ℋ`, then `n ≤ 3k`. -/
theorem le_of_inM_inM (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {P : Finset (Fin n)} (hP : InM F P)
    (hP' : InM (dual F) Pᶜ) {k : ℕ} (hk : F.card ≤ n + k) : n ≤ 3 * k := by
  classical
  have h0' : ∅ ∉ dual F := by simpa [mem_dual] using h1
  have h1' : Finset.univ ∉ dual F := by simpa [mem_dual] using h0
  have hiso' : ∀ A, InA (dual F) A → ¬ InA (dual (dual F)) Aᶜ := fun A hA hA' =>
    hiso Aᶜ (by rwa [dual_dual] at hA') (by rwa [compl_compl])
  have hWP := unc_subset_of_inM hF hP
  have hWP' := unc_subset_of_inM hF.dual hP'
  obtain ⟨hPF, B, hB, _, -, _, -, h⟩ := hP
  obtain ⟨hPF', C, hC, _, -, _, -, h'⟩ := hP'
  obtain ⟨a1, 𝒟, h𝒟F, a2, h𝒟, ⟨A, hA, hA𝒟⟩, hanti⟩ := card_top_le hF h0 h1 hiso (Y := Cᶜ) hPF
    (by simpa using compl_lt_compl_iff_lt.2 h'.1) hWP (fun i hi => by
      obtain ⟨A', hA', hiA', hA'C⟩ := hC.exists_inA hF.dual (Finset.mem_compl.1 hi)
      refine ⟨A'ᶜ, mem_maxM_iff.2 (by rwa [compl_compl]), by simpa using hiA', fun x hx => ?_⟩
      obtain ⟨hxi, hxC⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_compl.2 fun hxA => (Finset.mem_insert.1 (hA'C hxA)).elim hxi
        (Finset.mem_compl.1 hxC)) hk
  obtain ⟨b1, 𝒟', h𝒟F', b2, h𝒟', ⟨A', hA', hA𝒟'⟩, -⟩ := card_top_le hF.dual h0' h1' hiso'
    (Y := Bᶜ) hPF' (compl_lt_compl_iff_lt.2 h.1) hWP' (fun i hi => by
      obtain ⟨A', hA', hiA', hA'C⟩ := hB.exists_inA hF (Finset.mem_compl.1 hi)
      refine ⟨A'ᶜ, mem_maxM_iff.2 (by rwa [compl_compl, dual_dual]), by simpa using hiA',
        fun x hx => ?_⟩
      obtain ⟨hxi, hxC⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_compl.2 fun hxA => (Finset.mem_insert.1 (hA'C hxA)).elim hxi
        (Finset.mem_compl.1 hxC)) (by rw [card_dual]; exact hk)
  have h2 := Finset.card_lt_card h.1
  have h3 := Finset.card_lt_card h'.1
  rw [Finset.card_compl, Fintype.card_fin] at h3 a1 a2 b1 b2
  have h4 := B.card_le_univ
  have h5 := C.card_le_univ
  rw [Fintype.card_fin] at h4 h5
  -- the two sets of roots have at most one common member
  have h6 : (𝒟 ∩ dual 𝒟').card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
    obtain ⟨hp, hp'⟩ := Finset.mem_inter.1 hp
    obtain ⟨hq, hq'⟩ := Finset.mem_inter.1 hq
    have t1 : ∀ r, r ∈ dual 𝒟' → r ⊆ A'ᶜ := fun r hr x hx => Finset.mem_compl.2 fun hxA =>
      Finset.mem_compl.1 (hA𝒟' _ (mem_dual.1 hr) hxA) hx
    rcases comparable hF hA (h𝒟F hp) (h𝒟F hq) (mem_dual.1 hA') (hA𝒟 p hp) (hA𝒟 q hq) (t1 p hp')
      (t1 q hq') with h | h
    · exact hanti p hp q hq h
    · exact (hanti q hq p hp h).symm
  have h7 := Finset.card_union_add_card_inter 𝒟 (dual 𝒟')
  rw [card_dual] at h7
  have hd1 : Disjoint (maxM F) (famA F) := Finset.disjoint_left.2 fun p hp hp' =>
    hiso p (mem_famA.1 hp') (mem_maxM_iff.1 hp)
  have hd2 : Disjoint (maxM F ∪ famA F) (𝒟 ∪ dual 𝒟') := Finset.disjoint_left.2 fun p hp hp' => by
    rcases Finset.mem_union.1 hp' with h | h
    · exact (Finset.mem_union.1 hp).elim (h𝒟 p h).1 (h𝒟 p h).2
    · have := h𝒟' _ (mem_dual.1 h)
      rcases Finset.mem_union.1 hp with h' | h'
      · exact this.2 (mem_famA.2 (mem_maxM_iff.1 h'))
      · exact this.1 (mem_maxM_iff.2 (by rw [dual_dual, compl_compl]; exact mem_famA.1 h'))
  have h8 : (maxM F ∪ famA F) ∪ (𝒟 ∪ dual 𝒟') ⊆ F := by
    refine Finset.union_subset (Finset.union_subset (fun p hp => (mem_maxM.1 hp).1)
      fun p hp => (mem_famA.1 hp).1) (Finset.union_subset h𝒟F fun p hp => ?_)
    exact compl_mem_dual.1 (h𝒟F' (mem_dual.1 hp))
  have h8 := Finset.card_le_card h8
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at h8
  rw [card_maxM, dual_dual] at b1
  omega

/-- Below the lower end of a unique edge there is a root in `extra F` that contains all minimal
members. -/
theorem exists_low_root (hF : DiamondSaturated F) (h0 : ∅ ∉ F) {i : Fin n} (hi : i ∈ single F) :
    ∃ r ∈ extra F, Reach F r (lowEnd F i) ∧ ∀ A, InA F A → A ⊆ r := by
  classical
  obtain ⟨A₁, -, A₂, hA₁, hA₂, hne, -, -⟩ := exists_two_inA hF h0
  have ho := one_lowEnd hi
  obtain ⟨r, hr, hri⟩ := exists_reach _ ho.2.2.1
  have hAr : ∀ A, InA F A → A ⊆ r := fun A hA x hx =>
    (Finset.mem_union.1 (hri.subset_union (ho.min_subset hF hA hx))).resolve_right
      fun h => notMem_of_unc h hA hx
  refine ⟨r, mem_extra.2 ⟨mem_roots.2 ⟨fun h => ?_, hr⟩, fun h => ho.2.1 (hri.subset (h.1 hi))⟩,
    hri, hAr⟩
  have h := mem_famA.1 h
  exact hne ((h.2 A₁ hA₁.1 (hAr A₁ hA₁)).trans (h.2 A₂ hA₂.1 (hAr A₂ hA₂)).symm)

/-- A clique `R` whose edges all end in maximal members gives `|R|` roots in `extra F` that contain
all minimal members and are not maximal, each with a way down to it from a maximal member. -/
theorem Clique.exists_roots (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    {R : Finset (Fin n)} (hR : Clique F R) (hmax : ∀ i ∈ R, insert i (lowEnd F i) ∈ maxM F) :
    ∃ 𝒳 ⊆ extra F, 𝒳.card = R.card ∧ ∀ r ∈ 𝒳, (r ∉ maxM F ∧ ∀ A, InA F A → A ⊆ r) ∧
      Root F r ∧ ∃ z ∈ maxM F, Reach F r z := by
  classical
  have key : ∀ i ∈ R, ∃ r ∈ extra F, Reach F r (lowEnd F i) ∧ ∀ A, InA F A → A ⊆ r :=
    fun i hi => exists_low_root hF h0 (hR.1 hi)
  choose! ρ hρ hρi hAρ using key
  have hiρ : ∀ i ∈ R, i ∉ ρ i := fun i hi h =>
    (one_lowEnd (hR.1 hi)).2.1 ((hρi i hi).subset h)
  -- the lower end of an edge is not maximal
  have hlow : ∀ i ∈ R, ∀ z ∈ maxM F, ¬ z ⊆ lowEnd F i := fun i hi z hz h => by
    have ho := one_lowEnd (hR.1 hi)
    have := (mem_maxM.1 hz).2 _ ho.2.2.2.1 (h.trans (Finset.subset_insert i _))
    exact ho.2.1 (h (this ▸ Finset.mem_insert_self i _))
  have hinj : Set.InjOn ρ R := fun i hi j hj e => by
    by_contra hij
    have hcase : ∀ i ∈ R, ∀ j ∈ R, ρ i = ρ j → i ∈ lowEnd F j → False := fun i hi j hj e h =>
      ((one_lowEnd (hR.1 hi)).mem_or_edge (hρi j hj) h).elim (fun h => hiρ i hi (e ▸ h))
        fun h => hlow j hj _ (hmax i hi) h
    exact (hR.2 i hi j hj hij).elim (hcase i hi j hj e) (hcase j hj i hi e.symm)
  refine ⟨R.image ρ, Finset.image_subset_iff.2 hρ, Finset.card_image_of_injOn hinj,
    fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
  have ho := one_lowEnd (hR.1 hi)
  refine ⟨⟨fun h => hlow i hi _ h (hρi i hi).subset, hAρ i hi⟩,
    (mem_roots.1 (mem_extra.1 (hρ i hi)).1).2, _, hmax i hi, ?_⟩
  have e := Finset.erase_insert ho.2.1
  exact .step ho.1 (Finset.mem_insert_self i _) ho.2.2.2.1 (by rw [e]; exact ho.2.2.1)
    (by rw [e]; exact hρi i hi)

/-- **Few maximal members.** If an interior family has at most `n + k` members, and none of them is
both minimal and maximal, then at most `2k` are maximal. -/
theorem card_maxM_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {k : ℕ} (hk : F.card ≤ n + k) :
    (maxM F).card ≤ 2 * k := by
  classical
  rcases (unc F).eq_empty_or_nonempty with hW | ⟨i₀, hi₀⟩
  · have h2 := card_lower hF h0
    have h3 := card_lower_add_max hiso
    rw [hW, Finset.card_empty] at h2
    rw [card_maxM]
    omega
  obtain ⟨_, h2, -⟩ := card_extra_sum hF h0 h1 hi₀
  -- the unique edges that end in a maximal member
  set T := (single F).filter fun i => insert i (lowEnd F i) ∈ maxM F with hT
  obtain ⟨R, hRT, hR, h3⟩ := exists_clique hF h0 (T := T) (Finset.filter_subset _ _)
  set 𝒵 := (maxM F).filter fun z => z ∈ roots F ∧ ¬ unc F ⊆ z with h𝒵
  have h4 : 𝒵.card + R.card ≤ (extra F).card := by
    obtain ⟨𝒳, h𝒳, h𝒳c, h𝒳m⟩ := hR.exists_roots hF h0 fun i hi => (Finset.mem_filter.1 (hRT hi)).2
    rw [← h𝒳c, ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun z hz hz' =>
      (h𝒳m z hz').1.1 (Finset.mem_filter.1 hz).1)]
    refine Finset.card_le_card (Finset.union_subset (fun z hz => ?_) h𝒳)
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
    exact mem_extra.2 ⟨h2, fun h => h3
      ((mem_maxM.1 h1).2 _ h.2 Finset.subset_union_left ▸ Finset.subset_union_right)⟩
  have h5 := Finset.card_sdiff_add_card_eq_card hRT
  have hcov : maxM F ⊆ (above F \ famM F) ∪ 𝒵 ∪ T.image (fun i => insert i (lowEnd F i)) ∪
      (unc F \ single F).biUnion (ends F) := fun z hz => by
    have hzF := (mem_maxM.1 hz).1
    by_cases hWz : unc F ⊆ z
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.2 ⟨mem_above.2 ⟨hzF, hWz⟩, fun hM => ?_⟩)))
      exact not_inA_dual_of_inM (mem_famM.1 hM) (mem_maxM_iff.1 hz)
    by_cases hr : ∀ l ∈ unc F, l ∈ z → z.erase l ∉ F
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hz, mem_roots.2 ⟨fun h => ?_, hzF, hr⟩, hWz⟩)))
      exact hiso z (mem_famA.1 h) (mem_maxM_iff.1 hz)
    push Not at hr
    obtain ⟨l, hl, hlz, hzl⟩ := hr
    by_cases hls : l ∈ single F
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, ?_⟩))
      have : insert l (lowEnd F l) = z := by
        rw [← (one_lowEnd hls).2.2.2.2 _ hzl (Finset.notMem_erase l z)
          (by rwa [Finset.insert_erase hlz]), Finset.insert_erase hlz]
      exact ⟨Finset.mem_filter.2 ⟨hls, this.symm ▸ hz⟩, this⟩
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_sdiff.2 ⟨hl, hls⟩,
        mem_ends.2 ⟨mem_tops.2 ⟨hzF, hlz, hzl⟩, hz, hWz⟩⟩)
  have h6 := Finset.card_le_card hcov
  have h7 := Finset.card_union_le ((above F \ famM F) ∪ 𝒵 ∪
    T.image (fun i => insert i (lowEnd F i))) ((unc F \ single F).biUnion (ends F))
  have h8 := Finset.card_union_le ((above F \ famM F) ∪ 𝒵)
    (T.image (fun i => insert i (lowEnd F i)))
  have h9 := Finset.card_union_le (above F \ famM F) 𝒵
  have h10 := Finset.card_image_le (s := T) (f := fun i => insert i (lowEnd F i))
  have h11 : ((unc F \ single F).biUnion (ends F)).card ≤
      2 * ∑ i ∈ (unc F).erase i₀, ((tops F i).card - 1) + (ends F i₀).card := by
    have hsub : unc F \ single F ⊆ insert i₀ ((unc F).erase i₀ \ single F) := fun i hi => by
      obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
      by_cases h : i = i₀
      · exact h ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨h, hi⟩, hi'⟩)
    have a1 := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left (ends F) hsub)
    rw [Finset.biUnion_insert] at a1
    have a2 := Finset.card_union_le (ends F i₀)
      (((unc F).erase i₀ \ single F).biUnion (ends F))
    have a3 := Finset.card_biUnion_le (s := (unc F).erase i₀ \ single F) (t := ends F)
    have a4 : ∑ i ∈ (unc F).erase i₀ \ single F, (ends F i).card ≤
        ∑ i ∈ (unc F).erase i₀ \ single F, 2 * ((tops F i).card - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
      have b1 : (tops F i).card ≠ 1 := fun h =>
        hi' (mem_single.2 ⟨Finset.mem_of_mem_erase hi, h⟩)
      have b2 : (ends F i).card ≤ (tops F i).card :=
        Finset.card_le_card fun p hp => (mem_ends.1 hp).1
      omega
    have a5 : ∑ i ∈ (unc F).erase i₀ \ single F, 2 * ((tops F i).card - 1) ≤
        ∑ i ∈ (unc F).erase i₀, 2 * ((tops F i).card - 1) :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    simp only [← Finset.mul_sum] at a4 a5
    omega
  omega

/-- **The count of a family of members.** Suppose that some point has a unique edge. For a number `c`
that comes on top of `n + |extra F| + |above F \ famM F|`: a set `𝒴` of members outside `𝒜` and `ℳ`
has at most `|𝒴 ∩ extra F| + |above F \ famM F| + 2c` members besides the upper ends of unique
edges. -/
theorem exists_count (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) {i₀ : Fin n}
    (hi₀ : i₀ ∈ single F) :
    ∃ c, n + (extra F).card + (above F \ famM F).card + c ≤ F.card ∧ (multi F i₀).card ≤ c ∧
      ∀ 𝒴 : Finset (Finset (Fin n)), (∀ p ∈ 𝒴, p ∈ F ∧ p ∉ famA F ∧ p ∉ famM F) →
        𝒴.card ≤ ((single F).filter fun i => insert i (lowEnd F i) ∈ 𝒴).card +
          (𝒴 ∩ extra F).card + (above F \ famM F).card + 2 * c := by
  classical
  obtain ⟨𝒱, h2, h𝒱⟩ := card_extra_sum hF h0 h1 (mem_single.1 hi₀).1
  have hm := card_multi_le hF h0 i₀
  refine ⟨_, by rwa [Nat.add_assoc, Nat.add_assoc] at h2, by omega, fun 𝒴 h𝒴 => ?_⟩
  set T := (single F).filter fun i => insert i (lowEnd F i) ∈ 𝒴 with hT
  -- the roots outside `extra F`, and the upper ends in directions with two edges
  set 𝒬 := 𝒴.filter fun p => p ∈ roots F \ extra F ∧ p ∉ 𝒱 ∧ ¬ unc F ⊆ p with h𝒬
  set 𝒰 := 𝒴.filter fun p => ¬ unc F ⊆ p ∧ ∃ l ∈ unc F \ single F, p ∈ tops F l with h𝒰
  obtain ⟨𝒯, h𝒯, h𝒯c, h𝒯t⟩ := h𝒱 𝒬 (fun p hp => (Finset.mem_filter.1 hp).2.1)
    fun p hp => (Finset.mem_filter.1 hp).2.2
  have h3 : 𝒰.card + 𝒯.card ≤ ∑ i ∈ (unc F).erase i₀, 2 * ((tops F i).card - 1) := by
    have hd : Disjoint 𝒰 𝒯 := Finset.disjoint_left.2 fun p hp hp' =>
      (Finset.mem_filter.1 hp).2.1 (mem_above.1 (h𝒯 hp')).2
    have hsub : 𝒰 ∪ 𝒯 ⊆ (unc F \ single F).biUnion (tops F) := by
      refine Finset.union_subset (fun p hp => ?_) fun p hp => ?_
      · exact Finset.mem_biUnion.2 (Finset.mem_filter.1 hp).2.2
      · obtain ⟨l, hl, hpl⟩ := h𝒯t p hp
        obtain ⟨hpF, hWp⟩ := mem_above.1 (h𝒯 hp)
        refine Finset.mem_biUnion.2 ⟨l, Finset.mem_sdiff.2 ⟨hl, fun hls => ?_⟩, hpl⟩
        obtain ⟨-, hlp, hpe⟩ := mem_tops.1 hpl
        have ho := one_lowEnd hls
        have e := ho.2.2.2.2 _ hpe (Finset.notMem_erase l p) (by rwa [Finset.insert_erase hlp])
        exact not_forall_subset h1 hpF hWp fun A hA =>
          (ho.min_subset hF hA).trans (e ▸ Finset.erase_subset l p)
    have a1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at a1
    refine a1.trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (f := fun i => 2 * ((tops F i).card - 1)) fun i hi => ?_)))
    · obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
      have : (tops F i).card ≠ 1 := fun h => hi' (mem_single.2 ⟨hi, h⟩)
      omega
    · obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
      exact Finset.mem_erase.2 ⟨fun e => hi' (e ▸ hi₀), hi⟩
  rw [← Finset.mul_sum] at h3
  have hcov : 𝒴 ⊆ (above F \ famM F) ∪ (𝒴 ∩ extra F) ∪
      T.image (fun i => insert i (lowEnd F i)) ∪ 𝒰 ∪ 𝒬 ∪ 𝒱 := fun p hp => by
    obtain ⟨hpF, hpA, hpM⟩ := h𝒴 p hp
    simp only [Finset.mem_union]
    by_cases hWp : unc F ⊆ p
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Finset.mem_sdiff.2 ⟨mem_above.2 ⟨hpF, hWp⟩, hpM⟩)))))
    by_cases hr : ∀ l ∈ unc F, l ∈ p → p.erase l ∉ F
    · have hr : p ∈ roots F := mem_roots.2 ⟨hpA, hpF, hr⟩
      by_cases he : p ∈ extra F
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_inter.2 ⟨hp, he⟩)))))
      by_cases hv : p ∈ 𝒱
      · exact Or.inr hv
      · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hp, Finset.mem_sdiff.2 ⟨hr, he⟩, hv, hWp⟩))
    push Not at hr
    obtain ⟨l, hl, hlp, hpl⟩ := hr
    by_cases hls : l ∈ single F
    · refine Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨l, ?_⟩))))
      have : insert l (lowEnd F l) = p := by
        rw [← (one_lowEnd hls).2.2.2.2 _ hpl (Finset.notMem_erase l p)
          (by rwa [Finset.insert_erase hlp]), Finset.insert_erase hlp]
      exact ⟨Finset.mem_filter.2 ⟨hls, this.symm ▸ hp⟩, this⟩
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hp, hWp, l, Finset.mem_sdiff.2 ⟨hl, hls⟩,
        mem_tops.2 ⟨hpF, hlp, hpl⟩⟩)))
  have b0 := Finset.card_le_card hcov
  have b1 := Finset.card_union_le ((above F \ famM F) ∪ (𝒴 ∩ extra F) ∪
      T.image (fun i => insert i (lowEnd F i)) ∪ 𝒰 ∪ 𝒬) 𝒱
  have b2 := Finset.card_union_le ((above F \ famM F) ∪ (𝒴 ∩ extra F) ∪
      T.image (fun i => insert i (lowEnd F i)) ∪ 𝒰) 𝒬
  have b3 := Finset.card_union_le ((above F \ famM F) ∪ (𝒴 ∩ extra F) ∪
      T.image (fun i => insert i (lowEnd F i))) 𝒰
  have b4 := Finset.card_union_le ((above F \ famM F) ∪ (𝒴 ∩ extra F))
      (T.image (fun i => insert i (lowEnd F i)))
  have b5 := Finset.card_union_le (above F \ famM F) (𝒴 ∩ extra F)
  have b6 := Finset.card_image_le (s := T) (f := fun i => insert i (lowEnd F i))
  omega

/-- If no point has a unique edge, at most `k + 1` points lie in no minimal member. -/
theorem card_unc_le_of_single (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hs : single F = ∅) {k : ℕ} (hk : F.card ≤ n + k) : (unc F).card ≤ k + 1 := by
  rcases (unc F).eq_empty_or_nonempty with hW | hW
  · simp [hW]
  obtain ⟨m, h2, h3⟩ := exists_card_unc_le hF h0 h1 hW
  rw [hs, Finset.card_empty] at h3
  omega

theorem notMem_of_maxM (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {z : Finset (Fin n)}
    (hz : z ∈ maxM F) : z ∈ F ∧ z ∉ famA F ∧ z ∉ famM F :=
  ⟨(mem_maxM.1 hz).1, fun h => hiso z (mem_famA.1 h) (mem_maxM_iff.1 hz),
    fun h => not_inA_dual_of_inM (mem_famM.1 h) (mem_maxM_iff.1 hz)⟩

/-- One more than `card_lower` when `unc F` is not empty. -/
theorem card_lower' (hF : DiamondSaturated F) (h0 : ∅ ∉ F) :
    n + 1 ≤ (famA F ∪ famM F).card + max 1 (unc F).card := by
  classical
  by_cases hdis : Disjoint (famA F) (famM F)
  · obtain ⟨l, r, hp⟩ := exists_peel (famA F)
    have hne : (famM F).Nonempty := by
      obtain ⟨-, P, -, -, -, -, hP, -⟩ := exists_two_inA hF h0
      exact ⟨P, mem_famM.2 hP⟩
    have := count_all hp (unc F) (fun x hx => by simpa [unc] using hx)
      (fun x hx _ => hasPair hF hp hx) hne
    rw [Finset.card_union_of_disjoint hdis]
    omega
  · rw [Finset.disjoint_left] at hdis
    push Not at hdis
    obtain ⟨A, hA, hM⟩ := hdis
    have := card_of_inA_inM hF (mem_famA.1 hA) (mem_famM.1 hM)
    omega

/-- If a member `p` lies below no edge in a direction of the clique `R`, misses `R`, and misses a
point `u` of some minimal member, it gives `|R|` roots in `extra F` that miss `u`. -/
theorem Clique.card_le_of_blocked (hF : DiamondSaturated F) {R : Finset (Fin n)}
    (hR : Clique F R) (hcard : 1 < R.card) {p : Finset (Fin n)} (hp : p ∈ F)
    (hpR : ∀ i ∈ R, i ∉ p) (hpl : ∀ i ∈ R, ¬ p ⊆ lowEnd F i) {A : Finset (Fin n)} (hA : InA F A)
    {u : Fin n} (huA : u ∈ A) (hup : u ∉ p) :
    ∃ 𝒬 ⊆ extra F, 𝒬.card = R.card ∧ ∀ r ∈ 𝒬, u ∉ r := by
  classical
  have hu : ∀ i ∈ R, u ≠ i := fun i hi e => notMem_of_unc (mem_single.1 (hR.1 hi)).1 hA (e ▸ huA)
  have key : ∀ i ∈ R, ∃ r, Root F r ∧ r ⊆ insert i p ∧ i ∈ r := fun i hi => by
    have ho := one_lowEnd (hR.1 hi)
    obtain ⟨q, hq, hiq, hqp⟩ := ho.exists_below hF hp (hpR i hi) (hpl i hi)
    obtain ⟨r, hr, hrq⟩ := exists_reach q hq
    refine ⟨r, hr, hrq.subset.trans hqp, (ho.mem_or_edge hrq hiq).resolve_right fun h => ?_⟩
    have := hqp (h (Finset.mem_insert_of_mem (ho.min_subset hF hA huA)))
    exact (Finset.mem_insert.1 this).elim (hu i hi) hup
  choose! ρ hρ hρp hρi using key
  refine ⟨R.image ρ, fun r hr => ?_, Finset.card_image_of_injOn fun i hi j hj e => ?_,
    fun r hr hur => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
    refine mem_extra.2 ⟨mem_roots.2 ⟨fun h =>
      notMem_of_unc (mem_single.1 (hR.1 hi)).1 (mem_famA.1 h) (hρi i hi), hρ i hi⟩, fun h => ?_⟩
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard i
    exact (Finset.mem_insert.1 (hρp i hi (h.1 (hR.1 hj)))).elim hji (hpR j hj)
  · have e : ρ i = ρ j := e
    exact (Finset.mem_insert.1 (hρp j hj (e ▸ hρi i hi))).elim id fun h => absurd h (hpR i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
    exact (Finset.mem_insert.1 (hρp i hi hur)).elim (hu i hi) hup

/-- **A clique** has at most `|extra F| + 1` points, or there are many maximal members that do not
contain all minimal members: one for each point that lies in a minimal member. In the second case
the bound for the clique gets better with the number of roots among them. -/
theorem Clique.card_le_or (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    {i₀ : Fin n} (hi₀ : i₀ ∈ single F) {R : Finset (Fin n)} (hR : Clique F R) :
    R.card ≤ (extra F).card + 1 ∨ ∃ 𝒴 ⊆ maxM F, (∀ z ∈ 𝒴, ¬ ∀ A, InA F A → A ⊆ z) ∧
      n ≤ (unc F).card + 𝒴.card ∧ R.card + 2 * (𝒴 ∩ extra F).card ≤ 2 * (extra F).card := by
  classical
  have : Nonempty (Fin n) := ⟨i₀⟩
  set 𝒵 := (maxM F).filter fun z => ∀ x, x ∉ z → x ∈ R with h𝒵
  have h2 : 𝒵.card ≤ ((extra F).filter fun r => ∀ A, InA F A → A ⊆ r).card :=
    hR.card_max_le hF h0 h1 fun z hz =>
      ⟨(mem_maxM.1 (Finset.mem_filter.1 hz).1).1, (mem_maxM.1 (Finset.mem_filter.1 hz).1).2,
        (Finset.mem_filter.1 hz).2⟩
  have key : ∀ z ∈ 𝒵, ∃ x, x ∉ z := fun z hz => by
    by_contra hc
    push Not at hc
    exact h1 (Finset.eq_univ_of_forall hc ▸ (mem_maxM.1 (Finset.mem_filter.1 hz).1).1)
  choose! x hx using key
  -- remove one missing point of each of these maximal members
  set R' := R \ 𝒵.image x with hR'def
  have hR' : Clique F R' := ⟨Finset.sdiff_subset.trans hR.1, fun i hi j hj =>
    hR.2 i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1⟩
  have hno : ∀ z ∈ F, ¬ R'ᶜ ⊆ z := fun z hz hsub => by
    obtain ⟨z, hz, hle⟩ := exists_maxM hz
    have hsub := hsub.trans hle
    have hout : ∀ y, y ∉ z → y ∈ R' := fun y hy => by
      by_contra hc
      exact hy (hsub (Finset.mem_compl.2 hc))
    have hz𝒵 : z ∈ 𝒵 := Finset.mem_filter.2 ⟨hz, fun y hy => (Finset.mem_sdiff.1 (hout y hy)).1⟩
    exact (Finset.mem_sdiff.1 (hout _ (hx z hz𝒵))).2 (Finset.mem_image_of_mem x hz𝒵)
  have h4 : R.card - (𝒵.image x).card ≤ R'.card := Finset.le_card_sdiff (𝒵.image x) R
  have h5 := Finset.card_image_le (s := 𝒵) (f := x)
  have h6 := Finset.card_filter_le (extra F) fun r => ∀ A, InA F A → A ⊆ r
  have hUA : ∀ u, u ∉ unc F → ∃ A, InA F A ∧ u ∈ A := fun u hu => by
    obtain ⟨A, hA, huA⟩ : Cov (famA F) u := by
      by_contra hc
      exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ u, hc⟩)
    exact ⟨A, mem_famA.1 hA, huA⟩
  by_cases hu : ∃ u, u ∉ unc F ∧ ∀ z ∈ F, ¬ (insert u R')ᶜ ⊆ z
  · left
    obtain ⟨u, hu, hno'⟩ := hu
    rcases Nat.lt_or_ge 1 R'.card with hcard | hcard
    swap
    · omega
    obtain ⟨A, hA, huA⟩ := hUA u hu
    obtain ⟨p, hp, hpS, hpl⟩ := hR'.exists_blocked hF
      (fun i hi h => Finset.mem_compl.1 h (Finset.mem_insert_of_mem hi)) hno'
    obtain ⟨𝒬, h𝒬, h𝒬c, h𝒬u⟩ := hR'.card_le_of_blocked hF hcard hp
      (fun i hi h => Finset.mem_compl.1 (hpS h) (Finset.mem_insert_of_mem hi)) hpl hA huA
      fun h => Finset.mem_compl.1 (hpS h) (Finset.mem_insert_self u R')
    have h7 : 𝒬 ⊆ (extra F).filter fun r => ¬ ∀ A, InA F A → A ⊆ r := fun r hr =>
      Finset.mem_filter.2 ⟨h𝒬 hr, fun h => h𝒬u r hr (h A hA huA)⟩
    have h7 := Finset.card_le_card h7
    have h8 := Finset.card_filter_add_card_filter_not (s := extra F)
      fun r => ∀ A, InA F A → A ⊆ r
    omega
  · right
    push Not at hu
    have key : ∀ u ∈ (unc F)ᶜ, ∃ z ∈ maxM F, (insert u R')ᶜ ⊆ z := fun u hu' => by
      obtain ⟨z, hz, h⟩ := hu u (Finset.mem_compl.1 hu')
      obtain ⟨z', hz', h'⟩ := exists_maxM hz
      exact ⟨z', hz', h.trans h'⟩
    choose! ζ hζ hζu using key
    have huζ : ∀ u ∈ (unc F)ᶜ, u ∉ ζ u := fun u hu h =>
      hno _ (mem_maxM.1 (hζ u hu)).1 fun y hy => by
        by_cases hyu : y = u
        · exact hyu ▸ h
        · exact hζu u hu (Finset.mem_compl.2 fun h => (Finset.mem_insert.1 h).elim hyu
            (Finset.mem_compl.1 hy))
    have hinj : Set.InjOn ζ (unc F)ᶜ := fun u hu v hv e => by
      by_contra huv
      have hu : u ∈ (unc F)ᶜ := by simpa using hu
      have hv : v ∈ (unc F)ᶜ := by simpa using hv
      refine huζ v hv (e ▸ hζu u hu (Finset.mem_compl.2 fun h => ?_))
      rcases Finset.mem_insert.1 h with h | h
      · exact huv h.symm
      · exact Finset.mem_compl.1 hv (mem_single.1 (hR'.1 h)).1
    set 𝒴 := (unc F)ᶜ.image ζ with h𝒴
    have h𝒴A : ∀ z ∈ 𝒴, ¬ ∀ A, InA F A → A ⊆ z := fun z hz h => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨A, hA, huA⟩ := hUA u (Finset.mem_compl.1 hu)
      exact huζ u hu (h A hA huA)
    refine ⟨𝒴, Finset.image_subset_iff.2 hζ, h𝒴A, ?_, ?_⟩
    · rw [h𝒴, Finset.card_image_of_injOn (by simpa using hinj), Finset.card_compl,
        Fintype.card_fin]
      omega
    have h7 : (𝒴 ∩ extra F) ⊆ (extra F).filter fun r => ¬ ∀ A, InA F A → A ⊆ r := fun r hr =>
      Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hr).2, h𝒴A r (Finset.mem_inter.1 hr).1⟩
    have h7 := Finset.card_le_card h7
    have h8 := Finset.card_filter_add_card_filter_not (s := extra F)
      fun r => ∀ A, InA F A → A ⊆ r
    -- the clique `R'` gives `|R'|` roots in `extra F` outside `𝒴`
    have h9 : R'.card + (𝒴 ∩ extra F).card ≤ (extra F).card := by
      have hlow : ∀ i ∈ single F, ∃ r ∈ extra F, r ∉ 𝒴 ∧ r ⊆ lowEnd F i := fun i hi => by
        obtain ⟨r, hr, hri, hAr⟩ := exists_low_root hF h0 hi
        exact ⟨r, hr, fun h => h𝒴A r h hAr, hri.subset⟩
      suffices h : ∃ 𝒳 ⊆ extra F, Disjoint 𝒳 𝒴 ∧ R'.card ≤ 𝒳.card by
        obtain ⟨𝒳, h1, h2, h3⟩ := h
        have := Finset.card_le_card (Finset.union_subset h1
          (Finset.inter_subset_right : 𝒴 ∩ extra F ⊆ extra F))
        rw [Finset.card_union_of_disjoint (h2.mono_right Finset.inter_subset_left)] at this
        omega
      rcases Nat.lt_or_ge 1 R'.card with hcard | hcard
      swap
      · obtain ⟨r, hr, hr𝒴, -⟩ := hlow i₀ hi₀
        exact ⟨{r}, Finset.singleton_subset_iff.2 hr, Finset.disjoint_singleton_left.2 hr𝒴,
          by rwa [Finset.card_singleton]⟩
      obtain ⟨p, hp, hpS, hpl⟩ := hR'.exists_blocked hF
        (fun i hi h => Finset.mem_compl.1 h hi) hno
      have hpR : ∀ i ∈ R', i ∉ p := fun i hi h => Finset.mem_compl.1 (hpS h) hi
      have key : ∀ i ∈ R', ∃ r ∈ extra F, r ∉ 𝒴 ∧
          ((i ∈ r ∧ r ⊆ insert i p) ∨ (lowEnd F i ⊆ p ∧ r ⊆ lowEnd F i)) := fun i hi => by
        have ho := one_lowEnd (hR'.1 hi)
        obtain ⟨q, hq, hiq, hqp⟩ := ho.exists_below hF hp (hpR i hi) (hpl i hi)
        obtain ⟨r, hr, hrq⟩ := exists_reach q hq
        have hrp := hrq.subset.trans hqp
        rcases ho.mem_or_edge hrq hiq with hir | h
        · refine ⟨r, mem_extra.2 ⟨mem_roots.2 ⟨fun h =>
            notMem_of_unc (mem_single.1 (hR'.1 hi)).1 (mem_famA.1 h) hir, hr⟩, fun h => ?_⟩,
            fun h => ?_, Or.inl ⟨hir, hrp⟩⟩
          · obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard i
            exact (Finset.mem_insert.1 (hrp (h.1 (hR'.1 hj)))).elim hji (hpR j hj)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
            have hup : ∀ y, y ≠ u → y ∉ R' → y ∈ ζ u := fun y h1 h2 =>
              hζu u hu (Finset.mem_compl.2 fun h => (Finset.mem_insert.1 h).elim h1 h2)
            have hu' : u ∉ p := fun hup' => hno p hp fun y hy => by
              have hy := Finset.mem_compl.1 hy
              by_cases hyu : y = u
              · exact hyu ▸ hup'
              · exact (Finset.mem_insert.1 (hrp (hup y hyu hy))).resolve_left
                  fun e => hy (e ▸ hi)
            have e : insert i p = ζ u := le_antisymm (Finset.insert_subset hir fun y hy =>
              hup y (fun e => hu' (e ▸ hy)) fun h => hpR y h hy) hrp
            exact hpl i hi (ho.2.2.2.2 p hp (hpR i hi) (e ▸ hr.1)).subset
        · obtain ⟨r, hr, hr𝒴, hri⟩ := hlow i (hR'.1 hi)
          refine ⟨r, hr, hr𝒴, Or.inr ⟨fun y hy => ?_, hri⟩⟩
          exact (Finset.mem_insert.1 (hqp (h (Finset.mem_insert_of_mem hy)))).resolve_left
            fun e => ho.2.1 (e ▸ hy)
      choose! ρ hρ hρ𝒴 hρi using key
      refine ⟨R'.image ρ, Finset.image_subset_iff.2 hρ, Finset.disjoint_left.2 fun r hr => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
        exact hρ𝒴 i hi
      · refine (Finset.card_image_of_injOn fun i hi j hj e => ?_).ge
        have e : ρ i = ρ j := e
        by_contra hij
        rcases hρi i hi with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hρi j hj with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact (Finset.mem_insert.1 (b2 (e ▸ a1))).elim hij (hpR i hi)
        · exact hpR i hi (b1 (b2 (e ▸ a1)))
        · exact hpR j hj (a1 (a2 (e.symm ▸ b1)))
        · exact (hR'.2 i hi j hj hij).elim (fun h => hpR i hi (b1 h)) fun h => hpR j hj (a1 h)
    omega

/-- If some point `i₀` has a unique edge, and `F` has at most `n + k` members, then
`|unc F| + |multi F i₀| ≤ 2k + 1` or `n ≤ 3k`. -/
theorem card_unc_add_le_or (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) {i₀ : Fin n} (hi₀ : i₀ ∈ single F) {k : ℕ}
    (hk : F.card ≤ n + k) :
    (unc F).card + (multi F i₀).card ≤ 2 * k + 1 ∨ n ≤ 3 * k := by
  classical
  obtain ⟨c, h2, h3, h4⟩ := exists_count hF h0 h1 hi₀
  have h5 := card_unc_le_multi hi₀
  obtain ⟨R, hRT, hR, h6⟩ := exists_clique hF h0 (subset_refl (single F))
  have h7 := Finset.card_sdiff_add_card_eq_card hRT
  rcases hR.card_le_or hF h0 h1 hi₀ with h8 | ⟨𝒴, h𝒴, h𝒴A, h8, h9⟩
  · omega
  have h10 := h4 𝒴 fun z hz => notMem_of_maxM hiso (h𝒴 hz)
  rw [Finset.filter_eq_empty_iff.2 fun i hi h => h𝒴A _ h fun A hA =>
    ((one_lowEnd hi).min_subset hF hA).trans (Finset.subset_insert i _), Finset.card_empty] at h10
  omega

/-- If a point `i` with a unique edge lies in all maximal members, all minimal members lie in all
maximal members. -/
theorem mem_unc_dual (hF : DiamondSaturated F) {i : Fin n} (hi : i ∈ single F)
    (hiB : ∀ B, InA (dual F) B → i ∉ B) {A : Finset (Fin n)} (hA : InA F A) {a : Fin n}
    (ha : a ∈ A) : a ∈ unc (dual F) := by
  classical
  have ho := one_lowEnd hi
  refine Finset.mem_filter.2 ⟨Finset.mem_univ a, fun ⟨B, hB, haB⟩ => ?_⟩
  obtain ⟨S, hS, hBS, hiS, hS'⟩ := exists_edge hF.dual hiB (mem_famA.1 hB)
  have e : insert i (insert i S)ᶜ = Sᶜ := by
    ext x
    by_cases hx : x = i <;> simp [hx, hiS]
  have h2 := ho.2.2.2.2 (insert i S)ᶜ (mem_dual.1 hS') (by simp) (e ▸ mem_dual.1 hS)
  have h3 := ho.min_subset hF hA ha
  rw [← h2, Finset.mem_compl] at h3
  exact h3 (Finset.mem_insert_of_mem (hBS haB))

/-- **A special case.** If `ℳ` and `ℋ` have no common member, some point has a unique edge, and a
member of `ℋ` contains all minimal members, then `n ≤ 3k`. -/
theorem le_of_special (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (hiso : ∀ A, InA F A → ¬ InA (dual F) Aᶜ) (hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ)
    {i₀ : Fin n} (hi₀ : i₀ ∈ single F) {Q : Finset (Fin n)} (hQ : InM (dual F) Qᶜ)
    (hAQ : ∀ A, InA F A → A ⊆ Q) {k : ℕ} (hk : F.card ≤ n + k) : n ≤ 3 * k := by
  classical
  rcases card_unc_add_le_or hF h0 h1 hiso hi₀ hk with h2 | h2
  swap
  · exact h2
  have h3 := card_lower_add_upper hiso hdis
  have h4 := card_lower' hF h0
  have h5 := card_lower' hF.dual (by simpa [mem_dual] using h1)
  have hW : 1 ≤ (unc F).card := Finset.card_pos.2 ⟨i₀, (mem_single.1 hi₀).1⟩
  have h6 : unc (dual F) ⊆ multi F i₀ := fun u hu => by
    have huQ : u ∉ Q := Finset.mem_compl.1 (unc_subset_of_inM hF.dual hQ hu)
    have huW : u ∈ unc F := Finset.mem_filter.2 ⟨Finset.mem_univ u, fun ⟨A, hA, huA⟩ =>
      huQ (hAQ A (mem_famA.1 hA) huA)⟩
    have hus : u ∉ single F := fun hus => by
      obtain ⟨A, -, -, hA, -⟩ := exists_two_inA hF h0
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => h0 (h ▸ hA.1)
      have := mem_unc_dual hF hus (fun B hB h => notMem_of_unc hu hB h) hA ha
      exact Finset.mem_compl.1 (unc_subset_of_inM hF.dual hQ this) (hAQ A hA ha)
    exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun e => hus (e ▸ hi₀), huW⟩,
      fun h => hus (mem_single.2 ⟨huW, h⟩)⟩
  have h6 := Finset.card_le_card h6
  omega

/-- A member that contains all minimal members and lies in all maximal members. -/
def Trunk (F : Finset (Finset (Fin n))) (t : Finset (Fin n)) : Prop :=
  t ∈ F ∧ (∀ A, InA F A → A ⊆ t) ∧ ∀ z ∈ maxM F, t ⊆ z

theorem Trunk.comparable (hF : DiamondSaturated F) {t q : Finset (Fin n)} (ht : Trunk F t)
    (hq : q ∈ F) : t ⊆ q ∨ q ⊆ t := by
  obtain ⟨A, hA, hAq⟩ := exists_inA hq
  obtain ⟨z, hz, hqz⟩ := exists_maxM hq
  exact DiamondSaturation.comparable hF hA.1 ht.1 hq (mem_maxM.1 hz).1 (ht.2.1 A hA) hAq
    (ht.2.2 z hz) hqz

/-- Below maximal members there is at most one root among the members of the trunk. -/
theorem Trunk.eq_of_root (hF : DiamondSaturated F) {p q : Finset (Fin n)} (hp : Trunk F p)
    (hq : Trunk F q) (hpr : Root F p) (hqr : Root F q) (hpz : ∃ z ∈ maxM F, Reach F p z)
    (hqz : ∃ z ∈ maxM F, Reach F q z) : p = q := by
  by_contra hne
  obtain ⟨z, hz, hpz⟩ := hpz
  obtain ⟨z', hz', hqz⟩ := hqz
  rcases hp.comparable hF hq.1 with h | h
  · exact hpz.not_root hF hp.1 (lt_of_le_of_ne h hne) (hq.2.2 z hz) (mem_maxM.1 hz).1 hqr
  · exact hqz.not_root hF hq.1 (lt_of_le_of_ne h fun e => hne e.symm) (hp.2.2 z' hz')
      (mem_maxM.1 hz').1 hpr

/-- The trunk does not have two consecutive edges of the cube. -/
theorem Trunk.not_two_edges (hF : DiamondSaturated F) (h1 : Finset.univ ∉ F)
    {p : Finset (Fin n)} {i j : Fin n} (hp : Trunk F p) (hip : i ∈ p) (hjp : j ∉ p)
    (hC : p.erase i ∈ F) (hD : Trunk F (insert j p)) : False := by
  classical
  have hi : ∀ x ∈ F, i ∉ x → x ⊆ p.erase i := fun x hx hix => by
    rcases hp.comparable hF hx with h | h
    · exact absurd (h hip) hix
    · exact fun y hy => Finset.mem_erase.2 ⟨fun e => hix (e ▸ hy), h hy⟩
  have hj : ∀ x ∈ F, j ∉ x → x ⊆ p := fun x hx hjx => by
    rcases hD.comparable hF hx with h | h
    · exact absurd (h (Finset.mem_insert_self j p)) hjx
    · exact fun y hy => (Finset.mem_insert.1 (h hy)).resolve_left fun e => hjx (e ▸ hy)
  have hno : ∀ x ∈ F, ¬ ({i, j} : Finset (Fin n))ᶜ ⊆ x := fun x hx hSx => by
    have hS : ∀ y, y ≠ i → y ≠ j → y ∈ x := fun y h1 h2 => hSx (by simp [h1, h2])
    by_cases hjx : j ∈ x
    · by_cases hix : i ∈ x
      · suffices e : x = Finset.univ from h1 (e ▸ hx)
        refine Finset.eq_univ_of_forall fun y => ?_
        by_cases hy : y = i
        · exact hy ▸ hix
        · by_cases hy' : y = j
          · exact hy' ▸ hjx
          · exact hS y hy hy'
      · exact hjp (Finset.mem_of_mem_erase (hi x hx hix hjx))
    · suffices e : insert j p = Finset.univ from h1 (e ▸ hD.1)
      refine Finset.eq_univ_of_forall fun y => ?_
      by_cases hy : y = i
      · exact hy ▸ Finset.mem_insert_of_mem hip
      · by_cases hy' : y = j
        · exact hy' ▸ Finset.mem_insert_self j p
        · exact Finset.mem_insert_of_mem (hj x hx hjx (hS y hy hy'))
  rcases hF.cases (fun h => hno _ h (Finset.Subset.refl _)) with ⟨x, hx, y, -, r, -, h⟩ |
    ⟨a, -, c, -, d, hd, h⟩ | ⟨a, ha, x, hx, y, hy, h⟩
  · exact hno x hx h.1.subset
  · exact hno d hd h.2.2.1.subset
  · have hix : i ∉ x := fun h' => by simpa using h.2.2.1.subset h'
    have hiy : i ∉ y := fun h' => by simpa using h.2.2.2.1.subset h'
    exact (DiamondSaturation.comparable hF ha hx hy hC h.1.subset h.2.1.subset (hi x hx hix)
      (hi y hy hiy)).elim h.2.2.2.2.1 h.2.2.2.2.2

theorem Trunk.dual {t : Finset (Fin n)} (ht : Trunk F t) : Trunk (dual F) tᶜ := by
  refine ⟨compl_mem_dual.2 ht.1, fun A hA x hx => ?_, fun z hz x hx => ?_⟩
  · refine Finset.mem_compl.2 fun hxt => ?_
    exact Finset.mem_compl.1 (ht.2.2 Aᶜ (mem_maxM_iff.2 (by rwa [compl_compl])) hxt) hx
  · by_contra hxz
    have hz := mem_maxM_iff.1 hz
    rw [dual_dual] at hz
    exact Finset.mem_compl.1 hx (ht.2.1 _ hz (Finset.mem_compl.2 hxz))

/-- What is needed of the members counted for the points with a unique edge: they contain all minimal
members, and are upper ends of an edge above all minimal members or roots below a maximal member. -/
def Low (F : Finset (Finset (Fin n))) (p : Finset (Fin n)) : Prop :=
  (p ∈ F ∧ p ∉ maxM F ∧ ∀ A, InA F A → A ⊆ p) ∧
    ((∃ i ∈ p, p.erase i ∈ F ∧ ∀ A, InA F A → A ⊆ p.erase i) ∨
      (Root F p ∧ ∃ z ∈ maxM F, Reach F p z))

/-- A set of members, disjoint from the maximal ones, that makes up for the points in no minimal
member. -/
theorem exists_low (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) {k : ℕ}
    (hk : F.card ≤ n + k) : ∃ 𝒢 : Finset (Finset (Fin n)), (∀ p ∈ 𝒢, Low F p) ∧
      (max 1 (unc F).card ≤ 𝒢.card + k ∨ 𝒢 = ∅ ∧ max 1 (unc F).card ≤ k + 1) ∧
      (𝒢.Nonempty → (single F).Nonempty) := by
  classical
  rcases (single F).eq_empty_or_nonempty with hs | ⟨i₀, hi₀⟩
  · refine ⟨∅, by simp, Or.inr ⟨rfl, ?_⟩, by simp⟩
    have := card_unc_le_of_single hF h0 h1 hs hk
    omega
  set T := (single F).filter fun i => insert i (lowEnd F i) ∈ maxM F with hT
  obtain ⟨R, hRT, hR, h3⟩ := exists_clique hF h0 (T := T) (Finset.filter_subset _ _)
  have h5 := Finset.card_sdiff_add_card_eq_card hRT
  obtain ⟨𝒳, h𝒳, h𝒳c, h𝒳m⟩ := hR.exists_roots hF h0 fun i hi => (Finset.mem_filter.1 (hRT hi)).2
  have h2 := card_extra hF h0 h1 (mem_single.1 hi₀).1
  have h4 := card_unc_le_multi hi₀
  have hW : 1 ≤ (unc F).card := Finset.card_pos.2 ⟨i₀, (mem_single.1 hi₀).1⟩
  have htop : ∀ i ∈ single F, insert i (lowEnd F i) ∈ tops F i := fun i hi => by
    have ho := one_lowEnd hi
    exact mem_tops.2 ⟨ho.2.2.2.1, Finset.mem_insert_self i _, by
      rw [Finset.erase_insert ho.2.1]; exact ho.2.2.1⟩
  have h6 : ((single F \ T).image fun i => insert i (lowEnd F i)).card = (single F \ T).card :=
    Finset.card_image_of_injOn fun i hi j hj e => by
      have hi := (Finset.mem_sdiff.1 hi).1
      have hj := (Finset.mem_sdiff.1 hj).1
      have e : insert i (lowEnd F i) = insert j (lowEnd F j) := e
      exact eq_of_mem_tops hF (mem_single.1 hi).1 (mem_single.1 hj).1 (htop i hi) (e ▸ htop j hj)
  have h7 : (single F \ T).card + T.card = (single F).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hdis : Disjoint ((single F \ T).image fun i => insert i (lowEnd F i)) 𝒳 :=
    Finset.disjoint_left.2 fun p hp hp' => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have hi := (Finset.mem_sdiff.1 hi).1
      have ht := mem_tops.1 (htop i hi)
      exact (h𝒳m _ hp').2.1.2 i (mem_single.1 hi).1 ht.2.1 ht.2.2
  refine ⟨((single F \ T).image fun i => insert i (lowEnd F i)) ∪ 𝒳, fun p hp => ?_, Or.inl ?_,
    fun _ => ⟨i₀, hi₀⟩⟩
  · rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hi, hiT⟩ := Finset.mem_sdiff.1 hi
      have ho := one_lowEnd hi
      refine ⟨⟨ho.2.2.2.1, fun h => hiT (Finset.mem_filter.2 ⟨hi, h⟩), fun A hA =>
        (ho.min_subset hF hA).trans (Finset.subset_insert i _)⟩,
        Or.inl ⟨i, Finset.mem_insert_self i _, ?_⟩⟩
      rw [Finset.erase_insert ho.2.1]
      exact ⟨ho.2.2.1, fun A hA => ho.min_subset hF hA⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h𝒳m p hp
      exact ⟨⟨a3.1, a1, a2⟩, Or.inr ⟨a3, a4⟩⟩
  · rw [Finset.card_union_of_disjoint hdis, h6]
    omega

/-- The sets of `exists_low` for `F` and for the complements have at most two common members. -/
theorem card_inter_low (hF : DiamondSaturated F) (h1 : Finset.univ ∉ F)
    {𝒢 𝒢' : Finset (Finset (Fin n))} (h𝒢 : ∀ p ∈ 𝒢, Low F p) (h𝒢' : ∀ p ∈ 𝒢', Low (dual F) p) :
    (𝒢 ∩ dual 𝒢').card ≤ 2 := by
  classical
  have ht : ∀ p, p ∈ 𝒢 ∩ dual 𝒢' → Trunk F p := fun p hp => by
    obtain ⟨hp, hp'⟩ := Finset.mem_inter.1 hp
    refine ⟨(h𝒢 p hp).1.1, (h𝒢 p hp).1.2.2, fun z hz x hx => ?_⟩
    by_contra hxz
    exact Finset.mem_compl.1 ((h𝒢' _ (mem_dual.1 hp')).1.2.2 zᶜ (mem_maxM_iff.1 hz)
      (Finset.mem_compl.2 hxz)) hx
  have hcov : 𝒢 ∩ dual 𝒢' ⊆
      ((𝒢 ∩ dual 𝒢').filter fun p => Root F p ∧ ∃ z ∈ maxM F, Reach F p z) ∪
      ((𝒢 ∩ dual 𝒢').filter fun p => Root (dual F) pᶜ ∧
        ∃ z ∈ maxM (dual F), Reach (dual F) pᶜ z) := fun p hp => by
    have htp := ht p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_inter.1 hp
    rcases (h𝒢 p hp1).2 with ⟨i, hip, hpi, -⟩ | h
    swap
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
    rcases (h𝒢' _ (mem_dual.1 hp2)).2 with ⟨j, hjp, hpj, hAj⟩ | h
    swap
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
    have e : (pᶜ.erase j)ᶜ = insert j p := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    refine (htp.not_two_edges hF h1 hip (Finset.mem_compl.1 hjp) hpi ⟨?_, fun A hA =>
      (htp.2.1 A hA).trans (Finset.subset_insert j p), fun z hz x hx => ?_⟩).elim
    · rw [← e]; exact mem_dual.1 hpj
    · by_contra hxz
      have := hAj zᶜ (mem_maxM_iff.1 hz) (Finset.mem_compl.2 hxz)
      rw [← e] at hx
      exact Finset.mem_compl.1 hx this
  have h2 := Finset.card_le_card hcov
  have h3 := Finset.card_union_le
    ((𝒢 ∩ dual 𝒢').filter fun p => Root F p ∧ ∃ z ∈ maxM F, Reach F p z)
    ((𝒢 ∩ dual 𝒢').filter fun p => Root (dual F) pᶜ ∧
      ∃ z ∈ maxM (dual F), Reach (dual F) pᶜ z)
  have h4 : ((𝒢 ∩ dual 𝒢').filter fun p => Root F p ∧ ∃ z ∈ maxM F, Reach F p z).card ≤ 1 :=
    Finset.card_le_one.2 fun p hp q hq => by
      obtain ⟨hp, a1, a2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, b1, b2⟩ := Finset.mem_filter.1 hq
      exact (ht p hp).eq_of_root hF (ht q hq) a1 b1 a2 b2
  have h5 : ((𝒢 ∩ dual 𝒢').filter fun p => Root (dual F) pᶜ ∧
      ∃ z ∈ maxM (dual F), Reach (dual F) pᶜ z).card ≤ 1 :=
    Finset.card_le_one.2 fun p hp q hq => by
      obtain ⟨hp, a1, a2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq, b1, b2⟩ := Finset.mem_filter.1 hq
      exact compl_injective ((ht p hp).dual.eq_of_root hF.dual (ht q hq).dual a1 b1 a2 b2)
  omega

/-- The members of `exists_low` are neither minimal nor maximal, and not in `ℳ`. -/
theorem Low.notMem (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    {p : Finset (Fin n)} (hp : Low F p) : p ∉ famA F ∪ famM F := fun h => by
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨A₁, -, A₂, hA₁, hA₂, hne, -, -⟩ := exists_two_inA hF h0
    have h := mem_famA.1 h
    exact hne ((h.2 A₁ hA₁.1 (hp.1.2.2 A₁ hA₁)).trans (h.2 A₂ hA₂.1 (hp.1.2.2 A₂ hA₂)).symm)
  · exact not_forall_subset h1 hp.1.1 (unc_subset_of_inM hF (mem_famM.1 h)) hp.1.2.2

/-- **Interior families.** A diamond-saturated family of subsets of `[n]` that contains neither `∅`
nor `[n]` has at least `4n/3` members. -/
theorem four_mul_le (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F) :
    4 * n ≤ 3 * F.card := by
  classical
  by_cases hiso : ∃ A, InA F A ∧ InA (dual F) Aᶜ
  · obtain ⟨A, hA, hA'⟩ := hiso
    have := two_mul_add_one_le_of_isolated hF hA hA'
    omega
  push Not at hiso
  have h0' : ∅ ∉ dual F := by simpa [mem_dual] using h1
  have h1' : Finset.univ ∉ dual F := by simpa [mem_dual] using h0
  have hiso' : ∀ A, InA (dual F) A → ¬ InA (dual (dual F)) Aᶜ := fun A hA hA' =>
    hiso Aᶜ (by rwa [dual_dual] at hA') (by rwa [compl_compl])
  have h3 := hF.card_ge_add_two h0 h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ F.card by omega)
  have hk' : (dual F).card ≤ n + k := by rw [card_dual]; exact hk.le
  suffices n ≤ 3 * k by omega
  by_cases hdis : ∀ P, InM F P → ¬ InM (dual F) Pᶜ
  swap
  · push Not at hdis
    obtain ⟨P, hP, hP'⟩ := hdis
    exact le_of_inM_inM hF h0 h1 hiso hP hP' hk.le
  have hdis' : ∀ P, InM (dual F) P → ¬ InM (dual (dual F)) Pᶜ := fun P hP hP' =>
    hdis Pᶜ (by rwa [dual_dual] at hP') (by rwa [compl_compl])
  by_cases hs : ∃ i₀ ∈ single F, ∃ Q, InM (dual F) Qᶜ ∧ ∀ A, InA F A → A ⊆ Q
  · obtain ⟨i₀, hi₀, Q, hQ, hAQ⟩ := hs
    exact le_of_special hF h0 h1 hiso hdis hi₀ hQ hAQ hk.le
  by_cases hs' : ∃ i₀ ∈ single (dual F), ∃ Q, InM (dual (dual F)) Qᶜ ∧
      ∀ A, InA (dual F) A → A ⊆ Q
  · obtain ⟨i₀, hi₀, Q, hQ, hAQ⟩ := hs'
    exact le_of_special hF.dual h0' h1' hiso' hdis' hi₀ hQ hAQ hk'
  push Not at hs hs'
  obtain ⟨𝒢, h𝒢, h4, hne⟩ := exists_low hF h0 h1 hk.le
  obtain ⟨𝒢', h𝒢', h4', hne'⟩ := exists_low hF.dual h0' h1' hk'
  have h5 := card_lower' hF h0
  have h6 := card_lower' hF.dual h0'
  -- the members of `𝒢` are neither in the lower nor in the upper half
  have a1 : ∀ p ∈ 𝒢, pᶜ ∉ famA (dual F) ∪ famM (dual F) := fun p hp h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (h𝒢 p hp).1.2.1 (mem_maxM_iff.2 (mem_famA.1 h))
    · obtain ⟨i₀, hi₀⟩ := hne ⟨p, hp⟩
      obtain ⟨A, hA, hAp⟩ := hs i₀ hi₀ p (mem_famM.1 h)
      exact hAp ((h𝒢 p hp).1.2.2 A hA)
  have a2 : ∀ p ∈ 𝒢', pᶜ ∉ famA F ∪ famM F := fun p hp h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (h𝒢' p hp).1.2.1 (mem_maxM_iff.2 (by rw [dual_dual]; exact mem_famA.1 h))
    · obtain ⟨i₀, hi₀⟩ := hne' ⟨p, hp⟩
      obtain ⟨A, hA, hAp⟩ := hs' i₀ hi₀ p (by rw [dual_dual]; exact mem_famM.1 h)
      exact hAp ((h𝒢' p hp).1.2.2 A hA)
  have hd1 : Disjoint (famA F ∪ famM F) (dual (famA (dual F) ∪ famM (dual F))) := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    rcases Finset.mem_union.1 hX with h | h <;>
      rcases Finset.mem_union.1 (mem_dual.1 hX') with h' | h'
    · exact hiso X (mem_famA.1 h) (mem_famA.1 h')
    · exact not_inA_dual_of_inM (mem_famM.1 h')
        (by rw [dual_dual, compl_compl]; exact mem_famA.1 h)
    · exact not_inA_dual_of_inM (mem_famM.1 h) (mem_famA.1 h')
    · exact hdis X (mem_famM.1 h) (mem_famM.1 h')
  have hd2 : Disjoint ((famA F ∪ famM F) ∪ dual (famA (dual F) ∪ famM (dual F)))
      (𝒢 ∪ dual 𝒢') := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    rcases Finset.mem_union.1 hX' with h | h <;> rcases Finset.mem_union.1 hX with h' | h'
    · exact (h𝒢 X h).notMem hF h0 h1 h'
    · exact a1 X h (mem_dual.1 h')
    · exact a2 _ (mem_dual.1 h) (by rwa [compl_compl])
    · exact (h𝒢' _ (mem_dual.1 h)).notMem hF.dual h0' h1' (mem_dual.1 h')
  have h7 : ((famA F ∪ famM F) ∪ dual (famA (dual F) ∪ famM (dual F))) ∪ (𝒢 ∪ dual 𝒢') ⊆ F := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (fun X hX => (mem_famA.1 hX).1) fun X hX => (mem_famM.1 hX).1) fun X hX => ?_)
      (Finset.union_subset (fun X hX => (h𝒢 X hX).1.1) fun X hX =>
        compl_mem_dual.1 (h𝒢' _ (mem_dual.1 hX)).1.1)
    rcases Finset.mem_union.1 (mem_dual.1 hX) with h | h
    · exact compl_mem_dual.1 (mem_famA.1 h).1
    · exact compl_mem_dual.1 (mem_famM.1 h).1
  have h7 := Finset.card_le_card h7
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, card_dual] at h7
  have h8 := Finset.card_union_add_card_inter 𝒢 (dual 𝒢')
  rw [card_dual] at h8
  have h9 := card_inter_low hF h1 h𝒢 h𝒢'
  rcases h4 with h4 | ⟨rfl, h4⟩ <;> rcases h4' with h4' | ⟨rfl, h4'⟩
  · omega
  · have : (𝒢 ∩ dual ∅).card = 0 := by simp [dual]
    omega
  · rw [Finset.empty_inter, Finset.card_empty] at h8
    omega
  · rw [Finset.empty_inter, Finset.card_empty] at h8
    omega

end DiamondSaturation
