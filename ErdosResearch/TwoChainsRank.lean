module
public import ErdosResearch.TwoChainsRemovable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Maximal families for the `2C₂` problem: a rank condition

The conjecture says that the core of a maximal family on `S` (the members that are not initial
segments) has at least `|S| - 1` members. This file reduces it to a statement of linear algebra and
proves two cases of that statement.

For a function `v` on `S`, weights `c > 0` and a member `G` of the core with least missing point
`g`, call `G` *balanced* if `∑ c g u * (v u - v g) = 0`, the sum over the `u ∈ G` with `g < u`: the
value at `g` is the average, with the weights `c g`, of the values at the later points of `G`.

* `card_le_card_core_add_one`: if only the constant functions balance every member of the core, then
  `|S| ≤ |core| + 1`.
* `IsMaximal.const_of_first_least`: if `F` is maximal, `v` balances every member of the core, and
  `v` takes its least value at the first point, then `v` is constant. (Apply it to `-v` for the
  greatest value. A function with two values is covered by these two cases.)
* `IsMaximal.exists_below_star`: for a point `q` let `A` consist of `q` and of the least missing
  points before `q` of the members that contain `q`. If `A` is not an initial segment, then a member
  inside `A` is linked to `A`.
* `IsMaximal.exists_swap`: if a member contains `b` and misses `a < b`, then some member contains
  `a` and misses `b`.

That only constants balance every member of the core of a maximal family is **not** proved here. For
weights `c g u` that depend on `g` it is false for `|S| = 6`. For weights that depend only on `u`,
for example `c = 1`, it is a conjecture; see `notes/two-chains-rank.md`.
-/

@[expose] public section

namespace TwoChains

variable {α : Type*} [LinearOrder α] {S X G : Finset α} {F : Finset (Finset α)} {g q : α}

/-- `v` balances `G`: at the least missing point `g` of `G`, the value of `v` is the average, with
the weights `c g`, of its values at the later points of `G`. -/
def Balanced (S : Finset α) (c : α → α → ℚ) (v : α → ℚ) (G : Finset α) : Prop :=
  ∀ g, Mex S G g → ∑ u ∈ G with g < u, c g u * (v u - v g) = 0

theorem Mex.unique {W : Finset α} {x y : α} (hx : Mex S W x) (hy : Mex S W y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd (hy.2.2 x hx.1 h) hx.2.1
  · exact h
  · exact absurd (hx.2.2 y hy.1 h) hy.2.1

/-- **The rank condition gives the bound.** -/
theorem card_le_card_core_add_one (c : α → α → ℚ)
    (h : ∀ v : α → ℚ, (∀ G ∈ core S F, Balanced S c v G) → ∀ x ∈ S, ∀ y ∈ S, v x = v y) :
    S.card ≤ (core S F).card + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  -- extend a function on `S` by zero
  let ext : (S → ℚ) →ₗ[ℚ] (α → ℚ) :=
    { toFun := fun w x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
      map_add' := fun w w' => by ext x; by_cases hx : x ∈ S <;> simp [hx]
      map_smul' := fun r w => by ext x; by_cases hx : x ∈ S <;> simp [hx] }
  have hext : ∀ w (x : S), ext w x = w x := fun w x => by simp [ext]
  let m : Finset α → α := fun G => if hG : ∃ x, Mex S G x then hG.choose else a
  have hm : ∀ {G x}, Mex S G x → m G = x := fun {G x} hx => by
    have hG : ∃ x, Mex S G x := ⟨x, hx⟩
    simp only [m, dite_eq_left hG]
    exact hG.choose_spec.unique hx
  -- the balance of each member of the core, and the value at `a`
  let L : (S → ℚ) →ₗ[ℚ] (core S F → ℚ) × ℚ :=
    { toFun := fun w => (fun G => ∑ u ∈ G.1 with m G.1 < u, c (m G.1) u * (ext w u - ext w (m G.1)),
        w ⟨a, ha⟩)
      map_add' := fun w w' => by
        ext G
        · simp only [map_add, Pi.add_apply, Prod.fst_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        · simp
      map_smul' := fun r w => by
        ext G
        · simp only [map_smul, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
        · simp }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : ∀ G ∈ core S F, Balanced S c (ext w) G := fun G hG g hg => by
      have := congrFun (congrArg Prod.fst hw) ⟨G, hG⟩
      rw [← hm hg]
      exact this
    have h2 : w ⟨a, ha⟩ = 0 := congrArg Prod.snd hw
    ext x
    rw [← hext w x, h _ h1 x x.2 a ha, hext w ⟨a, ha⟩, h2, Pi.zero_apply]
  have := LinearMap.finrank_le_finrank_of_injective hL
  simpa using this

/-- **A balanced function whose least value is at the first point is constant.** -/
theorem IsMaximal.const_of_first_least (hF : IsMaximal S F) {c : α → α → ℚ}
    (hc : ∀ x y, 0 < c x y) {v : α → ℚ} (hv : ∀ G ∈ core S F, Balanced S c v G) {a : α} (ha : a ∈ S)
    (hfirst : ∀ x ∈ S, a ≤ x) (hleast : ∀ x ∈ S, v a ≤ v x) : ∀ x ∈ S, v x = v a := by
  classical
  -- `X` is the set of the points where `v` is larger than at `a`
  by_contra hne
  push Not at hne
  obtain ⟨b, hb, hba⟩ := hne
  set X := S.filter fun x => v a < v x with hX
  have hXS : X ⊆ S := Finset.filter_subset _ _
  have hbX : b ∈ X := Finset.mem_filter.2 ⟨hb, lt_of_le_of_ne (hleast b hb) (Ne.symm hba)⟩
  have haX : a ∉ X := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have hmX : Mex S X a := ⟨ha, haX, fun m hm hlt => absurd (hfirst m hm) (not_le.2 hlt)⟩
  have hout : ∀ x ∈ S, x ∉ X → v x = v a := fun x hx hxX =>
    le_antisymm (not_lt.1 fun h => hxX (Finset.mem_filter.2 ⟨hx, h⟩)) (hleast x hx)
  -- a member with a later point of `X`, and with the least value at its first gap, is not balanced
  have key : ∀ G ∈ F, ∀ g, Mex S G g → g ∉ X → ∀ t ∈ G, t ∈ X → g < t → False := by
    intro G hG g hg hgX t htG htX hgt
    have hl : ¬ Low S G G := fun h => (h t htG g hg.1 hg.2.1).not_gt hgt
    have h0 := hv G (mem_core.2 ⟨hG, hl⟩) g hg
    have hga : v g = v a := hout g hg.1 hgX
    refine (ne_of_gt (Finset.sum_pos' (fun u hu => ?_) ⟨t, Finset.mem_filter.2 ⟨htG, hgt⟩, ?_⟩)) h0
    · have := hleast u (hF.sub G hG (Finset.mem_filter.1 hu).1)
      exact mul_nonneg (hc _ _).le (by linarith)
    · have := (Finset.mem_filter.1 htX).2
      exact mul_pos (hc _ _) (by linarith)
  have hab : a < b := lt_of_le_of_ne (hfirst b hb) fun h => haX (h ▸ hbX)
  by_cases hXF : X ∈ F
  · exact key X hXF a hmX haX b hbX hbX hab
  obtain ⟨G, hG, hl | hl⟩ := hF.cover X hXS hXF
  · -- `X ⊂ G`
    obtain ⟨g, hg⟩ := exists_mex hl.2
    have := hl.2
    rw [hg.low_iff] at this
    push Not at this
    obtain ⟨t, htX, hgt⟩ := this
    have htG := hl.1.subset htX
    exact key G hG g hg (fun h => hg.2.1 (hl.1.subset h)) t htG htX
      (lt_of_le_of_ne hgt fun h => hg.2.1 (h ▸ htG))
  · -- `G ⊂ X`
    have := hl.2
    rw [hmX.low_iff] at this
    push Not at this
    obtain ⟨t, htG, hat⟩ := this
    have haG : a ∉ G := fun h => haX (hl.1.subset h)
    exact key G hG a ⟨ha, haG, fun m hm hlt => absurd (hfirst m hm) (not_le.2 hlt)⟩ haX t htG
      (hl.1.subset htG) (lt_of_le_of_ne hat fun h => haG (h ▸ htG))

/-- `q` and the least missing points before `q` of the members that contain `q`. -/
noncomputable def star (S : Finset α) (F : Finset (Finset α)) (q : α) : Finset α :=
  open Classical in S.filter fun x => x = q ∨ (x < q ∧ ∃ G ∈ F, q ∈ G ∧ Mex S G x)

/-- **Star lemma.** A set `X` with greatest point `q` that contains the star of `q` is an initial
segment, or a member inside `X` is linked to it. -/
theorem IsMaximal.exists_below_star (hF : IsMaximal S F) (hXS : X ⊆ S) (hqX : q ∈ X)
    (hmax : ∀ x ∈ X, x ≤ q) (hstar : star S F q ⊆ X) (hX : ¬ Low S X X) :
    ∃ H ∈ F, Linked S H X := by
  classical
  -- no member that contains `X` has a gap before `q`
  have key : ∀ G ∈ F, X ⊆ G → ∀ g, Mex S G g → ¬ g ≤ q := by
    intro G hG hXG g hg hgq
    have hqG := hXG hqX
    have hlt : g < q := lt_of_le_of_ne hgq fun h => hg.2.1 (h ▸ hqG)
    exact hg.2.1 (hXG (hstar (by
      simp only [star, Finset.mem_filter]
      exact ⟨hg.1, Or.inr ⟨hlt, G, hG, hqG, hg⟩⟩)))
  have hXF : X ∉ F := by
    intro h
    obtain ⟨g, hg⟩ := exists_mex hX
    refine key X h subset_rfl g hg ?_
    rw [hg.low_iff] at hX
    push Not at hX
    obtain ⟨t, ht, hgt⟩ := hX
    exact hgt.trans (hmax t ht)
  obtain ⟨G, hG, hl | hl⟩ := hF.cover X hXS hXF
  · exfalso
    obtain ⟨g, hg⟩ := exists_mex hl.2
    refine key G hG hl.1.subset g hg ?_
    have := hl.2
    rw [hg.low_iff] at this
    push Not at this
    obtain ⟨t, ht, hgt⟩ := this
    exact hgt.trans (hmax t ht)
  · exact ⟨G, hG, hl⟩

/-- **Swap lemma.** If a member contains `b` and misses a point `a < b`, then some member contains
`a` and misses `b`. It is not an initial segment, unless `G` with `b` replaced by `a` is one. -/
theorem IsMaximal.exists_swap [DecidableEq α] (hF : IsMaximal S F) (hG : G ∈ F) {a b : α}
    (haS : a ∈ S) (hab : a < b) (haG : a ∉ G) (hbG : b ∈ G) :
    ∃ H ∈ F, a ∈ H ∧ b ∉ H ∧ (Low S H H → Low S (insert a (G.erase b)) (insert a (G.erase b))) := by
  set X := insert a (G.erase b) with hXdef
  have hmem : ∀ x, x ∈ X ↔ x = a ∨ (x ≠ b ∧ x ∈ G) := fun x => by simp [hXdef]
  have haX : a ∈ X := (hmem a).2 (Or.inl rfl)
  have hbX : b ∉ X := fun h => by
    rcases (hmem b).1 h with h | h
    · exact hab.ne' h
    · exact h.1 rfl
  have hXS : X ⊆ S := fun x hx => by
    rcases (hmem x).1 hx with rfl | h
    · exact haS
    · exact hF.sub G hG h.2
  by_cases hXF : X ∈ F
  · exact ⟨X, hXF, haX, hbX, id⟩
  obtain ⟨H, hH, hl | hl⟩ := hF.cover X hXS hXF
  · -- `X ⊂ H`: if `b ∈ H`, then `G ⊂ H` are linked
    have haH := hl.1.subset haX
    refine ⟨H, hH, haH, fun hbH => hl.2 fun t ht m hm hmH => ?_, fun h => absurd h hl.not_low_right⟩
    have hGH : G ⊂ H := by
      refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨a, haH, haG⟩
      by_cases hxb : x = b
      · exact hxb ▸ hbH
      · exact hl.1.subset ((hmem x).2 (Or.inr ⟨hxb, hx⟩))
    have hlow := hF.low G hG H hH hGH
    rcases (hmem t).1 ht with rfl | h
    · exact hab.trans (hlow b hbG m hm hmH)
    · exact hlow t h.2 m hm hmH
  · -- `H ⊂ X`: if `a ∉ H`, then `H ⊂ G` are linked
    have hbH : b ∉ H := fun h => hbX (hl.1.subset h)
    refine ⟨H, hH, ?_, hbH, fun h => absurd h hl.not_low_left⟩
    by_contra haH
    have hHG : H ⊂ G := by
      refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨b, hbG, hbH⟩
      rcases (hmem x).1 (hl.1.subset hx) with rfl | h
      · exact absurd hx haH
      · exact h.2
    have hlow := hF.low H hH G hG hHG
    refine hl.2 fun t ht m hm hmX => ?_
    by_cases hmb : m = b
    · exact hmb ▸ (hlow t ht a haS haG).trans hab
    · exact hlow t ht m hm fun h => hmX ((hmem m).2 (Or.inr ⟨hmb, h⟩))

end TwoChains
