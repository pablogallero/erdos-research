module
public import ErdosResearch.DiamondInterior

/-!
# Interior diamond-saturated families without a chain of three members

Ivan and Jaffe conjecture that a diamond-saturated family of subsets of `[n]` that contains neither
`∅` nor `[n]` has at least `2n - c` members. Here is the case where the conjecture holds with
`c = 0`: families in which no three members form a chain (`two_mul_le_of_no_chain`). Such a family
has no diamond for a trivial reason, and it may be a very small one: the family `[n-1]`,
`[n-1] \ {i}`, `{n}`, `{i, n}` (`i < n`) has exactly `2n` members, so the bound is the best possible.

The proof: a middle set over a maximal bottom has a larger member above it, so here it is a minimal
member. It contains all points that lie in no minimal member, so there are none (`w = 0`). The same
holds for the complements, and `two_mul_le_of_disjoint` gives the bound.
-/

@[expose] public section

namespace DiamondSaturation

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- If no three members form a chain, every member of `ℳ` is minimal. -/
theorem inA_of_inM_of_no_chain (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ⊂ B → ¬ B ⊂ C)
    {P : Finset (Fin n)} (hP : InM F P) : InA F P := by
  obtain ⟨hPF, B, -, q, -, r, hr, hd⟩ := hP
  refine ⟨hPF, fun X hX hXP => ?_⟩
  by_contra hne
  exact h X hX P hPF r hr (lt_of_le_of_ne hXP hne) hd.2.2.1

/-- If no three members form a chain and `∅` is not a member, every point is in a minimal member. -/
theorem unc_eq_empty_of_no_chain (hF : DiamondSaturated F) (h0 : ∅ ∉ F)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ⊂ B → ¬ B ⊂ C) : unc F = ∅ := by
  classical
  obtain ⟨B, hB, -⟩ := exists_maxBot hF (X := ∅) fun A hA hA' =>
    h0 (Finset.subset_empty.1 hA' ▸ hA.1)
  obtain ⟨P, -, hP, -, -, hBP, -, -⟩ := hB.exists_pair
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  exact (Finset.mem_filter.1 hx).2
    ⟨P, mem_famA.2 (inA_of_inM_of_no_chain h hP), hBP (hB.unc_subset hF hx)⟩

/-- **Families without a chain of three members.** If neither `∅` nor `[n]` is a member and no three
members form a chain, a diamond-saturated family has at least `2n` members. -/
theorem two_mul_le_of_no_chain (hF : DiamondSaturated F) (h0 : ∅ ∉ F) (h1 : Finset.univ ∉ F)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ⊂ B → ¬ B ⊂ C) : 2 * n ≤ F.card := by
  classical
  have h' : ∀ A ∈ dual F, ∀ B ∈ dual F, ∀ C ∈ dual F, A ⊂ B → ¬ B ⊂ C := fun A hA B hB C hC hAB hBC =>
    h _ (mem_dual.1 hC) _ (mem_dual.1 hB) _ (mem_dual.1 hA) (compl_lt_compl_iff_lt.2 hBC)
      (compl_lt_compl_iff_lt.2 hAB)
  have h2 := unc_eq_empty_of_no_chain hF h0 h
  have h3 := unc_eq_empty_of_no_chain hF.dual (by simpa [mem_dual] using h1) h'
  have h4 := two_mul_le_of_disjoint hF h0 h1 fun P hP hP' =>
    not_inA_dual_of_inM hP (inA_of_inM_of_no_chain h' hP')
  simpa [h2, h3] using h4

end DiamondSaturation
