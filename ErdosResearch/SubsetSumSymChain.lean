module

public import Mathlib

@[expose] public section

/-!
# Lemma C of the ω = 6 draft: symmetric subset-sum intervals (`Pstruct`)

Reference: <https://www.erdosproblems.com/470>. See `paper/omega6-draft.md` (§3, Lemma C) and
`notes/erdos-470.md` (session 172).

`scripts/odd_weird_family.py` (`Pstruct`) describes the subset sums `P` of the proper divisors of a
prefix `M` by exact low bits plus an interval `[c, S - c] ⊆ P`. Before this file, Lemma C was proved only on
paper. Here are its three steps, for an arbitrary finset `A` of naturals with sum `S`:

* `subsetSum_symm` (Lemma C (i)): `x` is a subset sum ⇒ `S - x` is one (take the complement).
* `interval_of_half` (start of the chain): if every `x` with `c ≤ x` and `2x ≤ S` is a subset sum,
  then so is every `x ∈ [c, S - c]` (the code picks `c` = 1 + the largest missing `x ≤ ⌊S/2⌋`).
* `interval_insert` (Lemma C (ii), chain step): if `[c, S - c] ⊆ SS(A)`, `d ∉ A` and
  `d ≤ S - 2c + 1`, then `[c, S + d - c] ⊆ SS(insert d A)`.
* `interval_chain`: the chain step iterated over a list of new elements (the later divisors).

* `isSubsetSum_filter_lt`: the low bits are exact (a subset sum `x < c` only uses elements `< c`).

The chain step (ii) is also a special case of `ErdosResearch.SubsetSumGlue.glue` (session 53, with
`B = {0, d}`); it is restated here in the exact form the draft uses. Steps (i), the start, the
iteration and the low bits were not in Lean before. Elementary: this checks the draft's argument and
is not new mathematics.
-/

namespace Erdos470Research.SymChain

open Finset

/-- `x` is the sum of some subset of `A`. -/
def IsSubsetSum (A : Finset ℕ) (x : ℕ) : Prop := ∃ B ⊆ A, ∑ i ∈ B, i = x

/-- `[c, S - c] ⊆ SS(A)` with `S = ∑ A`, written without truncated subtraction. -/
def SymInterval (A : Finset ℕ) (c : ℕ) : Prop :=
  ∀ x, c ≤ x → x + c ≤ ∑ i ∈ A, i → IsSubsetSum A x

/-- Lemma C (i): subset sums are symmetric about `S/2`. -/
theorem subsetSum_symm {A : Finset ℕ} {x : ℕ} (h : IsSubsetSum A x) :
    IsSubsetSum A (∑ i ∈ A, i - x) := by
  obtain ⟨B, hB, rfl⟩ := h
  refine ⟨A \ B, sdiff_subset, ?_⟩
  have := sum_sdiff (f := fun i => i) hB
  omega

/-- Start of the chain: the lower half `[c, ⌊S/2⌋]` gives the whole interval `[c, S - c]`. -/
theorem interval_of_half {A : Finset ℕ} {c : ℕ}
    (h : ∀ x, c ≤ x → 2 * x ≤ ∑ i ∈ A, i → IsSubsetSum A x) : SymInterval A c := by
  intro x hcx hxS
  by_cases hx : 2 * x ≤ ∑ i ∈ A, i
  · exact h x hcx hx
  · have hy := subsetSum_symm (h (∑ i ∈ A, i - x) (by omega) (by omega))
    have : ∑ i ∈ A, i - (∑ i ∈ A, i - x) = x := by omega
    rwa [this] at hy

/-- Lemma C (ii), the chain step: `d ≤ S - 2c + 1` leaves no gap between `[c, S - c]` and
`[c + d, S + d - c]`. -/
theorem interval_insert {A : Finset ℕ} {c d : ℕ} (hI : SymInterval A c) (hd : d ∉ A)
    (hdS : d + 2 * c ≤ ∑ i ∈ A, i + 1) : SymInterval (insert d A) c := by
  intro x hcx hxS
  rw [sum_insert hd] at hxS
  by_cases hx : x + c ≤ ∑ i ∈ A, i
  · obtain ⟨B, hB, hsum⟩ := hI x hcx hx
    exact ⟨B, hB.trans (subset_insert _ _), hsum⟩
  · obtain ⟨B, hB, hsum⟩ := hI (x - d) (by omega) (by omega)
    have hdB : d ∉ B := fun h => hd (hB h)
    refine ⟨insert d B, insert_subset_insert _ hB, ?_⟩
    rw [sum_insert hdB]
    omega

/-- The chain condition over a list of new elements, each checked against the running sum. -/
def ChainFrom (c : ℕ) : Finset ℕ → List ℕ → Prop
  | _, [] => True
  | A, d :: r => d ∉ A ∧ d + 2 * c ≤ ∑ i ∈ A, i + 1 ∧ ChainFrom c (insert d A) r

/-- The chain step iterated: after all later divisors, `[c, S' - c]` still consists of subset sums. -/
theorem interval_chain {c : ℕ} :
    ∀ (l : List ℕ) (A : Finset ℕ), SymInterval A c → ChainFrom c A l →
      SymInterval (A ∪ l.toFinset) c
  | [], A, hI, _ => by simpa using hI
  | d :: r, A, hI, ⟨hd, hdS, hr⟩ => by
    have := interval_chain r (insert d A) (interval_insert hI hd hdS) hr
    have e : A ∪ (d :: r).toFinset = insert d A ∪ r.toFinset := by
      ext y; simp
    rw [e]; exact this

/-- Exactness of the low bits: a subset sum `x < c` uses only elements `< c`, so the elements
`≥ c` can be ignored when computing `SS ∩ [0, c)`. -/
theorem isSubsetSum_filter_lt {A : Finset ℕ} {c x : ℕ} (h : IsSubsetSum A x) (hx : x < c) :
    IsSubsetSum (A.filter (· < c)) x := by
  obtain ⟨B, hB, rfl⟩ := h
  refine ⟨B, fun i hi => mem_filter.2 ⟨hB hi, ?_⟩, rfl⟩
  have := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hi
  omega

end Erdos470Research.SymChain
