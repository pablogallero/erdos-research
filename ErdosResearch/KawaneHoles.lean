module

public import Mathlib
public import ErdosResearch.SubsetSumSymChain
public import ErdosResearch.KawaneCGEPow

@[expose] public section

/-!
# Erdős Problem 470: Kawane's hole bookkeeping (coverage bands of `δ = σ(n) − 2n`), in Lean

See `notes/kawane-v3-review.md` (session 210) and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3),
`scripts/verify_part1_opan6_full.cpp`, l. 423–527 (`compute_direct_propcore`: core `A`, `low_holes`) and l. 755–830
(`certify_concrete_base`: the bands for `n = m q` and `n = m p2u^e`).

Let `m` have the interval core `[A, s(m) − A]` (every value there is a sum of distinct proper divisors of `m`; this is
Kawane's Lemma 1, see `KawaneStability.lean`). For `n = m q^e` (`q` prime, `q ∤ m`, `e ≥ 1`) the code skips the concrete
subset-sum check when `δ = σ(n) − 2n` lies in one of four bands:

1. `δ ∈ [A, s(m) − A]` (the core itself);
2. `δ ∈ [m + A, σ(m) − A]` (`m` itself plus a core value);
3. `δ < A` and `δ` is not a low hole: the code's bitset over the small proper divisors has `δ` set, i.e. `δ` is a subset
   sum of proper divisors of `m` (the bitset is over a prefix of them, so its holes are a superset of the true ones);
4. `σ(m) − A < δ < σ(m)` and `σ(m) − δ` is not a low hole (take all divisors of `m` except a subset summing to `σ(m) − δ`).

`pseudoperfect_of_band`: in each band, `n` is pseudoperfect. The proof shows that `δ` is a subset sum of the divisors of `m`
(all proper divisors of `n`), and then applies `KawaneCGEPow.pseudoperfect_of_shift` with `z = 0`. This proves the bookkeeping
from its stated hypotheses. It does not check the code's bitset, which is plain subset-sum dynamic programming.
`subsetSum_properDivisors_mono`: holes inherited from a divisor (`pc4.low_holes` reused at depth 5, l. 1335) are a
superset of the true holes, so reusing them is conservative.
-/

namespace Erdos470Research.KawaneHoles

open Finset Erdos470Research.SymChain
open scoped ArithmeticFunction.sigma

theorem subsetSum_divisors_of_proper {m x : ℕ} (h : IsSubsetSum m.properDivisors x) : IsSubsetSum m.divisors x := by
  obtain ⟨B, hB, hBs⟩ := h
  exact ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBs⟩

theorem sum_divisors_eq_sigma (m : ℕ) : ∑ i ∈ m.divisors, i = σ 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]

/-- Band 1: the core. -/
theorem band_core {m A δ : ℕ} (hcore : SymInterval m.properDivisors A) (h1 : A ≤ δ)
    (h2 : δ + A ≤ ∑ i ∈ m.properDivisors, i) : IsSubsetSum m.divisors δ :=
  subsetSum_divisors_of_proper (hcore δ h1 h2)

/-- Band 2: `m` plus a core value. -/
theorem band_upper {m A δ : ℕ} (hm : 0 < m) (hcore : SymInterval m.properDivisors A) (h1 : m + A ≤ δ)
    (h2 : δ + A ≤ σ 1 m) : IsSubsetSum m.divisors δ := by
  have hs : σ 1 m = ∑ i ∈ m.properDivisors, i + m := by
    rw [← sum_divisors_eq_sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  obtain ⟨B, hB, hBs⟩ := hcore (δ - m) (by omega) (by omega)
  have hmB : m ∉ B := fun h => Nat.self_notMem_properDivisors (hB h)
  refine ⟨insert m B, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Nat.mem_divisors_self _ hm.ne'
    · exact Nat.properDivisors_subset_divisors (hB hx)
  · rw [Finset.sum_insert hmB, hBs]; omega

/-- Band 3: a low value that is not a hole. -/
theorem band_low {m δ : ℕ} (h : IsSubsetSum m.properDivisors δ) : IsSubsetSum m.divisors δ :=
  subsetSum_divisors_of_proper h

/-- Band 4: the complement of a low value that is not a hole. -/
theorem band_compl {m δ : ℕ} (hδ : δ ≤ σ 1 m) (h : IsSubsetSum m.properDivisors (σ 1 m - δ)) :
    IsSubsetSum m.divisors δ := by
  have h' := subsetSum_symm (subsetSum_divisors_of_proper h)
  rw [sum_divisors_eq_sigma] at h'
  have : σ 1 m - (σ 1 m - δ) = δ := by omega
  rwa [this] at h'

/-- **Kawane's coverage bands are sound.** With the interval core `[A, s(m) − A]` of `m`, if `δ = σ(n) − 2n` for
`n = m q^e` lies in one of the four bands, then `n` is pseudoperfect. -/
theorem pseudoperfect_of_band {m q e A δ : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (he : 1 ≤ e)
    (hcore : SymInterval m.properDivisors A) (hδ : δ + 2 * (m * q ^ e) = σ 1 (m * q ^ e))
    (hband : (A ≤ δ ∧ δ + A ≤ ∑ i ∈ m.properDivisors, i) ∨ (m + A ≤ δ ∧ δ + A ≤ σ 1 m) ∨
      IsSubsetSum m.properDivisors δ ∨ (δ ≤ σ 1 m ∧ IsSubsetSum m.properDivisors (σ 1 m - δ))) :
    (m * q ^ e).Pseudoperfect := by
  have hx : IsSubsetSum m.divisors δ := by
    rcases hband with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨h1, h2⟩
    · exact band_core hcore h1 h2
    · exact band_upper hm hcore h1 h2
    · exact band_low h
    · exact band_compl h1 h2
  have hz : IsSubsetSum m.properDivisors 0 := ⟨∅, Finset.empty_subset _, by simp⟩
  exact KawaneCGEPow.pseudoperfect_of_shift hq hqm hm he hx hz (by rw [mul_zero, add_zero]; exact hδ)

/-- **Inherited holes are conservative** (the code reuses `pc4.low_holes` for the five-prime base, l. 1335): a subset sum
of the proper divisors of `m` is one for every multiple `m'` of `m`. So a value outside the holes of `m` is outside the true
holes of `m'`. -/
theorem subsetSum_properDivisors_mono {m m' x : ℕ} (hdvd : m ∣ m') (hm' : m' ≠ 0)
    (h : IsSubsetSum m.properDivisors x) : IsSubsetSum m'.properDivisors x := by
  obtain ⟨B, hB, hBs⟩ := h
  refine ⟨B, fun d hd => ?_, hBs⟩
  obtain ⟨hdm, hlt⟩ := Nat.mem_properDivisors.1 (hB hd)
  exact Nat.mem_properDivisors.2 ⟨hdm.trans hdvd, lt_of_lt_of_le hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm') hdvd)⟩

end Erdos470Research.KawaneHoles
