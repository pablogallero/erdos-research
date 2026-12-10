module

public import Mathlib
public import ErdosResearch.OddWeirdLastPrime
public import ErdosResearch.SubsetSumSymChain
public import ErdosResearch.SubsetSumPrimeStep
public import ErdosResearch.StarDigits

@[expose] public section

/-!
# Erdős Problem 470: Kawane's central-gap lemma (CGE), both regimes, `e₆ = 1`, in Lean

See `notes/kawane-v3-review.md` (sessions 182 and 185) and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3),
Lemma (4) "Two-Regime CGE".

Setting (Kawane's notation): `m` deficient with `s = s(m) = ∑ properDivisors m < m`, `D = D(m) = m - s`, and a core
interval `[A, s - A]` of subset sums of the proper divisors of `m` (`SymInterval`, Lemma C). For a prime `q = p₆ ∤ m`
and `n = m q`, the excess is `δ(n) = s(n) - n = σ(n) - 2n = m + s - qD`. If `δ(n)` lies in the *central gap*
`(s - A, m + A)` (the values that the core interval of `m` and its shift by `m` do not cover), Kawane shifts by the
disjoint divisor `q · 1`: when `q ≥ D + 2A`, `D ≥ 2` and `m ≥ 2D + 5A` (implied by the code condition
`5A ≤ m(1 - 4/p_min)`), `δ - q` lands in `[A, s - A]`, so `n` is pseudoperfect.

* `cge_k1_mem`: the arithmetic (`A ≤ δ - q` and `δ - q + A ≤ s`).
* `pseudoperfect_cge_k1`: hence `m q` is pseudoperfect (the star-loop certificate with digits `δ - q` and `1`,
  `StarDigits.pseudoperfect_of_digits` with `e = 1`).
* `two_D_add_five_A_le`: Kawane's code condition `5A ≤ m(1 - 4/p)` with `D < 2m/p` gives `2D + 5A ≤ m`.
* `pseudoperfect_cge_general`: the general-`k` regime (`p₆ < D + 2A`): with gaps `≤ g` between subset sums of the
  proper divisors and `q g + 2A ≤ s + 1`, shift by `q k` for the first subset sum `k` with `q k ≥ δ - s + A`
  (`first_shift`). The upper end `δ < m + A` is not needed there.
* `qg_add_two_A_le`: their condition `(gmax + 2)(D + 2A) ≤ m + 1` with `q < D + 2A` gives `q g + 2A ≤ s + 1`.

Only `e₆ = 1` is formalised here; the `e₆ ≥ 2` variant (with `D(m p₆^{e₆-1})`) is checked on paper only
(`notes/kawane-v3-review.md`). This proves the lemma, not their C++ code.
-/

namespace Erdos470Research.KawaneCGE

open Finset Erdos470Research.SymChain
open scoped ArithmeticFunction.sigma

/-- The arithmetic of the `k = 1` regime, with `t = qD` and `δ = m + s - t`. -/
theorem cge_k1_mem {m s D q A t : ℕ} (hmD : m = s + D) (hD2 : 2 ≤ D) (ht : t = q * D)
    (hq : D + 2 * A ≤ q) (hm : 2 * D + 5 * A ≤ m) (htm : t ≤ m + s)
    (hlo : s < m + s - t + A) (hhi : m + s - t < m + A) :
    q + A ≤ m + s - t ∧ m + s - t - q + A ≤ s := by
  have h2q : 2 * q ≤ t := by rw [ht, mul_comm]; exact Nat.mul_le_mul_left q hD2
  constructor <;> omega

/-- Kawane's CGE, regime `k = 1`, `e₆ = 1`: if the excess `δ = s(mq) - mq` of `n = m q` lies in the central gap
`(s - A, m + A)` of a deficient `m` with core interval `[A, s - A]`, `D = m - s ≥ 2`, `q ≥ D + 2A` and `m ≥ 2D + 5A`,
then `m q` is pseudoperfect. -/
theorem pseudoperfect_cge_k1 {m q A : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm1 : 1 < m)
    (hsm : ∑ i ∈ m.properDivisors, i < m) (hI : SymInterval m.properDivisors A)
    (hD2 : 2 ≤ m - ∑ i ∈ m.properDivisors, i)
    (hqD : m - ∑ i ∈ m.properDivisors, i + 2 * A ≤ q)
    (hmD : 2 * (m - ∑ i ∈ m.properDivisors, i) + 5 * A ≤ m)
    (hab : m * q ≤ ∑ i ∈ (m * q).properDivisors, i)
    (hlo : ∑ i ∈ m.properDivisors, i < ∑ i ∈ (m * q).properDivisors, i - m * q + A)
    (hhi : ∑ i ∈ (m * q).properDivisors, i - m * q < m + A) :
    (m * q).Pseudoperfect := by
  have hm0 : 0 < m := by omega
  set s := ∑ i ∈ m.properDivisors, i with hs
  set D := m - s with hDdef
  have hS : ∑ i ∈ (m * q).properDivisors, i = s + (m + q * s) :=
    ErdosResearch.SubsetSumPrimeStep.sum_properDivisors_mul_prime' hm0 hq hqm
  -- `m q = q s + q D`, so `δ = s + m + q s - m q = m + s - q D`.
  have hmq : m * q = q * s + q * D := by
    have : m = s + D := by omega
    rw [this]; ring
  have hδ : ∑ i ∈ (m * q).properDivisors, i - m * q = m + s - q * D := by omega
  have htm : q * D ≤ m + s := by omega
  rw [hδ] at hlo hhi
  obtain ⟨h1, h2⟩ := cge_k1_mem (m := m) (s := s) (D := D) (q := q) (A := A) (t := q * D)
    (by omega) hD2 rfl hqD hmD htm hlo hhi
  -- digit 0: `δ - q` is a subset sum of the proper divisors, hence of the divisors
  obtain ⟨B, hB, hBsum⟩ := hI (m + s - q * D - q) (by omega) h2
  have hs0 : IsSubsetSum m.divisors (m + s - q * D - q) :=
    ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBsum⟩
  -- digit 1: `1` is a proper divisor of `m > 1`
  have hs1 : IsSubsetSum m.properDivisors 1 :=
    ⟨{1}, by simp [Nat.mem_properDivisors]; omega, by simp⟩
  have key := StarDigits.pseudoperfect_of_digits (M := m) (q := q) (e := 1) hq hqm hm0
    (fun i => if i = 0 then m + s - q * D - q else 1)
    (fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hs0)
    (by simpa using hs1)
    (by
      rw [ArithmeticFunction.sigma_one_apply, pow_one,
        Nat.sum_divisors_eq_sum_properDivisors_add_self, hS]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul,
        mul_one, zero_add, one_ne_zero, ite_true, ite_false]
      omega)
  simpa using key

/-- Link to the code condition: `D(m) < 2m/p` (from the abundance of `m p^∞`) together with Kawane's
`5A ≤ m(1 - 4/p)` (cleared of denominators: `5 A p + 4 m ≤ m p`) gives the hypothesis `2D + 5A ≤ m`. -/
theorem two_D_add_five_A_le {m D A p : ℕ} (hp : 0 < p) (hD : p * D < 2 * m)
    (hcode : 5 * A * p + 4 * m ≤ m * p) : 2 * D + 5 * A ≤ m := by
  by_contra h
  push Not at h
  have h1 : m * p < (2 * D + 5 * A) * p := Nat.mul_lt_mul_of_pos_right h hp
  nlinarith

/-- The first shift: if `⌊(L-1)/q⌋ < z ≤ ⌊(L-1)/q⌋ + g`, then `L ≤ q z ≤ L - 1 + q g`. -/
theorem first_shift {L q z g : ℕ} (hq : 0 < q) (hz1 : (L - 1) / q < z) (hz2 : z ≤ (L - 1) / q + g) :
    L ≤ q * z ∧ q * z ≤ L - 1 + q * g := by
  set x := (L - 1) / q with hx
  have h1 : L - 1 < x * q + q := by rw [hx]; exact Nat.lt_div_mul_add hq
  have h1' : x * q ≤ L - 1 := by rw [hx]; exact Nat.div_mul_le_self _ _
  have h2 : x * q + q ≤ z * q := by
    have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hz1); rwa [Nat.succ_mul] at this
  have h3 : z * q ≤ x * q + g * q := by
    have := Nat.mul_le_mul_right q hz2; rwa [add_mul] at this
  rw [mul_comm q z, mul_comm q g]
  omega

/-- Kawane's CGE, general-`k` regime, `e₆ = 1`: if the subset sums of the proper divisors of `m` contain `[A, s - A]`
and have gaps at most `g` on `[0, s]`, and `q g + 2A ≤ s + 1`, then every abundant `m q` (`q ≥ 3` prime, `q ∤ m`) whose
excess `δ` lies above `s - A` is pseudoperfect: `δ = (δ - q k) + q k` with `k` the first subset sum with
`q k ≥ δ - s + A`. (The upper end `δ < m + A` of the central gap is not needed for this regime.) -/
theorem pseudoperfect_cge_general {m q A g : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hqm : ¬ q ∣ m)
    (hm1 : 1 < m) (hsm : ∑ i ∈ m.properDivisors, i < m) (hI : SymInterval m.properDivisors A)
    (hg1 : 1 ≤ g)
    (hgap : ∀ x < ∑ i ∈ m.properDivisors, i,
      ∃ z, IsSubsetSum m.properDivisors z ∧ x < z ∧ z ≤ x + g)
    (hqg : q * g + 2 * A ≤ ∑ i ∈ m.properDivisors, i + 1)
    (hab : m * q ≤ ∑ i ∈ (m * q).properDivisors, i)
    (hlo : ∑ i ∈ m.properDivisors, i < ∑ i ∈ (m * q).properDivisors, i - m * q + A) :
    (m * q).Pseudoperfect := by
  have hm0 : 0 < m := by omega
  set s := ∑ i ∈ m.properDivisors, i with hs
  set D := m - s with hDdef
  have hS : ∑ i ∈ (m * q).properDivisors, i = s + (m + q * s) :=
    ErdosResearch.SubsetSumPrimeStep.sum_properDivisors_mul_prime' hm0 hq hqm
  have hmq : m * q = q * s + q * D := by
    have : m = s + D := by omega
    rw [this]; ring
  have hδ : ∑ i ∈ (m * q).properDivisors, i - m * q = m + s - q * D := by omega
  have htm : q * D ≤ m + s := by omega
  rw [hδ] at hlo
  -- `L = δ + A - s ≥ 1`; `x₀ = ⌊(L - 1)/q⌋ < s`
  set L := m + s - q * D + A - s with hL
  have h3D : 3 * D ≤ q * D := Nat.mul_le_mul_right D hq3
  have h3s : 3 * s ≤ q * s := Nat.mul_le_mul_right s hq3
  have h3g : 3 * g ≤ q * g := Nat.mul_le_mul_right g hq3
  have hLqs : L - 1 < q * s := by omega
  have hx0 : (L - 1) / q < s := by
    rw [Nat.div_lt_iff_lt_mul hq.pos]; rw [mul_comm] at hLqs; exact hLqs
  obtain ⟨z, hz, hz1, hz2⟩ := hgap _ hx0
  -- `L ≤ q z ≤ L - 1 + q g`
  obtain ⟨hlow, hupp⟩ := first_shift hq.pos hz1 hz2
  obtain ⟨B, hB, hBsum⟩ := hI (m + s - q * D - q * z) (by omega) (by omega)
  have hs0 : IsSubsetSum m.divisors (m + s - q * D - q * z) :=
    ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBsum⟩
  have key := StarDigits.pseudoperfect_of_digits (M := m) (q := q) (e := 1) hq hqm hm0
    (fun i => if i = 0 then m + s - q * D - q * z else z)
    (fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hs0)
    (by simpa using hz)
    (by
      rw [ArithmeticFunction.sigma_one_apply, pow_one,
        Nat.sum_divisors_eq_sum_properDivisors_add_self, hS]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul,
        zero_add, one_ne_zero, ite_true, ite_false]
      omega)
  simpa using key

/-- Link to the code condition of the general regime: `q < D + 2A` and `(g + 2)(D + 2A) ≤ m + 1` give `q g + 2A ≤ s + 1`
(with `s = m - D`). -/
theorem qg_add_two_A_le {m D A q g : ℕ} (hDm : D ≤ m) (hq : q < D + 2 * A)
    (hcode : (g + 2) * (D + 2 * A) ≤ m + 1) : q * g + 2 * A ≤ m - D + 1 := by
  have h1 : q * g ≤ (D + 2 * A) * g := Nat.mul_le_mul_right g hq.le
  have h2 : (g + 2) * (D + 2 * A) = (D + 2 * A) * g + 2 * D + 4 * A := by ring
  omega

end Erdos470Research.KawaneCGE
