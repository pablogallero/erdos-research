module

public import Mathlib
public import ErdosResearch.KawaneDualBound

@[expose] public section

/-!
# Erdős Problem 470: the exponent bound of Kawane's Pareto step (`min_e_for_A`), in Lean

See `notes/kawane-v3-review.md` (sessions 182 and 208) and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3),
`scripts/verify_part1_opan6_full.cpp`, lines 895–915 (`min_e_for_A`) and 962–983 (its use in `find_minA_fixed`).

Inside a sliver, Kawane enumerates the exponent `e` of a prime `p` only up to a bound `e_hi`. To get it, he first sends `p`'s
exponent to infinity and computes `A`, the least abundancy index `> 2` over the completions of the other primes. Then
`e_hi` is the least `e` with `(A.num - 2 A.den) · p^(e+1) > A.num`. The step is sound because:

* `abundancyIndex_prime_pow_mul_eq`: for `p ∤ u`, `I(p^e u) · p^(e+1) = I(u) · p/(p-1) · (p^(e+1) - 1)`, i.e.
  `I(p^e u) = A_∞ (1 - p^-(e+1))` with `A_∞ = I(u) · p/(p-1)` the abundancy with `p`'s exponent sent to infinity.
* `code_test_iff`: the integer test on `A = N/D` is `A < (A - 2) · p^(e+1)` over `ℚ`.
* `two_lt_abundancyIndex_of_code`: if `A ≤ A_∞` and the test holds at `e`, then `I(p^e u) > 2`.
* `two_lt_abundancyIndex_of_code_of_le`: the test is monotone in `e`, so `I(p^e' u) > 2` for every `e' ≥ e`.
* `abundant_of_code_of_lt`: for `e' > e`, `p^e u` is a non-deficient proper divisor of `p^e' u`. So `p^e' u` is not
  primitive, and no primitive candidate is lost by stopping at `e_hi`.

Completions with `A_∞ ≤ 2` need no bound: `I(p^e u) < A_∞` (`abundancyIndex_prime_pow_lt`), so they are deficient for every `e`.
This proves the step from its stated hypotheses. That `A` really is the minimum over the completions (the recursion of
`find_minA_fixed`) was audited on paper in session 182 and is not formalised here.
-/

namespace Erdos470Research.KawanePareto

open Erdos470Research.KawaneDualBound
open scoped ArithmeticFunction.sigma

/-- `I(p^e u) · p^(e+1) · (p - 1) = I(u) · p · (p^(e+1) - 1)` for `p ∤ u`. -/
theorem abundancyIndex_prime_pow_mul_eq {p e u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (p ^ e * u).abundancyIndex * (p : ℚ) ^ (e + 1) * ((p : ℚ) - 1) =
      u.abundancyIndex * p * ((p : ℚ) ^ (e + 1) - 1) := by
  have hcop : (p ^ e).Coprime u := Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).2 hpu)
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := by have := hp.pos; positivity
  rw [abundancyIndex_mul hcop, abundancyIndex_eq (p ^ e), ← sigma_prime_pow_mul_sub (e := e) hp]
  push_cast
  field_simp
  ring

/-- Kawane's integer test `(N - 2D) · p^(e+1) > N` is `A < (A - 2) · p^(e+1)` for `A = N/D`. -/
theorem code_test_iff {N D P : ℕ} (hD : 0 < D) (hP : 1 ≤ P) :
    N < (N - 2 * D) * P ↔ (N : ℚ) / D < ((N : ℚ) / D - 2) * P := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  rw [show ((N : ℚ) / D - 2) * P = ((N : ℚ) - 2 * D) * P / D by field_simp, div_lt_div_iff_of_pos_right hD']
  constructor
  · intro h
    have h2 : 2 * D ≤ N := by
      by_contra hc
      rw [Nat.sub_eq_zero_of_le (by omega), zero_mul] at h
      omega
    have : ((N - 2 * D : ℕ) : ℚ) = (N : ℚ) - 2 * D := by push_cast [h2]; ring
    have h' : ((N : ℕ) : ℚ) < ((N - 2 * D : ℕ) : ℚ) * (P : ℚ) := by exact_mod_cast h
    rw [this] at h'
    exact h'
  · intro h
    have hP' : (1 : ℚ) ≤ P := by exact_mod_cast hP
    have h2 : 2 * D ≤ N := by
      by_contra hc
      have hc' : (N : ℚ) - 2 * D < 0 := by
        have : (N : ℚ) < 2 * D := by exact_mod_cast (show N < 2 * D by omega)
        linarith
      nlinarith [Nat.cast_nonneg (α := ℚ) N]
    have : ((N - 2 * D : ℕ) : ℚ) = (N : ℚ) - 2 * D := by push_cast [h2]; ring
    have h' : ((N : ℕ) : ℚ) < ((N - 2 * D : ℕ) : ℚ) * (P : ℚ) := by rw [this]; exact h
    exact_mod_cast h'

/-- The test forces `A > 2`. -/
theorem two_lt_of_code {A P : ℚ} (hP : 1 ≤ P) (h : A < (A - 2) * P) : 2 < A := by
  by_contra hc
  push Not at hc
  nlinarith

/-- The Pareto bound: if `A ≤ A_∞ = I(u) · p/(p-1)` and `A < (A - 2) · p^(e+1)`, then `p^e u` is abundant. -/
theorem two_lt_abundancyIndex_of_code {p e u : ℕ} {A : ℚ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (hA : A * ((p : ℚ) - 1) ≤ u.abundancyIndex * p) (hcode : A < (A - 2) * (p : ℚ) ^ (e + 1)) :
    2 < (p ^ e * u).abundancyIndex := by
  have key := abundancyIndex_prime_pow_mul_eq (e := e) hp hpu
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  set P : ℚ := (p : ℚ) ^ (e + 1) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hp1.le
  have hA2 := two_lt_of_code hP1 hcode
  -- `I(p^e u) · P · (p-1) = I(u) p (P-1) ≥ A (p-1)(P-1) > 2 P (p-1)`
  have h1 : A * ((p : ℚ) - 1) * (P - 1) ≤ u.abundancyIndex * p * (P - 1) :=
    mul_le_mul_of_nonneg_right hA (by linarith)
  have h2 : 2 * P * ((p : ℚ) - 1) < A * ((p : ℚ) - 1) * (P - 1) := by
    have : 2 * P < A * (P - 1) := by nlinarith
    nlinarith
  have hpos : 0 < P * ((p : ℚ) - 1) := by nlinarith
  by_contra hc
  push Not at hc
  have : (p ^ e * u).abundancyIndex * P * ((p : ℚ) - 1) ≤ 2 * P * ((p : ℚ) - 1) := by
    have := mul_le_mul_of_nonneg_right hc hpos.le
    nlinarith
  linarith

/-- The test is monotone in `e`, so every exponent `e' ≥ e` gives an abundant `p^e' u`. -/
theorem two_lt_abundancyIndex_of_code_of_le {p e e' u : ℕ} {A : ℚ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (hA : A * ((p : ℚ) - 1) ≤ u.abundancyIndex * p) (hcode : A < (A - 2) * (p : ℚ) ^ (e + 1))
    (hle : e ≤ e') : 2 < (p ^ e' * u).abundancyIndex := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hA2 := two_lt_of_code (one_le_pow₀ hp1) hcode
  apply two_lt_abundancyIndex_of_code hp hpu hA
  have : (p : ℚ) ^ (e + 1) ≤ (p : ℚ) ^ (e' + 1) := pow_le_pow_right₀ hp1 (by omega)
  nlinarith

/-- Stopping at `e_hi` loses no primitive candidate: for `e' > e`, `p^e' u` has the non-deficient proper divisor
`p^e u`, so it is abundant and not primitive. -/
theorem abundant_of_code_of_lt {p e e' u : ℕ} {A : ℚ} (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : u ≠ 0)
    (hA : A * ((p : ℚ) - 1) ≤ u.abundancyIndex * p) (hcode : A < (A - 2) * (p : ℚ) ^ (e + 1))
    (hlt : e < e') : (p ^ e' * u).Abundant ∧ ¬ (p ^ e * u).Deficient := by
  have hI := two_lt_abundancyIndex_of_code hp hpu hA hcode
  have hm : p ^ e * u ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu
  have hn : p ^ e' * u ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu
  have hd : p ^ e * u ∣ p ^ e' * u := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hlt.le) u
  have hne : p ^ e * u ≠ p ^ e' * u := by
    intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hu) h
    exact absurd (Nat.pow_right_injective hp.two_le this) hlt.ne
  exact ⟨abundant_of_lo hn hd hne hI.le, not_deficient_of_lo hm hI.le⟩

/-- The code-level statement: with `A = N/D` (`D > 0`), `A ≤ A_∞`, and Kawane's integer test at `e`, every
`p^e' u` with `e' > e` is abundant with a non-deficient proper divisor (not primitive). -/
theorem not_primitive_of_min_e_for_A {p e e' u N D : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : u ≠ 0)
    (hD : 0 < D) (hA : (N : ℚ) / D * ((p : ℚ) - 1) ≤ u.abundancyIndex * p)
    (hcode : N < (N - 2 * D) * p ^ (e + 1)) (hlt : e < e') :
    (p ^ e' * u).Abundant ∧ ¬ (p ^ e * u).Deficient := by
  have hP : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  have h := (code_test_iff hD hP).1 hcode
  push_cast at h
  exact abundant_of_code_of_lt hp hpu hu hA h hlt

end Erdos470Research.KawanePareto
