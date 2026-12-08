module

public import Mathlib

@[expose] public section

/-!
# Closing lemma of the ω = 6 search (#470): the easy direction

For `3 ∤ m`, `ρ(3 ^ E) = σ(3 ^ E) / 3 ^ E = (3 ^ (E + 1) - 1) / (2 · 3 ^ E) < 3 / 2`. So if `3 ^ E · m` is
non-deficient, then `ρ(m) ≥ 4 · 3 ^ E / (3 ^ (E + 1) - 1) > 4 / 3`. This module proves that direction, for every `E`, in
both its sharp form (`sigma_one_bound_of_three_pow_mul`) and its weak form (`four_mul_lt_three_mul_sigma_one`).

The converse (for `E ≥ 51` and the `m` of the search, `ρ(m) > 4 / 3` already implies that `3 ^ E · m` is non-deficient) is
the exhaustive computation `scripts/three_e0_exact.py 5 51` (session 162, `notes/root-loop-3.md` §8). It is NOT formalised here.
-/

namespace ErdosResearch.ThreePow

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `2 · (1 + 3 + ⋯ + 3 ^ (n - 1)) + 1 = 3 ^ n`. -/
theorem two_mul_geom_three_add_one (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, 3 ^ k) + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- `2 · σ(3 ^ E) + 1 = 3 ^ (E + 1)`. -/
theorem two_mul_sigma_one_three_pow_add_one (E : ℕ) :
    2 * σ 1 (3 ^ E) + 1 = 3 ^ (E + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  exact two_mul_geom_three_add_one (E + 1)

/-- Sharp form: if `3 ∤ m` and `3 ^ E · m` is non-deficient, then
`4 · 3 ^ E · m + σ(m) ≤ 3 ^ (E + 1) · σ(m)`, i.e. `ρ(m) ≥ 4 · 3 ^ E / (3 ^ (E + 1) - 1)`. -/
theorem sigma_one_bound_of_three_pow_mul {E m : ℕ} (hm : ¬ 3 ∣ m)
    (h : 2 * (3 ^ E * m) ≤ σ 1 (3 ^ E * m)) :
    4 * 3 ^ E * m + σ 1 m ≤ 3 ^ (E + 1) * σ 1 m := by
  have hcop : Nat.Coprime (3 ^ E) m :=
    Nat.Coprime.pow_left E ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have hg := two_mul_sigma_one_three_pow_add_one E
  -- `4 · 3^E · m ≤ 2 σ(3^E) σ(m) = (3^(E+1) - 1) σ(m)`
  have h2 : 4 * 3 ^ E * m ≤ (2 * σ 1 (3 ^ E)) * σ 1 m := by
    calc 4 * 3 ^ E * m = 2 * (2 * (3 ^ E * m)) := by ring
      _ ≤ 2 * (σ 1 (3 ^ E) * σ 1 m) := Nat.mul_le_mul_left 2 h
      _ = (2 * σ 1 (3 ^ E)) * σ 1 m := by ring
  calc 4 * 3 ^ E * m + σ 1 m ≤ (2 * σ 1 (3 ^ E)) * σ 1 m + σ 1 m := Nat.add_le_add_right h2 _
    _ = (2 * σ 1 (3 ^ E) + 1) * σ 1 m := by ring
    _ = 3 ^ (E + 1) * σ 1 m := by rw [hg]

/-- Weak form: if `3 ∤ m` and `3 ^ E · m` is non-deficient, then `ρ(m) > 4 / 3`, i.e. `4 m < 3 σ(m)`. -/
theorem four_mul_lt_three_mul_sigma_one {E m : ℕ} (hm : ¬ 3 ∣ m)
    (h : 2 * (3 ^ E * m) ≤ σ 1 (3 ^ E * m)) :
    4 * m < 3 * σ 1 m := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero 3))
  have hs : 0 < σ 1 m := sigma_pos 1 m hm0.ne'
  have hb := sigma_one_bound_of_three_pow_mul hm h
  have h3 : 0 < 3 ^ E := by positivity
  have hlt : 3 ^ E * (4 * m) < 3 ^ E * (3 * σ 1 m) := by
    have : 3 ^ E * (4 * m) = 4 * 3 ^ E * m := by ring
    have : 3 ^ E * (3 * σ 1 m) = 3 ^ (E + 1) * σ 1 m := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

end ErdosResearch.ThreePow
