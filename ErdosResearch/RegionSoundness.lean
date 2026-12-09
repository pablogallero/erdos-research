module

public import Mathlib

@[expose] public section

/-!
# Soundness of the near-equality region test (`3 ∤ n`, ω = 7 check)

See `scripts/coprime3_omega7/exact.c` / `region.c`, `paper/omega6-draft.md` §6 and `notes/erdos-470.md` (sessions 176, 179).

The check enumerates the primitive abundant exponent vectors `m` with every exponent `a_i ≤ CAP_i`. A vector with
some exponents above their caps (the set `T ≠ ∅`) is excluded by the *region test*: send the `T`-exponents to infinity, so
each `T`-factor `σ(p^a)/p^a = p/(p-1) · (1 - p^{-(a+1)})` becomes `p/(p-1)`. Call the resulting abundancy `A_T`. The test
flags the rest vector iff `2 < A_T` and `A_T · (1 - ε_T) ≤ 2`, with `ε_T = ∑_{i∈T} p_i^{-(CAP_i+1)}`. No flag means
no primitive abundant vector in region `T`.

This module proves the inequality behind that claim, abstractly:

* `one_sub_sum_le_prod_one_sub`: `1 - ∑ x_i ≤ ∏ (1 - x_i)` for `x_i ∈ [0, 1]` (Weierstrass product inequality).
* `region_flag`: if `A(m) = A_T · ∏_{i∈T} (1 - y_i) > 2` (abundant) and, for some `j ∈ T`, the vector `m - e_j`, whose abundancy is
  `A_T · (1 - y'_j) · ∏_{i∈T, i≠j} (1 - y_i)`, is `≤ 2` (primitivity), where `0 ≤ y_i ≤ ε_i ≤ 1` and `0 ≤ y'_j ≤ ε_j`,
  then `2 < A_T` and `A_T · (1 - ∑_{i∈T} ε_i) ≤ 2`, i.e. the rest vector of `m` is flagged.
* `sigma_prime_pow_div`: the factor identity `σ(p^a)/p^a = p/(p-1) · (1 - 1/p^(a+1))` for `p ≥ 2`.

The instance: `y_i = 1/p_i^(a_i+1) ≤ 1/p_i^(CAP_i+1) = ε_i` because `a_i > CAP_i`, and `y'_j = 1/p_j^(a_j) ≤ ε_j` for the same reason.
-/

namespace RegionSoundness

open Finset

/-- Weierstrass product inequality: `1 - ∑ x_i ≤ ∏ (1 - x_i)` when every `x_i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, x i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [h1' i hi]) (fun i hi => by linarith [h0' i hi])
    have hxa0 := h0 a (mem_insert_self a s)
    have ih' := ih h0' h1'
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left hP1 hxa0]

/-- The region test is sound: a primitive abundant vector with the coordinates of `T` above their caps has its
rest vector flagged (`2 < A_T` and `A_T · (1 - ∑ ε) ≤ 2`). -/
theorem region_flag {ι : Type*} [DecidableEq ι] (T : Finset ι) (j : ι) (hj : j ∈ T)
    (A : ℝ) (hA : 0 ≤ A) (y ε : ι → ℝ) (yj : ℝ)
    (hy0 : ∀ i ∈ T, 0 ≤ y i) (hyε : ∀ i ∈ T, y i ≤ ε i) (hε1 : ∀ i ∈ T, ε i ≤ 1)
    (hyj0 : 0 ≤ yj) (hyjε : yj ≤ ε j)
    (habund : 2 < A * ∏ i ∈ T, (1 - y i))
    (hprim : A * ((1 - yj) * ∏ i ∈ T.erase j, (1 - y i)) ≤ 2) :
    2 < A ∧ A * (1 - ∑ i ∈ T, ε i) ≤ 2 := by
  constructor
  · have hP1 : ∏ i ∈ T, (1 - y i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [hyε i hi, hε1 i hi]) (fun i hi => by linarith [hy0 i hi])
    nlinarith [mul_le_mul_of_nonneg_left hP1 hA]
  · set y' : ι → ℝ := Function.update y j yj with hy'
    have hprod : (1 - yj) * ∏ i ∈ T.erase j, (1 - y i) = ∏ i ∈ T, (1 - y' i) := by
      rw [← mul_prod_erase T (fun i => 1 - y' i) hj]
      congr 1
      · simp [hy']
      · refine prod_congr rfl (fun i hi => ?_)
        simp [hy', Function.update_of_ne (ne_of_mem_erase hi)]
    have hy'0 : ∀ i ∈ T, 0 ≤ y' i := by
      intro i hi; by_cases h : i = j
      · subst h; simpa [hy'] using hyj0
      · simpa [hy', Function.update_of_ne h] using hy0 i hi
    have hy'ε : ∀ i ∈ T, y' i ≤ ε i := by
      intro i hi; by_cases h : i = j
      · subst h; simpa [hy'] using hyjε
      · simpa [hy', Function.update_of_ne h] using hyε i hi
    have hW := one_sub_sum_le_prod_one_sub T y' hy'0 (fun i hi => (hy'ε i hi).trans (hε1 i hi))
    have hsum : ∑ i ∈ T, y' i ≤ ∑ i ∈ T, ε i := sum_le_sum hy'ε
    rw [hprod] at hprim
    have : 1 - ∑ i ∈ T, ε i ≤ ∏ i ∈ T, (1 - y' i) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hA]

/-- The abundancy factor of a prime power: `σ(p^a)/p^a = p/(p-1) · (1 - 1/p^(a+1))` (here for any `p ≥ 2`). -/
theorem sigma_prime_pow_div (p a : ℕ) (hp : 2 ≤ p) :
    ((∑ k ∈ range (a + 1), (p : ℝ) ^ k) / (p : ℝ) ^ a) = (p : ℝ) / (p - 1) * (1 - 1 / (p : ℝ) ^ (a + 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by linarith)
  rw [geom_sum_eq (by linarith : (p : ℝ) ≠ 1)]
  field_simp
  ring

end RegionSoundness
