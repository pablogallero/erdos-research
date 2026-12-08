module

public import Mathlib

@[expose] public section

/-!
# Strict monotonicity of the abundancy index along divisibility

If `m ∣ n` with `m ≠ n`, then `σ(m)/m < σ(n)/n` (the divisor `1` of `n` is not of the form
`d * (n / m)` with `d ∣ m`). Consequences (classical; see e.g. Prielipp 1970, the reference of
Mathlib's `FactorisationProperties`):

* `Nat.sigma_mul_lt_sigma_mul`: `k * σ(m) < σ(m * k)` for `m ≠ 0`, `1 < k`.
* `Nat.abundancyIndex_lt_of_dvd`: the strict version of Mathlib's `Nat.abundancyIndex_le_of_dvd`.
* `Nat.abundant_of_dvd_of_not_deficient`: every proper multiple of a non-deficient number is
  abundant; in particular `Nat.Perfect.abundant_of_dvd` (proper multiples of perfect numbers).
* `Nat.deficient_of_dvd_of_not_abundant`: every proper divisor of a non-abundant number is
  deficient; in particular `Nat.Perfect.deficient_of_dvd` (proper divisors of perfect numbers).

Mathlib master (checked 2026-12-08) has only the non-strict `abundancyIndex_le_of_dvd` and
`Abundant.of_dvd`. This is only a Lean check of classical facts. See `notes/erdos-470.md`
(session 170).
-/

namespace Nat

open Finset

/-- Multiplying `m ≠ 0` by `k > 1` strictly increases the sum of divisors more than `k`-fold. -/
theorem sigma_mul_lt_sigma_mul {m k : ℕ} (hm : m ≠ 0) (hk : 1 < k) :
    k * ∑ i ∈ m.divisors, i < ∑ i ∈ (m * k).divisors, i := by
  have hk0 : k ≠ 0 := by omega
  have hmk : m * k ≠ 0 := Nat.mul_ne_zero hm hk0
  have himg : k * ∑ i ∈ m.divisors, i = ∑ i ∈ m.divisors.image (· * k), i := by
    rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h), mul_sum]
    exact sum_congr rfl fun i _ => Nat.mul_comm k i
  rw [himg]
  refine sum_lt_sum_of_subset (i := 1) ?_ (mem_divisors.mpr ⟨one_dvd _, hmk⟩) ?_ Nat.one_pos
    (fun _ _ _ => Nat.zero_le _)
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (dvd_of_mem_divisors hd) k, hmk⟩
  · intro h1
    obtain ⟨d, _, hd⟩ := mem_image.mp h1
    have : d * k = 1 := hd
    have := Nat.eq_one_of_mul_eq_one_left this
    omega

/-- Strict version of `Nat.abundancyIndex_le_of_dvd`. -/
theorem abundancyIndex_lt_of_dvd {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hne : m ≠ n) :
    m.abundancyIndex < n.abundancyIndex := by
  obtain ⟨k, rfl⟩ := hd
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hk0 : k ≠ 0 := by rintro rfl; simp at hn
  have hk : 1 < k := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact h
    · exact absurd (by interval_cases k <;> simp_all) hne
  have key := sigma_mul_lt_sigma_mul hm hk
  have hmq : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hkq : (0 : ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  rw [abundancyIndex, abundancyIndex, div_lt_div_iff₀ hmq (by push_cast; positivity)]
  have key' : (k : ℚ) * (∑ i ∈ m.divisors, i : ℕ) < (∑ i ∈ (m * k).divisors, i : ℕ) := by
    exact_mod_cast key
  push_cast at key' ⊢
  nlinarith

/-- Every proper multiple of a non-deficient (perfect or abundant) number is abundant. -/
theorem abundant_of_dvd_of_not_deficient {m n : ℕ} (h : ¬ m.Deficient) (hd : m ∣ n)
    (hne : m ≠ n) (hn : n ≠ 0) : n.Abundant := by
  obtain ⟨k, rfl⟩ := hd
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hk : 1 < k := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact h
    · exact absurd (by interval_cases k <;> simp_all) hne
  have key := sigma_mul_lt_sigma_mul hm hk
  have hσm : 2 * m ≤ ∑ i ∈ m.divisors, i := by
    rw [sum_divisors_eq_sum_properDivisors_add_self]
    unfold Deficient at h
    omega
  rw [abundant_iff_sum_divisors]
  calc 2 * (m * k) = k * (2 * m) := by ring
    _ ≤ k * ∑ i ∈ m.divisors, i := Nat.mul_le_mul_left k hσm
    _ < _ := key

/-- Every proper divisor of a non-abundant (perfect or deficient) number is deficient. -/
theorem deficient_of_dvd_of_not_abundant {m n : ℕ} (h : ¬ n.Abundant) (hd : m ∣ n)
    (hne : m ≠ n) (hn : n ≠ 0) : m.Deficient := by
  by_contra hmd
  exact h (abundant_of_dvd_of_not_deficient hmd hd hne hn)

/-- Every proper multiple of a perfect number is abundant. -/
theorem Perfect.abundant_of_dvd {m n : ℕ} (h : m.Perfect) (hd : m ∣ n) (hne : m ≠ n)
    (hn : n ≠ 0) : n.Abundant :=
  abundant_of_dvd_of_not_deficient
    (fun hdef => by unfold Deficient at hdef; rw [h.1] at hdef; exact lt_irrefl _ hdef) hd hne hn

/-- Every proper divisor of a perfect number is deficient. -/
theorem Perfect.deficient_of_dvd {m n : ℕ} (h : n.Perfect) (hd : m ∣ n) (hne : m ≠ n) :
    m.Deficient :=
  deficient_of_dvd_of_not_abundant
    (fun hab => by unfold Abundant at hab; rw [h.1] at hab; exact lt_irrefl _ hab) hd hne h.2.ne'

end Nat
