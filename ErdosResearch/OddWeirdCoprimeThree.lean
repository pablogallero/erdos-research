module

public import Mathlib
public import ErdosResearch.OddWeird

@[expose] public section

/-!
# Erdős #470: odd numbers prime to 3 with at most six prime factors are deficient

If `n` is odd, `3 ∤ n` and `ω(n) ≤ 6`, then
`σ(n)/n ≤ ∏_{p ∣ n} p/(p - 1) ≤ ∏_{p ∈ {5,7,11,13,17,19}} p/(p - 1) = 323323/165888 < 2`,
so `n` is deficient, and in particular not weird.

In the ω = 6 search (`paper/omega6-draft.md` §2–3) this is the top-level branch `p1 ≥ 5`. The search
covers that branch itself; this module gives a kernel-checked proof of it, independent of the search.

Proof of the middle inequality: with `T = {5,…,19}`, `A = s ∩ T`, `B = s \ T`, `C = T \ s`, we have
`|B| ≤ |C|` (because `|s| ≤ 6 = |T|`), `p/(p - 1) ≤ 19/18` on `B` (there `p ≥ 23`) and `p/(p - 1) ≥ 19/18` on `C`.
So `∏_B ≤ (19/18)^|B| ≤ (19/18)^|C| ≤ ∏_C`, and `∏_s = ∏_A · ∏_B ≤ ∏_A · ∏_C = ∏_T`.
-/

namespace Erdos470Research.CoprimeThree

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- The abundancy factor `p / (p - 1)` of a prime, in `ℚ`. -/
noncomputable def f (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

lemma f_le_of_le {p : ℕ} (hp : 23 ≤ p) : f p ≤ 19 / 18 := by
  unfold f
  have h : (23 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma le_f_of_le {p : ℕ} (hp2 : 2 ≤ p) (hp : p ≤ 19) : 19 / 18 ≤ f p := by
  unfold f
  have h : (p : ℚ) ≤ 19 := by exact_mod_cast hp
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp2
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

lemma nonneg_f {p : ℕ} (hp2 : 2 ≤ p) : 0 ≤ f p := by
  unfold f
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp2
  exact div_nonneg (by linarith) (by linarith)

/-- The six smallest primes other than 2 and 3. -/
def T : Finset ℕ := {5, 7, 11, 13, 17, 19}

lemma prod_T : ∏ p ∈ T, f p = 323323 / 165888 := by
  simp only [T, f]
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  norm_num

/-- A prime `≥ 5` that is not in `T` is at least `23`. -/
lemma le_of_not_mem_T {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hT : p ∉ T) : 23 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;> simp_all [T] <;> norm_num at hp

/-- For a set of at most six primes, all at least 5: `∏ p/(p - 1) ≤ 323323/165888`. -/
theorem prod_f_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) (hcard : s.card ≤ 6) :
    ∏ p ∈ s, f p ≤ 323323 / 165888 := by
  have hTpos : ∀ p ∈ T, 2 ≤ p ∧ p ≤ 19 := by
    intro p hp; simp only [T, mem_insert, mem_singleton] at hp; omega
  -- `|s \ T| ≤ |T \ s|`
  have hcardBC : (s \ T).card ≤ (T \ s).card := by
    have h1 := card_sdiff_add_card_inter s T
    have h2 := card_sdiff_add_card_inter T s
    have hT6 : T.card = 6 := by decide
    rw [inter_comm] at h2
    omega
  have hB : ∏ p ∈ s \ T, f p ≤ (19 / 18 : ℚ) ^ (s \ T).card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun p hp => nonneg_f ?_) (fun p hp => ?_)
    · exact (hs p (mem_sdiff.mp hp).1).1.two_le
    · obtain ⟨hps, hpT⟩ := mem_sdiff.mp hp
      exact f_le_of_le (le_of_not_mem_T (hs p hps).1 (hs p hps).2 hpT)
  have hC : (19 / 18 : ℚ) ^ (T \ s).card ≤ ∏ p ∈ T \ s, f p := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
    have := hTpos p (mem_sdiff.mp hp).1
    exact le_f_of_le this.1 this.2
  have hBC : ∏ p ∈ s \ T, f p ≤ ∏ p ∈ T \ s, f p :=
    hB.trans ((pow_le_pow_right₀ (by norm_num) hcardBC).trans hC)
  have hA : 0 ≤ ∏ p ∈ s ∩ T, f p :=
    prod_nonneg fun p hp => nonneg_f (hs p (mem_inter.mp hp).1).1.two_le
  calc ∏ p ∈ s, f p = (∏ p ∈ s ∩ T, f p) * ∏ p ∈ s \ T, f p := by
        rw [prod_inter_mul_prod_sdiff]
    _ ≤ (∏ p ∈ s ∩ T, f p) * ∏ p ∈ T \ s, f p := mul_le_mul_of_nonneg_left hBC hA
    _ = ∏ p ∈ T, f p := by
        rw [inter_comm, prod_inter_mul_prod_sdiff]
    _ = 323323 / 165888 := prod_T

/-- An odd number prime to 3 with at most six distinct prime factors is deficient. -/
theorem deficient_of_odd_of_not_three_dvd {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (h : n.primeFactors.card ≤ 6) : n.Deficient := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ 5 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    by_contra hlt
    push Not at hlt
    have h2 := hpr.two_le
    interval_cases p
    · exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpd)
    · exact h3 hpd
    · norm_num at hpr
  have hprod := prod_f_le hs h
  have h1 := sigma_mul_prod_sub_one_le n
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℚ) < (p : ℚ) - 1 := fun p hp => by
    have : (5 : ℚ) ≤ p := by exact_mod_cast (hs p hp).2
    linarith
  have hD : (0 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := prod_pos hpos
  -- cast the ℕ inequality to ℚ
  have h1q : (σ 1 n : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) ≤
      (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) := by
    have := (Nat.cast_le (α := ℚ)).mpr h1
    push_cast at this
    convert this using 2
    refine prod_congr rfl fun p hp => ?_
    have : 1 ≤ p := (hs p hp).1.one_lt.le
    rw [Nat.cast_sub this, Nat.cast_one]
  have hfprod : ∏ p ∈ n.primeFactors, f p =
      (∏ p ∈ n.primeFactors, (p : ℚ)) / ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    simp only [f]; rw [prod_div_distrib]
  have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hσ : (σ 1 n : ℚ) < 2 * n := by
    have hle : (σ 1 n : ℚ) ≤ n * ((∏ p ∈ n.primeFactors, (p : ℚ)) /
        ∏ p ∈ n.primeFactors, ((p : ℚ) - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hD]; exact h1q
    rw [← hfprod] at hle
    calc (σ 1 n : ℚ) ≤ n * (323323 / 165888) := hle.trans (mul_le_mul_of_nonneg_left hprod hnq.le)
      _ < 2 * n := by nlinarith
  have hσn : σ 1 n < 2 * n := by exact_mod_cast hσ
  have hsum : σ 1 n = ∑ i ∈ n.properDivisors, i + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

/-- So an odd weird number prime to 3 has at least seven distinct prime factors. -/
theorem not_weird_of_odd_of_not_three_dvd {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n)
    (h : n.primeFactors.card ≤ 6) : ¬ n.Weird := by
  rintro ⟨ha, -⟩
  have hd := deficient_of_odd_of_not_three_dvd hn h3 h
  unfold Nat.Abundant at ha
  unfold Nat.Deficient at hd
  omega

end Erdos470Research.CoprimeThree
