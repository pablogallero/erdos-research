/-
Copyright (c) 2026 AUTHOR (to be decided by Pablo Gallero). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AUTHOR
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

/-!
# Euler's theorem on odd perfect numbers

(Repo copy of the new file in `notes/mathlib-upstream-3.patch`, kept here so that the Lean CI checks it.
Keep both in sync. Nothing has been submitted upstream.)

We prove that every odd perfect number `n` has the form `n = p ^ k * m ^ 2` with `p` prime,
`p ≡ k ≡ 1 (mod 4)` and `p ∤ m` (Euler, 1747). As consequences,
`n ≡ 1 (mod 4)` and Touchard's congruence (1953): `n ≡ 1 (mod 12)` or `n ≡ 9 (mod 36)`.

## Main results

* `Nat.Perfect.exists_eq_prime_pow_mul_sq_of_odd`: Euler's form of an odd perfect number.
* `Nat.Perfect.mod_four_eq_one_of_odd`: an odd perfect number is `≡ 1 (mod 4)`.
* `Nat.Perfect.mod_twelve_eq_one_or_mod_thirtySix_eq_nine_of_odd`: Touchard's congruence: an odd
  perfect number is `≡ 1 (mod 12)` or `≡ 9 (mod 36)`.
* `Nat.sigma_one_mul_prod_sub_one_le`: the abundancy index `σ₁(n) / n` is at most
  `∏_{p ∣ n} p / (p - 1)`.
* `Nat.deficient_of_odd_of_card_primeFactors_le_two`: an odd number with at most two distinct prime
  factors is deficient.
* `Nat.Perfect.three_le_card_primeFactors_of_odd`: an odd perfect number has at least three
  distinct prime factors.
* `Nat.Perfect.not_dvd_one_hundred_five_of_odd`: an odd perfect number is not divisible by `105`
  (Sylvester, 1888).
* `Nat.Perfect.four_le_card_primeFactors_of_odd`: an odd perfect number has at least four distinct
  prime factors (Sylvester, 1888; Gradstein, 1925).
* `Nat.Perfect.minFac_le_card_primeFactors_add_one`: the smallest prime factor of a perfect number
  `n` is at most `ω(n) + 1` (Servais, 1888).

## Tags

perfect number, odd perfect number, Euler
-/

public section

namespace Nat

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma


/-- Geometric sums of even length factor through `1 + p`. -/
theorem sum_range_two_mul_pow (p j : ℕ) :
    ∑ i ∈ range (2 * j), p ^ i = (1 + p) * ∑ i ∈ range j, p ^ (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- For odd `p`, the sum `∑_{i ≤ e} p ^ i` is even iff `e` is odd. -/
theorem even_sum_range_pow_iff_odd {p : ℕ} (hp : Odd p) (e : ℕ) :
    Even (∑ i ∈ range (e + 1), p ^ i) ↔ Odd e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.even_add, ih]
    have : ¬ Even (p ^ (e + 1)) := Nat.not_even_iff_odd.mpr (hp.pow)
    simp only [this, iff_false, Nat.not_odd_iff_even, Nat.odd_add_one]

theorem even_sigma_one_prime_pow_iff {p : ℕ} (hp : p.Prime) (hpo : Odd p) (e : ℕ) :
    Even (σ 1 (p ^ e)) ↔ Odd e := by
  rw [sigma_one_apply_prime_pow hp]
  exact even_sum_range_pow_iff_odd hpo e

/-- The key local step: if `p` is odd, `k` is odd and `4 ∤ σ(p ^ k)`, then
`p ≡ k ≡ 1 (mod 4)`. -/
theorem mod_four_eq_one_of_not_four_dvd_sigma_one {p k : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hk : Odd k) (h4 : ¬ 4 ∣ σ 1 (p ^ k)) : p % 4 = 1 ∧ k % 4 = 1 := by
  obtain ⟨j, rfl⟩ := hk
  rw [sigma_one_apply_prime_pow hp, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
    sum_range_two_mul_pow] at h4
  have hpo' : p % 2 = 1 := Nat.odd_iff.mp hpo
  -- `S = ∑ p^(2i)` has the parity of `j + 1`.
  have hpar : Even (∑ i ∈ range (j + 1), p ^ (2 * i)) ↔ Odd (j + 1 - 1 + 0) := by
    have := even_sum_range_pow_iff_odd (p := p ^ 2) (hpo.pow) j
    simpa [← pow_mul] using this
  simp only [Nat.add_sub_cancel, add_zero] at hpar
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · refine ⟨hp4, ?_⟩
    by_contra hj
    have hjo : Odd j := by
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | h
      · exact absurd (by omega) hj
      · exact h
    obtain ⟨t, ht⟩ := hpar.mpr hjo
    apply h4
    rw [ht]
    have : 2 ∣ 1 + p := by omega
    obtain ⟨u, hu⟩ := this
    exact ⟨u * t, by rw [hu]; ring⟩
  · exfalso
    apply h4
    exact Dvd.dvd.mul_right (by omega) _

/-- **Euler's theorem on odd perfect numbers.** An odd perfect number has the form
`p ^ k * m ^ 2` with `p` prime, `p ≡ k ≡ 1 (mod 4)` and `p ∤ m`. -/
theorem Perfect.exists_eq_prime_pow_mul_sq_of_odd {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    ∃ p k m : ℕ, p.Prime ∧ p % 4 = 1 ∧ k % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ k * m ^ 2 := by
  classical
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  set S := n.primeFactors with hSdef
  set f : ℕ → ℕ := fun q ↦ σ 1 (q ^ n.factorization q) with hf
  have hprod : σ 1 n = ∏ q ∈ S, f q := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hoddS : ∀ q ∈ S, Odd q := fun q hq ↦
    (odd_mul.mp (Nat.mul_div_cancel' (dvd_of_mem_primeFactors hq) ▸ hn)).1
  have hprS : ∀ q ∈ S, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  set T := S.filter (fun q ↦ Even (f q)) with hT
  have hsplit :
      σ 1 n = (∏ q ∈ T, f q) * ∏ q ∈ S.filter (fun q ↦ ¬ Even (f q)), f q := by
    rw [hprod, prod_filter_mul_prod_filter_not]
  have hrest : Odd (∏ q ∈ S.filter (fun q ↦ ¬ Even (f q)), f q) := by
    apply prod_induction _ Odd (fun a b ha hb ↦ ha.mul hb) odd_one
    intro q hq
    exact Nat.not_even_iff_odd.mp (mem_filter.mp hq).2
  have hdvdT : 2 ^ T.card ∣ ∏ q ∈ T, f q := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun q hq ↦ even_iff_two_dvd.mp (mem_filter.mp hq).2)
  have hcard : T.card = 1 := by
    rcases Nat.lt_or_ge T.card 1 with h | h
    · exfalso
      have hT0 : T = ∅ := card_eq_zero.mp (by omega)
      rw [hT0, prod_empty, one_mul] at hsplit
      have : Odd (σ 1 n) := hsplit ▸ hrest
      rw [hσ] at this
      exact Nat.not_even_iff_odd.mpr this (even_two_mul n)
    · rcases Nat.lt_or_ge T.card 2 with h' | h'
      · omega
      · exfalso
        have h4 : 4 ∣ σ 1 n := by
          rw [hsplit]
          exact Dvd.dvd.mul_right ((pow_dvd_pow 2 h').trans hdvdT) _
        rw [hσ] at h4
        omega
  obtain ⟨p, hTp⟩ := card_eq_one.mp hcard
  have hpT : p ∈ T := by rw [hTp]; exact mem_singleton_self p
  have hpS : p ∈ S := (mem_filter.mp hpT).1
  have hpev : Even (f p) := (mem_filter.mp hpT).2
  have hpp : p.Prime := hprS p hpS
  set k := n.factorization p with hk
  have hko : Odd k := (even_sigma_one_prime_pow_iff hpp (hoddS p hpS) k).mp hpev
  have h4 : ¬ 4 ∣ σ 1 (p ^ k) := by
    intro h4
    have : 4 ∣ σ 1 n := by
      rw [hsplit, hTp, prod_singleton]
      exact Dvd.dvd.mul_right h4 _
    rw [hσ] at this
    omega
  obtain ⟨hp4, hk4⟩ := mod_four_eq_one_of_not_four_dvd_sigma_one hpp (hoddS p hpS) hko h4
  -- every other exponent is even
  have hev : ∀ q ∈ S.erase p, Even (n.factorization q) := by
    intro q hq
    obtain ⟨hqp, hqS⟩ := mem_erase.mp hq
    have hqT : q ∉ T := by rw [hTp]; simpa using hqp
    have hfq : ¬ Even (f q) := fun h ↦ hqT (mem_filter.mpr ⟨hqS, h⟩)
    rw [even_sigma_one_prime_pow_iff (hprS q hqS) (hoddS q hqS)] at hfq
    exact Nat.not_odd_iff_even.mp hfq
  refine ⟨p, k, ∏ q ∈ S.erase p, q ^ (n.factorization q / 2), hpp, hp4, hk4, ?_, ?_⟩
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := hpp.prime.dvd_finsetProd_iff _ |>.mp hdvd
    obtain ⟨hqp, hqS⟩ := mem_erase.mp hq
    have := (Nat.prime_dvd_prime_iff_eq hpp (hprS q hqS)).mp (hpp.dvd_of_dvd_pow hpq)
    exact hqp this.symm
  · conv_lhs => rw [prod_primeFactors_pow_factorization hn0]
    rw [← mul_prod_erase S _ hpS, ← prod_pow]
    congr 1
    refine prod_congr rfl (fun q hq ↦ ?_)
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hev q hq))]

/-- Corollary of Euler's form: an odd perfect number is `≡ 1 (mod 4)`. -/
theorem Perfect.mod_four_eq_one_of_odd {n : ℕ} (hperf : n.Perfect) (hn : Odd n) : n % 4 = 1 := by
  obtain ⟨p, k, m, -, hp4, hk4, -, rfl⟩ := hperf.exists_eq_prime_pow_mul_sq_of_odd hn
  have hm : Odd m := by
    rcases Nat.even_or_odd m with h | h
    · exact absurd (Nat.even_pow.mpr ⟨h, two_ne_zero⟩)
        (Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp hn).2)
    · exact h
  obtain ⟨t, rfl⟩ := hm
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 1 := ⟨k / 4, by omega⟩
  have hpk : p ^ (4 * j + 1) % 4 = 1 := by
    rw [Nat.pow_mod, hp4]; simp
  have hsq : (2 * t + 1) ^ 2 % 4 = 1 := by ring_nf; omega
  rw [Nat.mul_mod, hpk, hsq]

private theorem add_mod_three_eq_zero_of_mul_mod {d e : ℕ} (h : d * e % 3 = 2) :
    (d + e) % 3 = 0 := by
  rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with ha | ha | ha <;>
  rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with hb | hb | hb <;>
  simp [Nat.mul_mod, Nat.add_mod, ha, hb] at h ⊢

/-- If `n ≡ 2 (mod 3)`, then `3 ∣ σ(n)`: pair each divisor `d` with `n / d`. -/
theorem three_dvd_sigma_one_of_mod_three {n : ℕ} (h : n % 3 = 2) : 3 ∣ σ 1 n := by
  have h2 : 2 * σ 1 n = ∑ d ∈ n.divisors, (d + n / d) := by
    rw [sum_add_distrib, sum_div_divisors n (fun d ↦ d), sigma_one_apply, two_mul]
  have h3 : 3 ∣ 2 * σ 1 n := by
    rw [h2]
    refine dvd_sum (fun d hd ↦ Nat.dvd_of_mod_eq_zero ?_)
    apply add_mod_three_eq_zero_of_mul_mod
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), h]
  omega

/-- **Touchard's congruence (1953).** An odd perfect number is `≡ 1 (mod 12)` or
`≡ 9 (mod 36)`. -/
theorem Perfect.mod_twelve_eq_one_or_mod_thirtySix_eq_nine_of_odd {n : ℕ} (hperf : n.Perfect)
    (hn : Odd n) :
    n % 12 = 1 ∨ n % 36 = 9 := by
  have h4 := hperf.mod_four_eq_one_of_odd hn
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  by_cases h3 : 3 ∣ n
  · right
    obtain ⟨p, k, m, hp, hp4, -, -, rfl⟩ := hperf.exists_eq_prime_pow_mul_sq_of_odd hn
    have h3m : 3 ∣ m := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
          (Nat.prime_three.dvd_of_dvd_pow h)
        omega
      · exact Nat.prime_three.dvd_of_dvd_pow h
    obtain ⟨t, rfl⟩ := h3m
    have : 9 ∣ p ^ k * (3 * t) ^ 2 := ⟨p ^ k * t ^ 2, by ring⟩
    omega
  · left
    have : n % 3 ≠ 2 := by
      intro h
      have := three_dvd_sigma_one_of_mod_three h
      rw [hσ] at this
      omega
    omega

/-! ### Odd perfect numbers have at least three prime factors -/

/-- `(p - 1) * σ₁(p ^ k) ≤ p ^ k * p`: the prime power case of `sigma_one_mul_prod_sub_one_le`. -/
theorem sub_one_mul_sigma_one_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * σ 1 (p ^ k) ≤ p ^ k * p := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    nlinarith [ih]

/-- The abundancy index `σ₁(n) / n` is at most `∏_{p ∣ n} p / (p - 1)`, stated in `ℕ`. -/
theorem sigma_one_mul_prod_sub_one_le (n : ℕ) :
    σ 1 n * ∏ p ∈ n.primeFactors, (p - 1) ≤ n * ∏ p ∈ n.primeFactors, p := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  calc σ 1 n * ∏ p ∈ n.primeFactors, (p - 1)
      = ∏ p ∈ n.primeFactors, ((p - 1) * σ 1 (p ^ n.factorization p)) := by
        rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hn, Finsupp.prod,
          Nat.support_factorization, ← prod_mul_distrib]
        exact prod_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) :=
        prod_le_prod fun p hp ↦ sub_one_mul_sigma_one_prime_pow_le (prime_of_mem_primeFactors hp) _
    _ = n * ∏ p ∈ n.primeFactors, p := by
        rw [prod_mul_distrib, ← prod_primeFactors_pow_factorization hn]

/-- For a set `s` of at most two odd primes, `8 * ∏ p ≤ 15 * ∏ (p - 1)`, i.e.
`∏_{p ∈ s} p / (p - 1) ≤ (3 / 2) * (5 / 4)`. -/
private theorem eight_mul_prod_le_fifteen_mul_prod_sub_one {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) (hcard : s.card ≤ 2) :
    8 * ∏ p ∈ s, p ≤ 15 * ∏ p ∈ s, (p - 1) := by
  have h3 : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1 := fun p hp ↦ by
    have h2 := (hs p hp).1.two_le
    have ho := Nat.odd_iff.mp (hs p hp).2
    omega
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h | h | h
  · simp [card_eq_zero.mp h]
  · obtain ⟨p, rfl⟩ := card_eq_one.mp h
    have := h3 p (mem_singleton_self p)
    simp only [prod_singleton]
    omega
  · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h
    obtain ⟨hp, hp2⟩ := h3 p (by simp)
    obtain ⟨hq, hq2⟩ := h3 q (by simp)
    rw [prod_pair hpq, prod_pair hpq]
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + 3 := ⟨q - 3, by omega⟩
    simp only [show ∀ x, x + 3 - 1 = x + 2 from fun _ ↦ rfl]
    -- `p ≠ q` are both odd, so one of `a, b` is at least `2`
    rcases Nat.lt_or_ge a 2 with ha | ha
    · nlinarith [(by omega : 2 ≤ b)]
    · nlinarith

/-- An odd number with at most two distinct prime factors is deficient:
its abundancy index is at most `(3 / 2) * (5 / 4) = 15 / 8 < 2`. -/
theorem deficient_of_odd_of_card_primeFactors_le_two {n : ℕ} (hn : Odd n)
    (h : n.primeFactors.card ≤ 2) : n.Deficient := by
  have hn0 : 0 < n := hn.pos
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ Odd p := fun p hp ↦
    ⟨prime_of_mem_primeFactors hp, (Nat.odd_mul.mp (by
      rwa [Nat.mul_div_cancel' (dvd_of_mem_primeFactors hp)] : Odd (p * (n / p)))).1⟩
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp ↦ by have := (hs p hp).1.two_le; omega
  have h8 : 8 * σ 1 n ≤ 15 * n := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc 8 * σ 1 n * ∏ p ∈ n.primeFactors, (p - 1)
        = 8 * (σ 1 n * ∏ p ∈ n.primeFactors, (p - 1)) := by ring
      _ ≤ 8 * (n * ∏ p ∈ n.primeFactors, p) :=
          Nat.mul_le_mul_left _ (sigma_one_mul_prod_sub_one_le n)
      _ = n * (8 * ∏ p ∈ n.primeFactors, p) := by ring
      _ ≤ n * (15 * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (eight_mul_prod_le_fifteen_mul_prod_sub_one hs h)
      _ = 15 * n * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  have hσ : σ 1 n = ∑ i ∈ n.properDivisors, i + n := by
    rw [sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]
  unfold Deficient
  omega

/-- An odd perfect number has at least three distinct prime factors. -/
theorem Perfect.three_le_card_primeFactors_of_odd {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    3 ≤ n.primeFactors.card := by
  by_contra h
  have hd := deficient_of_odd_of_card_primeFactors_le_two hn (by omega)
  have := hperf.1
  unfold Deficient at hd
  omega

/-! ### Odd perfect numbers are not divisible by `105` -/

/-- If a prime `q ≡ 3 (mod 4)` divides an odd perfect number `n`, then `q ^ 2 ∣ n`. -/
theorem Perfect.sq_dvd_of_prime_of_mod_four_eq_three {n q : ℕ} (hperf : n.Perfect) (hn : Odd n)
    (hq : q.Prime) (hq4 : q % 4 = 3) (hqn : q ∣ n) : q ^ 2 ∣ n := by
  obtain ⟨p, k, m, hp, hp4, -, -, rfl⟩ := hperf.exists_eq_prime_pow_mul_sq_of_odd hn
  rcases (Nat.Prime.dvd_mul hq).mp hqn with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    omega
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h) 2) _

theorem abundant_two_thousand_two_hundred_five : Abundant 2205 := by
  decide +kernel

/-- **Sylvester (1888).** An odd perfect number is not divisible by `105`. -/
theorem Perfect.not_dvd_one_hundred_five_of_odd {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    ¬ 105 ∣ n := by
  intro h
  have h9 : 3 ^ 2 ∣ n := hperf.sq_dvd_of_prime_of_mod_four_eq_three hn Nat.prime_three rfl
    (dvd_trans (by norm_num) h)
  have h49 : 7 ^ 2 ∣ n := hperf.sq_dvd_of_prime_of_mod_four_eq_three hn Nat.prime_seven rfl
    (dvd_trans (by norm_num) h)
  have h5 : 5 ∣ n := dvd_trans (by norm_num) h
  have h2205 : 2205 ∣ n := by
    have h1 : 9 * 49 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9 h49
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 9 * 49) (n := 5) (by decide) h1 h5
  have ha := abundant_two_thousand_two_hundred_five.of_dvd h2205 hperf.2.ne'
  have := hperf.1
  unfold Abundant at ha
  omega

/-! ### The smallest prime factor of a perfect number (Servais) -/

/-- Telescoping bound: if every element of `s` is at least `a`, then
`∏_{q ∈ s} q / (q - 1) ≤ (a - 1 + #s) / (a - 1)`, stated in `ℕ`. -/
theorem sub_one_mul_prod_le_prod_sub_one {s : Finset ℕ} {a : ℕ} (ha : ∀ q ∈ s, a ≤ q) :
    (a - 1) * ∏ q ∈ s, q ≤ (a - 1 + s.card) * ∏ q ∈ s, (q - 1) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h ↦ lt_irrefl m (hm m h)
    rw [prod_insert hms, prod_insert hms, card_insert_of_notMem hms]
    have ham : a ≤ m := ha m (mem_insert_self m s)
    have ih' := ih (a := m + 1) fun q hq ↦ hm q hq
    rw [Nat.add_sub_cancel] at ih'
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih' ⊢
    have key : A * (M + 1 + s.card) ≤ (A + (s.card + 1)) * M := by nlinarith
    calc A * ((M + 1) * ∏ q ∈ s, q)
        ≤ A * ((M + 1 + s.card) * ∏ q ∈ s, (q - 1)) := Nat.mul_le_mul_left _ ih'
      _ = A * (M + 1 + s.card) * ∏ q ∈ s, (q - 1) := by ring
      _ ≤ (A + (s.card + 1)) * M * ∏ q ∈ s, (q - 1) := Nat.mul_le_mul_right _ key
      _ = (A + (s.card + 1)) * (M * ∏ q ∈ s, (q - 1)) := by ring

/-- If `p` is the smallest prime factor of `n`, then `σ₁(n) / n ≤ (p - 1 + ω(n)) / (p - 1)`,
stated in `ℕ`. -/
theorem sigma_one_mul_minFac_sub_one_le (n : ℕ) :
    σ 1 n * (n.minFac - 1) ≤ (n.minFac - 1 + n.primeFactors.card) * n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpos : 0 < ∏ q ∈ n.primeFactors, (q - 1) :=
    prod_pos fun q hq ↦ by have := (prime_of_mem_primeFactors hq).two_le; omega
  have hmin : ∀ q ∈ n.primeFactors, n.minFac ≤ q := fun q hq ↦
    minFac_le_of_dvd (prime_of_mem_primeFactors hq).two_le (dvd_of_mem_primeFactors hq)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc σ 1 n * (n.minFac - 1) * ∏ q ∈ n.primeFactors, (q - 1)
      = (n.minFac - 1) * (σ 1 n * ∏ q ∈ n.primeFactors, (q - 1)) := by ring
    _ ≤ (n.minFac - 1) * (n * ∏ q ∈ n.primeFactors, q) :=
        Nat.mul_le_mul_left _ (sigma_one_mul_prod_sub_one_le n)
    _ = n * ((n.minFac - 1) * ∏ q ∈ n.primeFactors, q) := by ring
    _ ≤ n * ((n.minFac - 1 + n.primeFactors.card) * ∏ q ∈ n.primeFactors, (q - 1)) :=
        Nat.mul_le_mul_left _ (sub_one_mul_prod_le_prod_sub_one hmin)
    _ = (n.minFac - 1 + n.primeFactors.card) * n * ∏ q ∈ n.primeFactors, (q - 1) := by ring

/-- **Servais (1888).** The smallest prime factor of a perfect number `n` is at most `ω(n) + 1`. -/
theorem Perfect.minFac_le_card_primeFactors_add_one {n : ℕ} (hperf : n.Perfect) :
    n.minFac ≤ n.primeFactors.card + 1 := by
  have h := sigma_one_mul_minFac_sub_one_le n
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self, hperf.1]; ring
  rw [hσ] at h
  have hn := hperf.2
  have : 2 * (n.minFac - 1) ≤ n.minFac - 1 + n.primeFactors.card :=
    Nat.le_of_mul_le_mul_right (by linarith) hn
  omega

/-! ### Odd perfect numbers have at least four prime factors -/

/-- Three odd primes `x < y < z` with `2 (x-1)(y-1)(z-1) ≤ x y z` are `3, 5` and
`z ∈ {7, 11, 13}`. -/
private theorem sorted_cases {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z) (hxy : x < y) (hyz : y < z)
    (h : 2 * ((x - 1) * (y - 1) * (z - 1)) ≤ x * y * z) :
    x = 3 ∧ y = 5 ∧ (z = 7 ∨ z = 11 ∨ z = 13) := by
  have hx2 := hx.two_le
  have hxo' := Nat.odd_iff.mp hxo
  have hyo' := Nat.odd_iff.mp hyo
  have hzo' := Nat.odd_iff.mp hzo
  have hx3 : 3 ≤ x := by omega
  have hy' : x + 2 ≤ y := by omega
  have hz' : y + 2 ≤ z := by omega
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  -- `t / (t - 1)` is decreasing: `4 x ≤ 5 (x-1)` for `x ≥ 5`, `8 z ≤ 9 (z-1)` for `z ≥ 9`.
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hbc : 0 < b * c := Nat.mul_pos hb0 hc0
  by_cases hx5 : 5 ≤ a + 1
  · exfalso
    have h1 : 4 * (a + 1) ≤ 5 * a := by omega
    have h2 : 6 * (b + 1) ≤ 7 * b := by omega
    have h3 : 8 * (c + 1) ≤ 9 * c := by omega
    have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) hb0) hc0
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    nlinarith
  have ha : a = 2 := by omega
  subst ha
  by_cases hy7 : 7 ≤ b + 1
  · exfalso
    have h2 : 6 * (b + 1) ≤ 7 * b := by omega
    have h3 : 8 * (c + 1) ≤ 9 * c := by omega
    have := Nat.mul_le_mul h2 h3
    nlinarith
  have hb : b = 4 := by omega
  subst hb
  refine ⟨rfl, rfl, ?_⟩
  have hc : c ≤ 15 := by omega
  have hc6 : 6 ≤ c := by omega
  interval_cases c <;> first | omega | (exfalso; norm_num at hz)

/-- The three-prime inequality `2 (x-1)(y-1)(z-1) ≤ x y z` in any order of `x, y, z`. -/
private theorem three_set_cases {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : 2 * ((x - 1) * (y - 1) * (z - 1)) ≤ x * y * z) :
    ({x, y, z} : Finset ℕ) = {3, 5, 7} ∨ ({x, y, z} : Finset ℕ) = {3, 5, 11} ∨
      ({x, y, z} : Finset ℕ) = {3, 5, 13} := by
  rcases Nat.lt_or_gt_of_ne hxy with hxy' | hxy' <;>
  rcases Nat.lt_or_gt_of_ne hxz with hxz' | hxz' <;>
  rcases Nat.lt_or_gt_of_ne hyz with hyz' | hyz'
  · obtain ⟨rfl, rfl, rfl | rfl | rfl⟩ := sorted_cases hx hy hz hxo hyo hzo hxy' hyz' h <;> decide
  · obtain ⟨rfl, rfl, rfl | rfl | rfl⟩ := sorted_cases hx hz hy hxo hzo hyo hxz' hyz'
      (by ring_nf at h ⊢; exact h) <;> decide
  · omega
  · obtain ⟨rfl, rfl, rfl | rfl | rfl⟩ := sorted_cases hz hx hy hzo hxo hyo hxz' hxy'
      (by ring_nf at h ⊢; exact h) <;> decide
  · obtain ⟨rfl, rfl, rfl | rfl | rfl⟩ := sorted_cases hy hx hz hyo hxo hzo hxy' hxz'
      (by ring_nf at h ⊢; exact h) <;> decide
  · omega
  · obtain ⟨rfl, rfl, rfl | rfl | rfl⟩ := sorted_cases hy hz hx hyo hzo hxo hyz' hxz'
      (by ring_nf at h ⊢; exact h) <;> decide
  · obtain ⟨rfl, rfl, rfl | rfl | rfl⟩ := sorted_cases hz hy hx hzo hyo hxo hyz' hxy'
      (by ring_nf at h ⊢; exact h) <;> decide

/-- **Odd perfect numbers with `ω(n) = 3`.** Their prime factors are `{3, 5, 11}` or
`{3, 5, 13}`. -/
theorem Perfect.primeFactors_eq_of_odd_of_card_eq_three {n : ℕ} (hperf : n.Perfect) (hn : Odd n)
    (h3 : n.primeFactors.card = 3) :
    n.primeFactors = {3, 5, 11} ∨ n.primeFactors = {3, 5, 13} := by
  have hn0 : 0 < n := hn.pos
  have hodd : ∀ p ∈ n.primeFactors, Odd p := fun p hp ↦ (Nat.odd_mul.mp (by
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] : Odd (p * (n / p)))).1
  have hbound := Nat.sigma_one_mul_prod_sub_one_le n
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, hperf.1]; ring
  rw [hσ] at hbound
  have h2 : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ ∏ p ∈ n.primeFactors, p := by
    have : n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) ≤ n * ∏ p ∈ n.primeFactors, p := by
      calc n * (2 * ∏ p ∈ n.primeFactors, (p - 1))
          = 2 * n * ∏ p ∈ n.primeFactors, (p - 1) := by ring
        _ ≤ _ := hbound
    exact Nat.le_of_mul_le_mul_left this hn0
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ p ∈ ({x, y, z} : Finset ℕ), p.Prime ∧ Odd p := fun p hp ↦ by
    rw [← hs] at hp; exact ⟨Nat.prime_of_mem_primeFactors hp, hodd p hp⟩
  have hxP := hmem x (by simp)
  have hyP := hmem y (by simp)
  have hzP := hmem z (by simp)
  rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
    Finset.prod_singleton, Finset.prod_insert (by simp [hxy, hxz]),
    Finset.prod_insert (by simp [hyz]), Finset.prod_singleton] at h2
  rcases three_set_cases hxP.1 hyP.1 hzP.1 hxP.2 hyP.2 hzP.2 hxy hxz hyz
    (by ring_nf at h2 ⊢; exact h2) with h7 | h | h
  · exfalso
    apply hperf.not_dvd_one_hundred_five_of_odd hn
    have := Nat.prod_primeFactors_dvd n
    rwa [hs, h7] at this
  · exact Or.inl (hs.trans h)
  · exact Or.inr (hs.trans h)

/-! ### A Diophantine lemma for the case `{3, 5, 13}`

If `3 ^ a ∥ n` with `a` even, then `σ₁(3 ^ a) = (3 ^ (a+1) - 1) / 2` is odd, prime to `3` and
to `5`, so in this case it is a power of `13`. We solve `3 ^ (a+1) = 2 * 13 ^ j + 1`. -/

/-- If `b ^ P ≡ 1 (mod M)`, then `b ^ k ≡ b ^ (k % P) (mod M)`. -/
private theorem pow_mod_of_pow_period {b P M : ℕ} (h : b ^ P % M = 1) (k : ℕ) :
    b ^ k % M = b ^ (k % P) % M := by
  conv_lhs => rw [← Nat.div_add_mod k P, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rcases Nat.lt_or_ge M 2 with hM | hM
  · interval_cases M
    · simp_all
    · simp [Nat.mod_one] at h
  · simp [Nat.one_mod_eq_one.mpr (by omega : M ≠ 1)]

/-- `3 ^ k = 2 * 13 ^ j + 1` only for `k = 1` and `k = 3`. -/
private theorem three_pow_eq_two_mul_thirteen_pow_add_one {k j : ℕ} (h : 3 ^ k = 2 * 13 ^ j + 1) :
    k = 1 ∨ k = 3 := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · left; exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using h : 3 ^ k = 3 ^ 1)
    · right; exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using h : 3 ^ k = 3 ^ 3)
  · exfalso
    -- `169 ∣ 3 ^ k - 1` forces `39 ∣ k`, hence `797161 = (3 ^ 13 - 1) / 2` divides `2 * 13 ^ j`.
    have hM : 3 ^ 39 % 134720209 = 1 := by norm_num
    have hper := pow_mod_of_pow_period hM k
    have h169 : 3 ^ k % 169 = 1 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      rw [h, pow_add]; norm_num [Nat.add_mod, Nat.mul_mod]
    have hr : ∀ r < 39, 3 ^ r % 169 = 1 → 3 ^ r % 797161 = 1 := by
      decide +kernel
    have hk169 : 3 ^ (k % 39) % 169 = 1 := by
      rw [← Nat.mod_mod_of_dvd _ (by norm_num : 169 ∣ 134720209), ← hper, Nat.mod_mod_of_dvd _
        (by norm_num : 169 ∣ 134720209), h169]
    have hk : 3 ^ k % 797161 = 1 := by
      rw [← Nat.mod_mod_of_dvd _ (by norm_num : 797161 ∣ 134720209), hper,
        Nat.mod_mod_of_dvd _ (by norm_num : 797161 ∣ 134720209)]
      exact hr _ (Nat.mod_lt _ (by norm_num)) hk169
    have hdvd : 797161 ∣ 2 * 13 ^ j := by
      have h0 : (3 ^ k - 1) % 797161 = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hk])
      rw [h, Nat.add_sub_cancel] at h0
      exact Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime 797161 (2 * 13 ^ j) :=
      Nat.Coprime.mul_right (by decide +kernel) (Nat.Coprime.pow_right _ (by decide +kernel))
    exact absurd (Nat.Coprime.eq_one_of_dvd hcop hdvd) (by norm_num)

/-! ### The case `{3, 5, 13}` -/

/-- In an odd perfect number the exponent of `3` is even (`3` is not Euler's prime). -/
theorem Perfect.even_factorization_of_mod_four_eq_three {n q : ℕ} (hperf : n.Perfect) (hn : Odd n)
    (hq : q % 4 = 3) : Even (n.factorization q) := by
  obtain ⟨p, k, m, hp, hp4, -, -, hnm⟩ := hperf.exists_eq_prime_pow_mul_sq_of_odd hn
  have hp3 : p ≠ q := by rintro rfl; omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := hperf.2
    simp [hnm] at this
  rw [hnm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hm0)]
  simp [Nat.factorization_pow, hp.factorization, hp3]

private theorem even_factorization_three {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    Even (n.factorization 3) :=
  hperf.even_factorization_of_mod_four_eq_three hn (by norm_num)

private theorem two_mul_sum_three_pow_add_one (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, 3 ^ i + 1 = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigma_one_ordProj_dvd {n q : ℕ} (hq : q.Prime) (hn0 : n ≠ 0) :
    σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq hn0).pow_left _)]
  exact dvd_mul_right _ _

/-- If `n` is odd perfect with prime factors `{3, 5, q}`, then `σ₁(3 ^ a)` (`a = v₃(n)`) is a power
of `q`, i.e. `3 ^ (a + 1) = 2 q ^ j + 1`. -/
private theorem three_pow_eq_of_primeFactors {n q : ℕ} (hperf : n.Perfect) (hn : Odd n)
    (hs : n.primeFactors = {3, 5, q}) :
    ∃ j, 3 ^ (n.factorization 3 + 1) = 2 * q ^ j + 1 := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  set a := n.factorization 3 with ha
  have hae : Even a := even_factorization_three hperf hn
  set S := σ 1 (3 ^ a) with hSdef
  have hS : 2 * S + 1 = 3 ^ (a + 1) := by
    rw [hSdef, sigma_one_apply_prime_pow Nat.prime_three, two_mul_sum_three_pow_add_one]
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, hperf.1]; ring
  have hSn : S ∣ n := by
    have h2n : S ∣ n * 2 := by rw [mul_comm, ← hσ]; exact sigma_one_ordProj_dvd Nat.prime_three hn0
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h2n
    rw [Nat.coprime_two_right]
    rw [← Nat.not_even_iff_odd, hSdef, Nat.even_sigma_one_prime_pow_iff Nat.prime_three (by decide),
      Nat.not_odd_iff_even]
    exact hae
  have hS0 : S ≠ 0 := by omega
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ S → d = q := by
    intro d hd hdS
    have hmem : d ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdS.trans hSn, hn0⟩
    rw [hs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exfalso
      have : 3 ∣ 3 ^ (a + 1) := dvd_pow_self 3 (by omega)
      omega
    · exfalso
      have h5 : 3 ^ (a + 1) % 5 = 1 := by omega
      rw [pow_mod_of_pow_period (by norm_num : 3 ^ 4 % 5 = 1)] at h5
      obtain ⟨t, ht⟩ := hae
      have : (a + 1) % 4 = 1 ∨ (a + 1) % 4 = 3 := by omega
      rcases this with h | h <;> rw [h] at h5 <;> norm_num at h5
    · rfl
  exact ⟨S.primeFactorsList.length, by rw [← hS, ← Nat.eq_prime_pow_of_unique_prime_dvd hS0 huniq]⟩

/-- Prime factors of `n / p ^ v_p(n)`: those of `n` other than `p`. -/
theorem mem_primeFactors_ordCompl {n p d : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) :
    d ∈ (ordCompl[p] n).primeFactors ↔ d ∈ n.primeFactors ∧ d ≠ p := by
  have hc0 : ordCompl[p] n ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
  constructor
  · intro hd
    have hdp := Nat.prime_of_mem_primeFactors hd
    have hdm := Nat.dvd_of_mem_primeFactors hd
    refine ⟨Nat.mem_primeFactors.mpr ⟨hdp, hdm.trans (Nat.ordCompl_dvd n p), hn0⟩, ?_⟩
    rintro rfl
    exact Nat.Coprime.eq_one_of_dvd (Nat.coprime_ordCompl hdp hn0) hdm |> hdp.one_lt.ne'
  · rintro ⟨hd, hdp⟩
    have hdP := Nat.prime_of_mem_primeFactors hd
    have hdn := Nat.dvd_of_mem_primeFactors hd
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hdn
    rcases (Nat.Prime.dvd_mul hdP).mp hdn with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hdP hp).mp (hdP.dvd_of_dvd_pow h)) hdp
    · exact Nat.mem_primeFactors.mpr ⟨hdP, h, hc0⟩

/-- **No odd perfect number has prime factors exactly `{3, 5, 13}`.** -/
private theorem primeFactors_ne_three_five_thirteen {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    n.primeFactors ≠ {3, 5, 13} := by
  intro hs
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨j, hj⟩ := three_pow_eq_of_primeFactors hperf hn hs
  have h3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
  have ha1 : 1 ≤ n.factorization 3 :=
    (Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 h3)
  have ha : n.factorization 3 = 2 := by
    rcases three_pow_eq_two_mul_thirteen_pow_add_one hj with h | h <;> omega
  set m := ordCompl[3] n with hm
  have hnm : n = 9 * m := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 3]
    rw [← hm, ha]; norm_num
  have hm0 : m ≠ 0 := by rintro h; rw [h] at hnm; omega
  have hpf : m.primeFactors = {5, 13} := by
    ext d
    rw [hm, mem_primeFactors_ordCompl Nat.prime_three hn0, hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, hperf.1]; ring
  have hσm : σ 1 n = 13 * σ 1 m := by
    have hcop : Nat.Coprime 9 m := by
      have := (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left 2
      simpa [hm] using this
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop]
    congr 1
  have hb := Nat.sigma_one_mul_prod_sub_one_le m
  rw [hpf] at hb
  norm_num at hb
  omega

/-! ### The case `{3, 5, 11}` -/

/-- `11 ^ k = 10 * 5 ^ j + 1` only for `k = 1` (and `j = 0`). -/
private theorem eleven_pow_eq_ten_mul_five_pow_add_one {k j : ℕ} (h : 11 ^ k = 10 * 5 ^ j + 1) :
    j = 0 := by
  by_contra hj
  -- `25 ∣ 11 ^ k - 1` forces `5 ∣ k`, hence `3221 = (11 ^ 5 - 1) / 50` divides `10 * 5 ^ j`.
  have hM : 11 ^ 5 % 80525 = 1 := by norm_num
  have hper := pow_mod_of_pow_period hM k
  have h25 : 11 ^ k % 25 = 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [h, pow_succ]; omega
  have hr : ∀ r < 5, 11 ^ r % 25 = 1 → 11 ^ r % 3221 = 1 := by decide +kernel
  have hk25 : 11 ^ (k % 5) % 25 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 25 ∣ 80525), ← hper,
      Nat.mod_mod_of_dvd _ (by norm_num : 25 ∣ 80525), h25]
  have hk : 11 ^ k % 3221 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 3221 ∣ 80525), hper,
      Nat.mod_mod_of_dvd _ (by norm_num : 3221 ∣ 80525)]
    exact hr _ (Nat.mod_lt _ (by norm_num)) hk25
  have hdvd : 3221 ∣ 10 * 5 ^ j := by
    have h0 : (11 ^ k - 1) % 3221 = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hk])
    rw [h, Nat.add_sub_cancel] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  have hcop : Nat.Coprime 3221 (10 * 5 ^ j) :=
    Nat.Coprime.mul_right (by decide +kernel) (Nat.Coprime.pow_right _ (by decide +kernel))
  exact absurd (Nat.Coprime.eq_one_of_dvd hcop hdvd) (by norm_num)

private theorem ten_mul_sum_eleven_pow_add_one (k : ℕ) :
    10 * ∑ i ∈ Finset.range k, 11 ^ i + 1 = 11 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **No odd perfect number has prime factors exactly `{3, 5, 11}`.** With `c = v₁₁(n)` (even, as
`11 ≡ 3 (mod 4)`), `σ₁(11 ^ c)` is odd, `≡ 1 (mod 3)` and prime to `11`, so it is a power of `5`. -/
private theorem primeFactors_ne_three_five_eleven {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    n.primeFactors ≠ {3, 5, 11} := by
  intro hs
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h11 : 11 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
  have hc1 : 1 ≤ n.factorization 11 := Nat.Prime.factorization_pos_of_dvd (by norm_num) hn0 h11
  set c := n.factorization 11 with hc
  have hce : Even c := hperf.even_factorization_of_mod_four_eq_three hn (by norm_num)
  set S := σ 1 (11 ^ c) with hSdef
  have hS : 10 * S + 1 = 11 ^ (c + 1) := by
    rw [hSdef, sigma_one_apply_prime_pow (by norm_num), ten_mul_sum_eleven_pow_add_one]
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, hperf.1]; ring
  have hSn : S ∣ n := by
    have h2n : S ∣ n * 2 := by
      rw [mul_comm, ← hσ]; exact sigma_one_ordProj_dvd (by norm_num) hn0
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h2n
    rw [Nat.coprime_two_right]
    rw [← Nat.not_even_iff_odd, hSdef, Nat.even_sigma_one_prime_pow_iff (by norm_num) (by decide),
      Nat.not_odd_iff_even]
    exact hce
  have hS0 : S ≠ 0 := by omega
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ S → d = 5 := by
    intro d hd hdS
    have hmem : d ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdS.trans hSn, hn0⟩
    rw [hs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exfalso
      have h3 : 11 ^ (c + 1) % 3 = 1 := by omega
      rw [pow_mod_of_pow_period (by norm_num : 11 ^ 2 % 3 = 1)] at h3
      obtain ⟨t, ht⟩ := hce
      have : (c + 1) % 2 = 1 := by omega
      rw [this] at h3
      norm_num at h3
    · rfl
    · exfalso
      have : 11 ∣ 11 ^ (c + 1) := dvd_pow_self 11 (by omega)
      omega
  have hj := eleven_pow_eq_ten_mul_five_pow_add_one
    (by rw [← hS, ← Nat.eq_prime_pow_of_unique_prime_dvd hS0 huniq] :
      11 ^ (c + 1) = 10 * 5 ^ S.primeFactorsList.length + 1)
  rw [Nat.eq_prime_pow_of_unique_prime_dvd hS0 huniq, hj] at hS
  have : 11 ^ 1 < 11 ^ (c + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- **An odd perfect number has at least four distinct prime factors** (Sylvester 1888;
Gradstein 1925). -/
theorem Perfect.four_le_card_primeFactors_of_odd {n : ℕ} (hperf : n.Perfect) (hn : Odd n) :
    4 ≤ n.primeFactors.card := by
  have h3 := hperf.three_le_card_primeFactors_of_odd hn
  by_contra h
  rcases hperf.primeFactors_eq_of_odd_of_card_eq_three hn (by omega) with hs | hs
  · exact primeFactors_ne_three_five_eleven hperf hn hs
  · exact primeFactors_ne_three_five_thirteen hperf hn hs

end Nat
