module

public import Mathlib

@[expose] public section

/-!
# Squarefree odd numbers prime to 3 with at most eight prime factors are deficient

If `n` is squarefree, odd, `3 ∤ n` and `ω(n) ≤ 8`, then
`σ(n)/n = ∏_{p ∣ n} (p + 1)/p ≤ ∏_{p ∈ {5,…,29}} (p + 1)/p = 59719680 / 30808063 < 2`
(the value is ≈ 1.938), so `n` is deficient.

This is the "deficient" half of Kawane's Theorem 3 (squarefree odd weird with `3 ∤ n` ⇒ `ω ≥ 9`,
which together with `scripts/squarefree_coprime3/check.py` for `ω = 9, 10` gives `ω ≥ 11`).
See `notes/kawane-v3-review.md`.

Proof: the same exchange argument as in `OddWeirdCoprimeThree`, with `T = {5,…,29}` and threshold
`30/29`. Primes `≥ 31` outside `T` have `(p + 1)/p ≤ 32/31 ≤ 30/29`, and primes in `T` have
`(p + 1)/p ≥ 30/29`.
-/

namespace Erdos470Research.SquarefreeCoprimeThree

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- The abundancy factor `(p + 1) / p` of a prime in a squarefree number, in `ℚ`. -/
noncomputable def g (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p : ℚ)

lemma g_le_of_le {p : ℕ} (hp : 31 ≤ p) : g p ≤ 30 / 29 := by
  unfold g
  have h : (31 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma le_g_of_le {p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 29) : 30 / 29 ≤ g p := by
  unfold g
  have h : (p : ℚ) ≤ 29 := by exact_mod_cast hp
  have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hp1
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

lemma nonneg_g (p : ℕ) : 0 ≤ g p := by
  unfold g
  exact div_nonneg (by positivity) (by positivity)

/-- The eight smallest primes other than 2 and 3. -/
def T : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29}

lemma prod_T : ∏ p ∈ T, g p = 59719680 / 30808063 := by
  simp only [T, g]
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
  norm_num

/-- A prime `≥ 5` that is not in `T` is at least `31`. -/
lemma le_of_not_mem_T {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hT : p ∉ T) : 31 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;> simp_all [T] <;> norm_num at hp

/-- For a set of at most eight primes, all at least 5: `∏ (p + 1)/p ≤ 59719680 / 30808063`. -/
theorem prod_g_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) (hcard : s.card ≤ 8) :
    ∏ p ∈ s, g p ≤ 59719680 / 30808063 := by
  have hTpos : ∀ p ∈ T, 1 ≤ p ∧ p ≤ 29 := by
    intro p hp; simp only [T, mem_insert, mem_singleton] at hp; omega
  have hcardBC : (s \ T).card ≤ (T \ s).card := by
    have h1 := card_sdiff_add_card_inter s T
    have h2 := card_sdiff_add_card_inter T s
    have hT8 : T.card = 8 := by decide
    rw [inter_comm] at h2
    omega
  have hB : ∏ p ∈ s \ T, g p ≤ (30 / 29 : ℚ) ^ (s \ T).card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun p _ => nonneg_g p) (fun p hp => ?_)
    obtain ⟨hps, hpT⟩ := mem_sdiff.mp hp
    exact g_le_of_le (le_of_not_mem_T (hs p hps).1 (hs p hps).2 hpT)
  have hC : (30 / 29 : ℚ) ^ (T \ s).card ≤ ∏ p ∈ T \ s, g p := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
    have := hTpos p (mem_sdiff.mp hp).1
    exact le_g_of_le this.1 this.2
  have hBC : ∏ p ∈ s \ T, g p ≤ ∏ p ∈ T \ s, g p :=
    hB.trans ((pow_le_pow_right₀ (by norm_num) hcardBC).trans hC)
  have hA : 0 ≤ ∏ p ∈ s ∩ T, g p := prod_nonneg fun p _ => nonneg_g p
  calc ∏ p ∈ s, g p = (∏ p ∈ s ∩ T, g p) * ∏ p ∈ s \ T, g p := by
        rw [prod_inter_mul_prod_sdiff]
    _ ≤ (∏ p ∈ s ∩ T, g p) * ∏ p ∈ T \ s, g p := mul_le_mul_of_nonneg_left hBC hA
    _ = ∏ p ∈ T, g p := by
        rw [inter_comm, prod_inter_mul_prod_sdiff]
    _ = 59719680 / 30808063 := prod_T

/-- For squarefree `n`: `σ(n) = ∏_{p ∣ n} (p + 1)`. -/
lemma sigma_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    σ 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hn0, Finsupp.prod]
  rw [Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : n.factorization p = 1 := by
    have hle := (Nat.squarefree_iff_factorization_le_one hn0).mp hn p
    have hpos : 0 < n.factorization p :=
      hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [h1, sigma_one_apply_prime_pow hpr]
  simp [sum_range_succ, add_comm]

/-- A squarefree odd number prime to 3 with at most eight distinct prime factors is deficient. -/
theorem deficient_of_squarefree_of_odd_of_not_three_dvd {n : ℕ} (hsq : Squarefree n) (hn : Odd n)
    (h3 : ¬ 3 ∣ n) (h : n.primeFactors.card ≤ 8) : n.Deficient := by
  have hn0 : n ≠ 0 := hsq.ne_zero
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
  have hprod := prod_g_le hs h
  have hσ := sigma_one_of_squarefree hsq
  have hrad : ∏ p ∈ n.primeFactors, p = n := by
    have := Nat.prod_primeFactors_of_squarefree hsq
    exact this
  have hP : (0 : ℚ) < ∏ p ∈ n.primeFactors, (p : ℚ) :=
    prod_pos fun p hp => by exact_mod_cast (hs p hp).1.pos
  have hσq : (σ 1 n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, g p := by
    rw [hσ]
    push_cast
    simp only [g]
    rw [prod_div_distrib]
    have hnq : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) := by
      have : (n : ℚ) = ((∏ p ∈ n.primeFactors, p : ℕ) : ℚ) := by rw [hrad]
      rw [this]; push_cast; rfl
    rw [hnq, mul_div_cancel₀ _ hP.ne']
  have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlt : (σ 1 n : ℚ) < 2 * n := by
    rw [hσq]
    calc (n : ℚ) * ∏ p ∈ n.primeFactors, g p ≤ n * (59719680 / 30808063) :=
          mul_le_mul_of_nonneg_left hprod hnq.le
      _ < 2 * n := by nlinarith
  have hσn : σ 1 n < 2 * n := by exact_mod_cast hlt
  have hsum : σ 1 n = ∑ i ∈ n.properDivisors, i + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

/-- So a squarefree odd abundant number prime to 3 has at least nine distinct prime factors. -/
theorem nine_le_card_of_squarefree_abundant {n : ℕ} (hsq : Squarefree n) (hn : Odd n)
    (h3 : ¬ 3 ∣ n) (ha : n.Abundant) : 9 ≤ n.primeFactors.card := by
  by_contra hlt
  have hd := deficient_of_squarefree_of_odd_of_not_three_dvd hsq hn h3 (by omega)
  unfold Nat.Abundant at ha
  unfold Nat.Deficient at hd
  omega

end Erdos470Research.SquarefreeCoprimeThree
