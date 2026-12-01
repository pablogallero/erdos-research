module

public import Mathlib
public import ErdosResearch.OddWeird

@[expose] public section

/-!
# Euler's theorem on the form of odd perfect numbers (draft for upstreaming to Mathlib)

**Theorem (Euler, 1747).** Every odd perfect number `n` can be written as `n = p ^ k * m ^ 2` with `p`
prime, `p ≡ k ≡ 1 (mod 4)` and `p ∤ m`.

Corollaries: `n ≡ 1 (mod 4)`; **Touchard's congruence (1953)**, `n ≡ 1 (mod 12)` or `n ≡ 9 (mod 36)`
(`touchard_of_odd_perfect`); and `ω(n) ≥ 3`.

Mathlib (checked against `master`, 2026-11-30) has the Euclid–Euler theorem for *even* perfect numbers
(`Archive/Wiedijk100Theorems/PerfectNumbers.lean`) but not this one. The closed, unmerged mathlib4 PR
#38614 (Touchard's congruence) takes Euler's form as a hypothesis and lists it as missing.
Not submitted anywhere (that needs Pablo's approval); the Mathlib-style version is
`notes/mathlib-upstream-3.patch`, see `notes/mathlib-upstream.md`.

Proof: `σ` is multiplicative, so `σ n = ∏ σ(q ^ v_q)`. For odd `q`, `σ(q ^ e)` is even iff `e` is odd
(`even_sigma_prime_pow_iff`). Since `σ n = 2 n ≡ 2 (mod 4)`, exactly one factor is even, and that factor is
not divisible by `4`. For that prime, `σ(p ^ k) = (1 + p) * ∑_{i < (k+1)/2} p ^ (2 i)` forces `p ≡ 1 (mod 4)`
and `(k + 1) / 2` odd, i.e. `k ≡ 1 (mod 4)`.
-/

namespace ErdosResearch.OddPerfect

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Geometric sums of even length factor through `1 + p`. -/
theorem sum_range_two_mul (p j : ℕ) :
    ∑ i ∈ range (2 * j), p ^ i = (1 + p) * ∑ i ∈ range j, p ^ (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- For odd `p`, the sum `∑_{i ≤ e} p ^ i` is even iff `e` is odd. -/
theorem even_sum_range_pow_iff {p : ℕ} (hp : Odd p) (e : ℕ) :
    Even (∑ i ∈ range (e + 1), p ^ i) ↔ Odd e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.even_add, ih]
    have : ¬ Even (p ^ (e + 1)) := Nat.not_even_iff_odd.mpr (hp.pow)
    simp only [this, iff_false, Nat.not_odd_iff_even, Nat.odd_add_one]

theorem even_sigma_prime_pow_iff {p : ℕ} (hp : p.Prime) (hpo : Odd p) (e : ℕ) :
    Even (σ 1 (p ^ e)) ↔ Odd e := by
  rw [sigma_one_apply_prime_pow hp]
  exact even_sum_range_pow_iff hpo e

/-- The key local step: if `p` is odd, `k` is odd and `4 ∤ σ(p ^ k)`, then `p ≡ k ≡ 1 (mod 4)`. -/
theorem mod_four_of_not_four_dvd {p k : ℕ} (hp : p.Prime) (hpo : Odd p) (hk : Odd k)
    (h4 : ¬ 4 ∣ σ 1 (p ^ k)) : p % 4 = 1 ∧ k % 4 = 1 := by
  obtain ⟨j, rfl⟩ := hk
  rw [sigma_one_apply_prime_pow hp, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
    sum_range_two_mul] at h4
  have hpo' : p % 2 = 1 := Nat.odd_iff.mp hpo
  -- `S = ∑ p^(2i)` has the parity of `j + 1`.
  have hpar : Even (∑ i ∈ range (j + 1), p ^ (2 * i)) ↔ Odd (j + 1 - 1 + 0) := by
    have := even_sum_range_pow_iff (p := p ^ 2) (hpo.pow) j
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

/-- **Euler's theorem on odd perfect numbers.** An odd perfect number has the form `p ^ k * m ^ 2` with
`p` prime, `p ≡ k ≡ 1 (mod 4)` and `p ∤ m`. -/
theorem exists_eq_prime_pow_mul_sq_of_odd_perfect {n : ℕ} (hn : Odd n) (hperf : n.Perfect) :
    ∃ p k m : ℕ, p.Prime ∧ p % 4 = 1 ∧ k % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ k * m ^ 2 := by
  classical
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  set S := n.primeFactors with hSdef
  set f : ℕ → ℕ := fun q ↦ σ 1 (q ^ n.factorization q) with hf
  have hprod : σ 1 n = ∏ q ∈ S, f q := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hoddS : ∀ q ∈ S, Odd q := fun q hq ↦ hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hprS : ∀ q ∈ S, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  set T := S.filter (fun q ↦ Even (f q)) with hT
  have hsplit : σ 1 n = (∏ q ∈ T, f q) * ∏ q ∈ S.filter (fun q ↦ ¬ Even (f q)), f q := by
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
  have hko : Odd k := (even_sigma_prime_pow_iff hpp (hoddS p hpS) k).mp hpev
  have h4 : ¬ 4 ∣ σ 1 (p ^ k) := by
    intro h4
    have : 4 ∣ σ 1 n := by
      rw [hsplit, hTp, prod_singleton]
      exact Dvd.dvd.mul_right h4 _
    rw [hσ] at this
    omega
  obtain ⟨hp4, hk4⟩ := mod_four_of_not_four_dvd hpp (hoddS p hpS) hko h4
  -- every other exponent is even
  have hev : ∀ q ∈ S.erase p, Even (n.factorization q) := by
    intro q hq
    obtain ⟨hqp, hqS⟩ := mem_erase.mp hq
    have hqT : q ∉ T := by rw [hTp]; simpa using hqp
    have hfq : ¬ Even (f q) := fun h ↦ hqT (mem_filter.mpr ⟨hqS, h⟩)
    rw [even_sigma_prime_pow_iff (hprS q hqS) (hoddS q hqS)] at hfq
    exact Nat.not_odd_iff_even.mp hfq
  refine ⟨p, k, ∏ q ∈ S.erase p, q ^ (n.factorization q / 2), hpp, hp4, hk4, ?_, ?_⟩
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hpp).dvd_finsetProd_iff _ |>.mp hdvd
    obtain ⟨hqp, hqS⟩ := mem_erase.mp hq
    have := (Nat.prime_dvd_prime_iff_eq hpp (hprS q hqS)).mp (hpp.dvd_of_dvd_pow hpq)
    exact hqp this.symm
  · conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    rw [← mul_prod_erase S _ hpS, ← prod_pow]
    congr 1
    refine prod_congr rfl (fun q hq ↦ ?_)
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hev q hq))]

/-- Corollary of Euler's form: an odd perfect number is `≡ 1 (mod 4)`. -/
theorem mod_four_eq_one_of_odd_perfect {n : ℕ} (hn : Odd n) (hperf : n.Perfect) : n % 4 = 1 := by
  obtain ⟨p, k, m, -, hp4, hk4, -, rfl⟩ := exists_eq_prime_pow_mul_sq_of_odd_perfect hn hperf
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

theorem add_mod_three_eq_zero_of_mul_mod {d e : ℕ} (h : d * e % 3 = 2) : (d + e) % 3 = 0 := by
  rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with ha | ha | ha <;>
  rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with hb | hb | hb <;>
  simp [Nat.mul_mod, Nat.add_mod, ha, hb] at h ⊢

/-- If `n ≡ 2 (mod 3)`, then `3 ∣ σ(n)`: pair each divisor `d` with `n / d`. -/
theorem three_dvd_sigma_one_of_mod_three {n : ℕ} (h : n % 3 = 2) : 3 ∣ σ 1 n := by
  have h2 : 2 * σ 1 n = ∑ d ∈ n.divisors, (d + n / d) := by
    rw [sum_add_distrib, Nat.sum_div_divisors n (fun d ↦ d), sigma_one_apply, two_mul]
  have h3 : 3 ∣ 2 * σ 1 n := by
    rw [h2]
    refine dvd_sum (fun d hd ↦ Nat.dvd_of_mod_eq_zero ?_)
    apply add_mod_three_eq_zero_of_mul_mod
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), h]
  omega

/-- **Touchard's congruence (1953).** An odd perfect number is `≡ 1 (mod 12)` or `≡ 9 (mod 36)`. -/
theorem touchard_of_odd_perfect {n : ℕ} (hn : Odd n) (hperf : n.Perfect) :
    n % 12 = 1 ∨ n % 36 = 9 := by
  have h4 := mod_four_eq_one_of_odd_perfect hn hperf
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  by_cases h3 : 3 ∣ n
  · right
    obtain ⟨p, k, m, hp, hp4, -, -, rfl⟩ := exists_eq_prime_pow_mul_sq_of_odd_perfect hn hperf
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

/-- An odd perfect number has at least three distinct prime factors (classical; uses that odd numbers
with at most two prime factors are deficient, `Erdos470Research.deficient_of_odd_of_card_primeFactors_le_two`). -/
theorem three_le_card_primeFactors_of_odd_perfect {n : ℕ} (hn : Odd n) (hperf : n.Perfect) :
    3 ≤ n.primeFactors.card := by
  by_contra h
  have hd := Erdos470Research.deficient_of_odd_of_card_primeFactors_le_two hn (by omega)
  have := hperf.1
  unfold Nat.Deficient at hd
  omega

end ErdosResearch.OddPerfect
