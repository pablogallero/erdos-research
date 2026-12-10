module

public import Mathlib
public import ErdosResearch.SubsetSumSymChain
public import ErdosResearch.StarDigits

@[expose] public section

/-!
# Erdős Problem 470: Kawane's central-gap lemma (CGE) for a sixth prime power `q^e`, `e ≥ 2`, in Lean

Companion of `ErdosResearch/KawaneCGE.lean` (which treats `e₆ = 1`). See `notes/kawane-v3-review.md` (session 186)
and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3), Lemma (4), and the Pareto-leaf test of their
`verify_part1_opan6_full.cpp` (l. 1050–1066).

Setting: `m` deficient with `s = ∑ properDivisors m < m`, `D = m - s = 2m - σ(m)`, core `[A, s - A] ⊆ SS(properDivisors m)`
(`SymInterval`), `q ∤ m` prime and `n = m q^e`. The excess is `δ = σ(n) - 2n` (their code computes it directly; the
gap test uses `D = D(m)` for every `e`, not `D(m q^(e-1))`). If `δ` is in the central gap `(s - A, m + A)`:

* `pseudoperfect_of_shift`: the certificate. If `δ = x + q z` with `x ∈ SS(divisors m)` and `z ∈ SS(properDivisors m)`,
  then `n` is pseudoperfect (star-loop digits `x, z, 0, …, 0`).
* `mul_D_lt_two_mul`: abundance of `m q^e` gives `q D < 2m`.
* `pseudoperfect_cge_k1_pow` (regime `q ≥ D + 2A`, `e ≥ 2`): with `σ(m)` even (an odd exponent in `m`), `m q` deficient
  (forced by `e ≥ 2` for a primitive `n`) and `m ≥ 2D + 5A`, the shift `z = 1` works: `δ - q ∈ [A, s - A]`.
  (Here `D = 2` is impossible and `D ≥ 4` gives `2q < m`.)
* `pseudoperfect_cge_general_pow` (regime with gaps `≤ g`, `q g + 2A ≤ s + 1`, any `e ≥ 1`): shift by `q z` with `z`
  the first subset sum with `q z ≥ δ - s + A`. Here the upper end `δ < m + A` and `m ≥ 2D + 5A` are used.
* `leaf_general_cond`: their leaf condition `(g + 1)(D + 2A) ≤ s - 2A + 1` with `q < D + 2A` gives `q g + 2A ≤ s + 1`.

This proves the lemma from its stated hypotheses, not their C++ code.
-/

namespace Erdos470Research.KawaneCGEPow

open Finset Erdos470Research.SymChain
open scoped ArithmeticFunction.sigma

/-- The certificate: `σ(n) = 2n + x + q z` with `x` a subset sum of the divisors of `m` and `z` a subset sum of the
proper divisors of `m` ⇒ `n = m q^e` (`e ≥ 1`) is pseudoperfect. -/
theorem pseudoperfect_of_shift {m q e x z : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (he : 1 ≤ e)
    (hx : IsSubsetSum m.divisors x) (hz : IsSubsetSum m.properDivisors z)
    (hsum : x + q * z + 2 * (m * q ^ e) = σ 1 (m * q ^ e)) :
    (m * q ^ e).Pseudoperfect := by
  have h0 : IsSubsetSum m.properDivisors 0 := ⟨∅, Finset.empty_subset _, by simp⟩
  have hzd : IsSubsetSum m.divisors z := by
    obtain ⟨B, hB, hBs⟩ := hz
    exact ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBs⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  refine StarDigits.pseudoperfect_of_digits (M := m) (q := q) (e := k + 1) hq hqm hm
    (fun i => if i = 0 then x else if i = 1 then z else 0) ?_ ?_ ?_
  · intro i hi
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i <;> simpa
    · have h1 : i ≠ 0 := by omega
      have h2 : i ≠ 1 := by omega
      simp only [h1, h2, ite_false]
      obtain ⟨B, hB, hBs⟩ := h0
      exact ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBs⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simpa using hz
    · have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ 1 := by omega
      simp only [h1, h2, ite_false]
      exact h0
  · rw [← hsum]
    have hrest : ∑ i ∈ range k, q ^ (i + 1 + 1) *
        (if i + 1 + 1 = 0 then x else if i + 1 + 1 = 1 then z else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hrest]
    simp; ring

/-- `(∑_{i<n} q^i)(q - 1) + 1 = q^n` for `q ≥ 1`. -/
theorem geom_mul_add_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (∑ i ∈ range n, q ^ i) * (q - 1) + 1 = q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

/-- `σ(m q^e) = σ(m) σ(q^e)` for a prime `q ∤ m`. -/
theorem sigma_mul_pow {m q e : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) :
    σ 1 (m * q ^ e) = σ 1 m * ∑ i ∈ range (e + 1), q ^ i := by
  have hcop : Nat.Coprime m (q ^ e) :=
    Nat.Coprime.pow_right e (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm))
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hq]

/-- Abundance of `m q^e` forces `q D(m) < 2m`, i.e. `q (2m - σ(m)) < 2m`. -/
theorem mul_D_lt_two_mul {m q e : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hab : 2 * (m * q ^ e) ≤ σ 1 (m * q ^ e)) : q * (2 * m - σ 1 m) < 2 * m := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hqm (dvd_zero _))
  rw [sigma_mul_pow hq hqm] at hab
  set G := ∑ i ∈ range (e + 1), q ^ i with hG
  have hgeo := geom_mul_add_one hq.one_lt.le (e + 1)
  rw [← hG, pow_succ] at hgeo
  set Q := q ^ e with hQ
  set S := σ 1 m with hS
  have hQ0 : 0 < Q := pow_pos hq.pos e
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  simp only [Nat.add_sub_cancel] at hgeo
  -- `2 m Q r ≤ S G r = S (Q (r+1) - 1) < S Q (r+1)`
  have h1 : 2 * (m * Q) * r ≤ S * G * r := Nat.mul_le_mul_right r hab
  have hSpos : 0 < S := by
    rw [hS, ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi) ⟨1, by simp; omega⟩
  have h2 : Q * (2 * m * r) < Q * (S * (r + 1)) := by nlinarith
  have h3 : 2 * m * r < S * (r + 1) := Nat.lt_of_mul_lt_mul_left h2
  rcases le_or_gt S (2 * m) with h | h
  · obtain ⟨D0, hD0⟩ : ∃ D0, 2 * m = S + D0 := ⟨2 * m - S, by omega⟩
    rw [hD0, Nat.add_sub_cancel_left]
    rw [hD0] at h3
    nlinarith
  · rw [Nat.sub_eq_zero_of_le h.le]; simp; omega

/-- The arithmetic of the `k = 1` regime for `e ≥ 2`. -/
theorem cge_k1_pow_mem {m s D q A δ : ℕ} (hmD : m = s + D) (hDe : Even D) (hD2 : 2 ≤ D)
    (hq : D + 2 * A ≤ q) (hm : 2 * D + 5 * A ≤ m) (hlt : q * D < 2 * m) (hgt : m + s < q * D)
    (hlo : s < δ + A) (hhi : δ < m + A) :
    q + A ≤ δ ∧ δ - q + A ≤ s := by
  rcases Nat.lt_or_ge D 4 with h4 | h4
  · -- `D = 2`: `m - 1 < q < m`, impossible
    obtain ⟨k, hk⟩ := hDe
    have hD : D = 2 := by omega
    subst hD
    omega
  · have : 4 * q ≤ q * D := by rw [mul_comm]; exact Nat.mul_le_mul_left q h4
    constructor <;> omega

/-- Kawane's CGE, regime `k = 1`, for `e ≥ 2`: `m` deficient with `σ(m)` even (`D` even), core `[A, s - A]`,
`q ≥ D + 2A`, `m ≥ 2D + 5A`, `m q` deficient, `n = m q^e` abundant and `δ = σ(n) - 2n` in the central gap
`(s - A, m + A)` ⇒ `n` is pseudoperfect. -/
theorem pseudoperfect_cge_k1_pow {m q e A : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm1 : 1 < m) (he : 2 ≤ e)
    (hsm : ∑ i ∈ m.properDivisors, i < m) (hI : SymInterval m.properDivisors A)
    (hσe : Even (σ 1 m))
    (hqD : m - ∑ i ∈ m.properDivisors, i + 2 * A ≤ q)
    (hmD : 2 * (m - ∑ i ∈ m.properDivisors, i) + 5 * A ≤ m)
    (hdef : σ 1 (m * q) < 2 * (m * q))
    (hab : 2 * (m * q ^ e) ≤ σ 1 (m * q ^ e))
    (hlo : ∑ i ∈ m.properDivisors, i < σ 1 (m * q ^ e) - 2 * (m * q ^ e) + A)
    (hhi : σ 1 (m * q ^ e) - 2 * (m * q ^ e) < m + A) :
    (m * q ^ e).Pseudoperfect := by
  have hm0 : 0 < m := by omega
  set s := ∑ i ∈ m.properDivisors, i with hs
  have hσm : σ 1 m = s + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  set D := m - s with hDdef
  have hlt : q * D < 2 * m := by
    have := mul_D_lt_two_mul hq hqm hab
    rwa [hσm, show 2 * m - (s + m) = D by omega] at this
  have hgt : m + s < q * D := by
    have h1 := sigma_mul_pow (e := 1) hq hqm
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add] at h1
    rw [h1, hσm] at hdef
    have hmq : m * q = q * s + q * D := by
      have : m = s + D := by omega
      rw [this]; ring
    nlinarith
  have hDe : Even D := by
    rw [hσm] at hσe
    obtain ⟨k, hk⟩ := hσe
    exact ⟨m - k, by omega⟩
  set δ := σ 1 (m * q ^ e) - 2 * (m * q ^ e) with hδ
  obtain ⟨h1, h2⟩ := cge_k1_pow_mem (m := m) (s := s) (D := D) (q := q) (A := A) (δ := δ)
    (by omega) hDe (by obtain ⟨k, hk⟩ := hDe; omega) hqD hmD hlt hgt hlo hhi
  obtain ⟨B, hB, hBsum⟩ := hI (δ - q) (by omega) h2
  exact pseudoperfect_of_shift (x := δ - q) (z := 1) hq hqm hm0 (by omega)
    ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBsum⟩
    ⟨{1}, by simp [Nat.mem_properDivisors]; omega, by simp⟩ (by omega)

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

/-- Kawane's CGE, general regime, for every `e ≥ 1`: gaps `≤ g` between the subset sums of the proper divisors of `m`
on `[0, s]`, core `[A, s - A]`, `q g + 2A ≤ s + 1`, `m ≥ 2D + 5A`, `n = m q^e` abundant and `δ = σ(n) - 2n` in the
central gap `(s - A, m + A)` ⇒ `n` is pseudoperfect. -/
theorem pseudoperfect_cge_general_pow {m q e A g : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm1 : 1 < m)
    (he : 1 ≤ e) (hsm : ∑ i ∈ m.properDivisors, i < m) (hI : SymInterval m.properDivisors A)
    (hgap : ∀ x < ∑ i ∈ m.properDivisors, i,
      ∃ z, IsSubsetSum m.properDivisors z ∧ x < z ∧ z ≤ x + g)
    (hqg : q * g + 2 * A ≤ ∑ i ∈ m.properDivisors, i + 1)
    (hmD : 2 * (m - ∑ i ∈ m.properDivisors, i) + 5 * A ≤ m)
    (hab : 2 * (m * q ^ e) ≤ σ 1 (m * q ^ e))
    (hlo : ∑ i ∈ m.properDivisors, i < σ 1 (m * q ^ e) - 2 * (m * q ^ e) + A)
    (hhi : σ 1 (m * q ^ e) - 2 * (m * q ^ e) < m + A) :
    (m * q ^ e).Pseudoperfect := by
  have hm0 : 0 < m := by omega
  set s := ∑ i ∈ m.properDivisors, i with hs
  set δ := σ 1 (m * q ^ e) - 2 * (m * q ^ e) with hδ
  set L := δ + A - s with hL
  -- `L - 1 < D + 2A - 1 ≤ s ≤ q s`
  have hqs : s ≤ q * s := Nat.le_mul_of_pos_left s hq.pos
  have hx0 : (L - 1) / q < s := by
    rw [Nat.div_lt_iff_lt_mul hq.pos]; rw [mul_comm] at hqs; omega
  obtain ⟨z, hz, hz1, hz2⟩ := hgap _ hx0
  obtain ⟨hlow, hupp⟩ := first_shift hq.pos hz1 hz2
  obtain ⟨B, hB, hBsum⟩ := hI (δ - q * z) (by omega) (by omega)
  exact pseudoperfect_of_shift (x := δ - q * z) (z := z) hq hqm hm0 he
    ⟨B, hB.trans Nat.properDivisors_subset_divisors, hBsum⟩ hz (by omega)

/-- Link to their Pareto-leaf condition: `q < D + 2A` and `(g + 1)(D + 2A) ≤ s - 2A + 1` (with `2A ≤ s`) give
`q g + 2A ≤ s + 1`. -/
theorem leaf_general_cond {s D A q g : ℕ} (hq : q < D + 2 * A) (h2A : 2 * A ≤ s)
    (hcode : (g + 1) * (D + 2 * A) ≤ s - 2 * A + 1) : q * g + 2 * A ≤ s + 1 := by
  have h1 : q * g ≤ (D + 2 * A) * g := Nat.mul_le_mul_right g hq.le
  have h2 : (g + 1) * (D + 2 * A) = (D + 2 * A) * g + D + 2 * A := by ring
  omega

end Erdos470Research.KawaneCGEPow
