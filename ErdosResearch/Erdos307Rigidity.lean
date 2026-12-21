module

public import Mathlib

@[expose] public section

/-!
# Erdős #307 (Barbeau 1976): the rigidity of a solution

Erdős #307 asks for finite sets of primes `P`, `Q` with `(∑_{p ∈ P} 1/p) (∑_{q ∈ Q} 1/q) = 1`.
Write `num S = ∑_{p ∈ S} ∏_{r ∈ S \ {p}} r`, so that `∑_{p ∈ S} 1/p = num S / ∏ S` (and `num S` is the
arithmetic derivative of the squarefree number `∏ S`).

* `Erdos307.coprime_num`: for a set of primes, `num S` is coprime to `∏ S`, so the fraction is already in
  lowest terms.
* `Erdos307.rigidity`: in a solution, `num P = ∏ Q`, `num Q = ∏ P` and `P`, `Q` are disjoint.
* `Erdos307.solution_iff`: conversely, these two identities give a solution (so #307 asks exactly for two
  squarefree numbers `x, y > 1` with `x' = y` and `y' = x`, with `'` the arithmetic derivative).
* `Erdos307.two_le_sum_inv_union`: in a solution, `∑_{r ∈ P ∪ Q} 1/r ≥ 2`.

The reduction was proposed in Pablo's task of 2026-12-21. It is not new: it appears in Ufnarovski–Åhlander (2003) and in
V. Bonfioli's public formalisation (github.com/ElVec1o/erdos307, `Rigidity.lean`). This is our own check
(see `notes/erdos-307.md`, session 247).
-/

namespace Erdos307

open Finset

/-- The numerator of `∑_{p ∈ S} 1/p` over the denominator `∏ S`. -/
def num (S : Finset ℕ) : ℕ := ∑ p ∈ S, ∏ r ∈ S.erase p, r

lemma prod_erase_cast {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hp0 : p ≠ 0) :
    ∏ r ∈ S.erase p, (r : ℚ) = (∏ r ∈ S, (r : ℚ)) / p := by
  rw [← Finset.mul_prod_erase S (fun r : ℕ => (r : ℚ)) hp]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  field_simp

/-- `num S = ∏ S · ∑_{p ∈ S} 1/p` in `ℚ`. -/
lemma num_cast {S : Finset ℕ} (hS : ∀ p ∈ S, p ≠ 0) :
    (num S : ℚ) = (∏ r ∈ S, (r : ℚ)) * ∑ p ∈ S, (p : ℚ)⁻¹ := by
  simp only [num, Nat.cast_sum, Nat.cast_prod]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [prod_erase_cast hp (hS p hp), div_eq_mul_inv]

/-- For a set of primes, `num S` and `∏ S` are coprime: every `p ∈ S` divides all the terms of
`num S` except `∏_{r ∈ S \ {p}} r`, which it does not divide. -/
theorem coprime_num {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Nat.Coprime (num S) (∏ r ∈ S, r) := by
  apply Nat.coprime_of_dvd
  intro k hk hkA hkx
  have hkS : k ∈ S := by
    obtain ⟨r, hr, hkr⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 hkx
    rwa [(Nat.prime_dvd_prime_iff_eq hk (hS r hr)).1 hkr]
  unfold num at hkA
  rw [← Finset.add_sum_erase S _ hkS] at hkA
  have hrest : k ∣ ∑ p ∈ S.erase k, ∏ r ∈ S.erase p, r := by
    apply Finset.dvd_sum
    intro p hp
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hp).symm, hkS⟩)
  have h1 : k ∣ ∏ r ∈ S.erase k, r := (Nat.dvd_add_left hrest).1 hkA
  obtain ⟨r, hr, hkr⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 h1
  have hkr' : k = r := (Nat.prime_dvd_prime_iff_eq hk (hS r (Finset.mem_of_mem_erase hr))).1 hkr
  exact Finset.ne_of_mem_erase hr hkr'.symm

/-- **Rigidity.** In a solution of Erdős #307, `num P = ∏ Q`, `num Q = ∏ P`, and `P ∩ Q = ∅`. -/
theorem rigidity {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    num P = ∏ q ∈ Q, q ∧ num Q = ∏ p ∈ P, p ∧ Disjoint P Q := by
  have hx0 : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hy0 : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQ q hq).pos
  have hA := num_cast (S := P) fun p hp => (hP p hp).ne_zero
  have hB := num_cast (S := Q) fun q hq => (hQ q hq).ne_zero
  have hAB : num P * num Q = (∏ p ∈ P, p) * ∏ q ∈ Q, q := by
    have : ((num P * num Q : ℕ) : ℚ) = (((∏ p ∈ P, p) * ∏ q ∈ Q, q : ℕ) : ℚ) := by
      rw [Nat.cast_mul, hA, hB, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
      calc _ = (∏ p ∈ P, (p : ℚ)) * (∏ q ∈ Q, (q : ℚ)) *
            ((∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := by ring
        _ = _ := by rw [h, mul_one]
    exact_mod_cast this
  have hcA := coprime_num hP
  have hcB := coprime_num hQ
  have hAy : num P ∣ ∏ q ∈ Q, q :=
    hcA.dvd_of_dvd_mul_left ⟨num Q, by rw [hAB, mul_comm]⟩
  have hBx : num Q ∣ ∏ p ∈ P, p :=
    hcB.dvd_of_dvd_mul_left ⟨num P, by rw [mul_comm (num Q) (num P), hAB, mul_comm]⟩
  have hle1 := Nat.le_of_dvd hy0 hAy
  have hle2 := Nat.le_of_dvd hx0 hBx
  have e1 : num P = ∏ q ∈ Q, q := by nlinarith
  have e2 : num Q = ∏ p ∈ P, p := by nlinarith
  refine ⟨e1, e2, Finset.disjoint_left.2 fun r hrP hrQ => ?_⟩
  have hrA : r ∣ num P := e1 ▸ Finset.dvd_prod_of_mem _ hrQ
  have hrx : r ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hrP
  have := Nat.dvd_gcd hrA hrx
  rw [hcA.gcd_eq_one] at this
  exact (hP r hrP).not_dvd_one this

/-- **The reformulation.** For sets of primes, `(∑_P 1/p)(∑_Q 1/q) = 1` holds iff `num P = ∏ Q` and
`num Q = ∏ P`, i.e. iff `x = ∏ P` and `y = ∏ Q` satisfy `x' = y`, `y' = x` (arithmetic derivative). -/
theorem solution_iff {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 ↔
      num P = ∏ q ∈ Q, q ∧ num Q = ∏ p ∈ P, p := by
  refine ⟨fun h => ⟨(rigidity hP hQ h).1, (rigidity hP hQ h).2.1⟩, fun ⟨e1, e2⟩ => ?_⟩
  have hA := num_cast (S := P) fun p hp => (hP p hp).ne_zero
  have hB := num_cast (S := Q) fun q hq => (hQ q hq).ne_zero
  rw [e1, Nat.cast_prod] at hA
  rw [e2, Nat.cast_prod] at hB
  have hx : (∏ p ∈ P, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => by
    exact_mod_cast (hP p hp).ne_zero
  have hy : (∏ q ∈ Q, (q : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => by
    exact_mod_cast (hQ q hq).ne_zero
  have h1 : ∑ p ∈ P, (p : ℚ)⁻¹ = (∏ q ∈ Q, (q : ℚ)) / ∏ p ∈ P, (p : ℚ) := by
    rw [eq_div_iff hx, hA]; ring
  have h2 : ∑ q ∈ Q, (q : ℚ)⁻¹ = (∏ p ∈ P, (p : ℚ)) / ∏ q ∈ Q, (q : ℚ) := by
    rw [eq_div_iff hy, hB]; ring
  rw [h1, h2]
  field_simp

/-- In a solution, the reciprocals of `P ∪ Q` sum to at least `2` (`s + 1/s ≥ 2`). -/
theorem two_le_sum_inv_union {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    2 ≤ ∑ r ∈ P ∪ Q, (r : ℚ)⁻¹ := by
  rw [Finset.sum_union (rigidity hP hQ h).2.2]
  have hs : 0 ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := Finset.sum_nonneg fun p _ => by positivity
  have ht : 0 ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := Finset.sum_nonneg fun q _ => by positivity
  nlinarith [sq_nonneg ((∑ p ∈ P, (p : ℚ)⁻¹) - ∑ q ∈ Q, (q : ℚ)⁻¹)]

/-- Sanity check of the definitions on Cambie's coprime example `(1 + 1/5)(1/2 + 1/3) = 1`, where the
same identities hold: `num {1, 5} = 6 = 2 · 3` and `num {2, 3} = 5 = 1 · 5`. -/
example : num {1, 5} = 2 * 3 ∧ num {2, 3} = 1 * 5 := by decide

end Erdos307
