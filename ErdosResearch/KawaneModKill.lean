module

public import Mathlib
public import ErdosResearch.KawaneCGEPow

@[expose] public section

/-!
# Erdős Problem 470: Kawane's Lemma (3) (excess identity and the "mod-kill" guarantees), in Lean

See `notes/kawane-v3-review.md` (session 186) and `check_symbolic_mod_kill` in their `verify_part1_opan6_full.cpp`.

For `n = m t` with `gcd(m, t) = 1`, `n` odd and abundant, the excess is `δ = σ(n) - 2n`. Their code computes a
guaranteed divisor `G` of both `m` and `σ(m)` and a guaranteed 2-adic valuation `v` of `σ(m)`, and discards every
inherited hole `h` (a value below `A` that is not a subset sum) with `h` odd (`v ≥ 1`), `h ≢ 2 (mod 4)` (`v ≥ 2`) or
`G ∤ h`. This is sound because `δ` and `σ(m) - δ` (the complementary high hole) always satisfy those constraints:

* `sigma_mul_pow_succ`: Lemma (3)'s identity `σ(m q^(k+1)) = σ(m) + q σ(m q^k)` (so `δ = σ(m) - q D(m q^k)`).
* `dvd_excess`, `dvd_sigma_sub_excess`: `G ∣ m`, `G ∣ σ(m)` ⇒ `G ∣ δ` and `G ∣ σ(m) - δ`.
* `even_excess`, `excess_mod_four`: `2 ∣ σ(m)` ⇒ `δ` even; `4 ∣ σ(m)` ⇒ `δ ≡ 2 (mod 4)`; same for `σ(m) - δ` when
  `δ ≤ σ(m)`.
-/

namespace Erdos470Research.KawaneModKill

open Finset
open scoped ArithmeticFunction.sigma

/-- Lemma (3)'s identity: `σ(m q^(k+1)) = σ(m) + q σ(m q^k)` for a prime `q ∤ m`. -/
theorem sigma_mul_pow_succ {m q k : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) :
    σ 1 (m * q ^ (k + 1)) = σ 1 m + q * σ 1 (m * q ^ k) := by
  rw [KawaneCGEPow.sigma_mul_pow hq hqm, KawaneCGEPow.sigma_mul_pow hq hqm, Finset.sum_range_succ',
    Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [pow_succ, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sigma_dvd {m t : ℕ} (hcop : Nat.Coprime m t) : σ 1 m ∣ σ 1 (m * t) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact Dvd.intro _ rfl

/-- `G ∣ m` and `G ∣ σ(m)` ⇒ `G ∣ δ(m t)`. -/
theorem dvd_excess {m t G : ℕ} (hcop : Nat.Coprime m t) (hGm : G ∣ m) (hGs : G ∣ σ 1 m) :
    G ∣ σ 1 (m * t) - 2 * (m * t) :=
  Nat.dvd_sub (hGs.trans (sigma_dvd hcop)) (Dvd.dvd.mul_left (Dvd.dvd.mul_right hGm t) 2)

/-- The complementary (high) hole: `G ∣ σ(m) - δ(m t)`. -/
theorem dvd_sigma_sub_excess {m t G : ℕ} (hcop : Nat.Coprime m t) (hGm : G ∣ m) (hGs : G ∣ σ 1 m) :
    G ∣ σ 1 m - (σ 1 (m * t) - 2 * (m * t)) :=
  Nat.dvd_sub hGs (dvd_excess hcop hGm hGs)

/-- `2 ∣ σ(m)` ⇒ `δ(m t)` is even. -/
theorem even_excess {m t : ℕ} (hcop : Nat.Coprime m t) (h2 : 2 ∣ σ 1 m) :
    2 ∣ σ 1 (m * t) - 2 * (m * t) :=
  Nat.dvd_sub (h2.trans (sigma_dvd hcop)) (Dvd.intro _ rfl)

/-- `4 ∣ σ(m)`, `m t` odd and abundant ⇒ `δ(m t) ≡ 2 (mod 4)`. -/
theorem excess_mod_four {m t : ℕ} (hcop : Nat.Coprime m t) (hodd : Odd (m * t))
    (hab : 2 * (m * t) ≤ σ 1 (m * t)) (h4 : 4 ∣ σ 1 m) :
    (σ 1 (m * t) - 2 * (m * t)) % 4 = 2 := by
  obtain ⟨a, ha⟩ := h4.trans (sigma_dvd hcop)
  obtain ⟨b, hb⟩ := hodd
  omega

/-- `4 ∣ σ(m)`, `m t` odd and abundant, `δ ≤ σ(m)` ⇒ `σ(m) - δ ≡ 2 (mod 4)`. -/
theorem sigma_sub_excess_mod_four {m t : ℕ} (hcop : Nat.Coprime m t) (hodd : Odd (m * t))
    (hab : 2 * (m * t) ≤ σ 1 (m * t)) (h4 : 4 ∣ σ 1 m)
    (hle : σ 1 (m * t) - 2 * (m * t) ≤ σ 1 m) :
    (σ 1 m - (σ 1 (m * t) - 2 * (m * t))) % 4 = 2 := by
  have h := excess_mod_four hcop hodd hab h4
  obtain ⟨a, ha⟩ := h4
  omega

end Erdos470Research.KawaneModKill
