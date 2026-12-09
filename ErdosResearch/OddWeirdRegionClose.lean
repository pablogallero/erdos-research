module

public import Mathlib
public import ErdosResearch.Upstream
public import ErdosResearch.ThreePowAbundancy

@[expose] public section

/-!
# Erdős Problem 470, ω = 6: the region test `(3, ≥ E*)` follows from the exact root `3 ^ E*`

See `paper/omega6-draft.md` §3 ("Roots and the region test") and `notes/erdos-470.md` (session 174).

The ω = 6 search closes when owf's *region child* `(3, ≥ E)` is True, i.e. when no `3 ^ e · m` with `e ≥ E` is weird.
This module shows that, once the threshold `E*` is known, the region child adds nothing beyond the exact root `3 ^ E*`:

* `not_weird_three_pow_of_root`: let `3 ∤ m`, `E₀ ≤ e`, and suppose
  (threshold) `4 m < 3 σ(m)` implies that `3 ^ E₀ · m` is non-deficient, and
  (root) `3 ^ E₀ · m` is not weird.
  Then `3 ^ e · m` is not weird.

*Proof.* If `3 ^ e · m` were weird, it would be non-deficient, so `4 m < 3 σ(m)` (`ThreePowAbundancy`). By the threshold,
`3 ^ E₀ · m` is non-deficient. It is not weird, so it is abundant and pseudoperfect, or perfect and hence pseudoperfect.
It divides `3 ^ e · m`, so `3 ^ e · m` is pseudoperfect: a contradiction. ∎

For ω = 6 with `E₀ = 51`, the threshold hypothesis for every `m` coprime to 6 with `ω(m) = 5` is the exhaustive computation
`scripts/three_e0_exact.py 5 51` (session 162; `E* = 51`), and the root hypothesis is the exact root `3 ^ 51` of the search.
Neither is formalised here: both stay premises.
-/

namespace Erdos470Research

open ArithmeticFunction ErdosResearch.Upstream
open scoped ArithmeticFunction.sigma

/-- `n ≠ 0` is non-deficient iff `2 n ≤ σ(n)`. -/
theorem not_deficient_iff_two_mul_le_sigma {n : ℕ} :
    ¬ n.Deficient ↔ 2 * n ≤ σ 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

/-- A non-deficient number that is not weird is pseudoperfect. -/
theorem pseudoperfect_of_not_deficient_of_not_weird {n : ℕ} (hn : n ≠ 0)
    (hd : ¬ n.Deficient) (hw : ¬ n.Weird) : n.Pseudoperfect := by
  by_cases ha : n.Abundant
  · by_contra hp
    exact hw ⟨ha, hp⟩
  · apply Nat.Perfect.pseudoperfect
    refine ⟨?_, Nat.pos_of_ne_zero hn⟩
    unfold Nat.Deficient at hd
    unfold Nat.Abundant at ha
    omega

/-- **The region test follows from the exact root.** If `3 ∤ m`, `E₀ ≤ e`, `ρ(m) > 4/3` forces `3 ^ E₀ · m` to be
non-deficient, and `3 ^ E₀ · m` is not weird, then `3 ^ e · m` is not weird. -/
theorem not_weird_three_pow_of_root {E₀ e m : ℕ} (hm : ¬ 3 ∣ m) (he : E₀ ≤ e)
    (hthr : 4 * m < 3 * σ 1 m → 2 * (3 ^ E₀ * m) ≤ σ 1 (3 ^ E₀ * m))
    (hroot : ¬ (3 ^ E₀ * m).Weird) :
    ¬ (3 ^ e * m).Weird := by
  intro hw
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 3)
  have hnd : ¬ (3 ^ e * m).Deficient := fun hd => Deficient.not_weird hd hw
  have h4 : 4 * m < 3 * σ 1 m :=
    ErdosResearch.ThreePow.four_mul_lt_three_mul_sigma_one hm (not_deficient_iff_two_mul_le_sigma.1 hnd)
  have hnd0 : ¬ (3 ^ E₀ * m).Deficient := not_deficient_iff_two_mul_le_sigma.2 (hthr h4)
  have hpp : (3 ^ E₀ * m).Pseudoperfect :=
    pseudoperfect_of_not_deficient_of_not_weird (by positivity) hnd0 hroot
  exact Weird.not_pseudoperfect_of_dvd hw (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 he) m) hpp

/-- Quantified form, as used for the closing step: if the threshold and the root hold for every `m` of a class `S`
(for ω = 6: odd, `3 ∤ m`, `ω(m) = 5`), then no `3 ^ e · m` with `e ≥ E₀` and `m ∈ S` is weird. -/
theorem region_of_root {E₀ : ℕ} {S : ℕ → Prop} (hS : ∀ m, S m → ¬ 3 ∣ m)
    (hthr : ∀ m, S m → 4 * m < 3 * σ 1 m → 2 * (3 ^ E₀ * m) ≤ σ 1 (3 ^ E₀ * m))
    (hroot : ∀ m, S m → ¬ (3 ^ E₀ * m).Weird) :
    ∀ e m, E₀ ≤ e → S m → ¬ (3 ^ e * m).Weird :=
  fun _ m he hm => not_weird_three_pow_of_root (hS m hm) he (hthr m hm) (hroot m hm)

end Erdos470Research
