module

public import Mathlib

@[expose] public section

/-!
# Infinitely many weird numbers (Benkoski–Erdős 1974)

Reference: S. J. Benkoski and P. Erdős, *On weird and pseudoperfect numbers*, Math. Comp. 28
(1974), 617–623 (Zbl 0279.10005). See `notes/erdos-470.md` (session 169).

* `Nat.Weird.mul_prime`: if `n` is weird and `p` is a prime with `σ(n) < p`, then `n * p` is weird.
* `Nat.infinite_weird`: there are infinitely many weird numbers (`70 * p` for every prime
  `p > σ(70) = 144`).

Classical results; this is only a Lean check. Mathlib master (checked 2026-12-08) has
`Nat.weird_seventy` but neither of these statements.
-/

namespace Nat

open Finset

/-- **Benkoski–Erdős.** If `n` is weird and `p` is a prime larger than the sum of the divisors of
`n`, then `n * p` is weird. -/
theorem Weird.mul_prime {n p : ℕ} (hw : n.Weird) (hp : p.Prime)
    (hσ : ∑ i ∈ n.divisors, i < p) : (n * p).Weird := by
  have hn0 : n ≠ 0 := hw.pos.ne'
  have hnp0 : n * p ≠ 0 := Nat.mul_ne_zero hn0 hp.ne_zero
  refine ⟨hw.1.of_dvd (Dvd.intro p rfl) hnp0, ?_⟩
  rintro ⟨-, s, hs, hsum⟩
  apply hw.2
  -- `p ∤ n`, since `n ≤ σ(n) < p`.
  have hnσ : n ≤ ∑ i ∈ n.divisors, i :=
    single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (mem_divisors_self n hn0)
  have hpn : ¬ p ∣ n := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h; omega
  set S1 := s.filter (fun d => ¬ p ∣ d)
  set S2 := s.filter (fun d => p ∣ d)
  set T := S2.image (fun d => d / p)
  have hsplit : ∑ d ∈ s, d = ∑ d ∈ S1, d + ∑ d ∈ S2, d := by
    rw [add_comm]; exact (sum_filter_add_sum_filter_not s (fun d => p ∣ d) id).symm
  have hinj : Set.InjOn (fun d => d / p) (S2 : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    simp only at hab
    rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb', hab]
  have hS2 : ∑ d ∈ S2, d = p * ∑ d ∈ T, d := by
    rw [sum_image hinj, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    exact (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
  -- every element of `S1` divides `n`
  have hS1sub : S1 ⊆ n.divisors := by
    intro d hd
    obtain ⟨hds, hnd⟩ := mem_filter.mp hd
    have hdnp : d ∣ n * p := (mem_properDivisors.mp (hs hds)).1
    have hcop : d.Coprime p :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd))
    exact mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hdnp, hn0⟩
  have hS1le : ∑ d ∈ S1, d ≤ ∑ i ∈ n.divisors, i :=
    sum_le_sum_of_subset hS1sub
  -- every element of `T` is a proper divisor of `n`
  have hTsub : T ⊆ n.properDivisors := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    obtain ⟨hds, hpd⟩ := mem_filter.mp hd
    obtain ⟨hdnp, hdlt⟩ := mem_properDivisors.mp (hs hds)
    obtain ⟨k, rfl⟩ := hpd
    rw [Nat.mul_div_cancel_left k hp.pos]
    refine mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [mul_comm n p] at hdnp
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdnp
    · rw [mul_comm n p] at hdlt
      exact lt_of_mul_lt_mul_left hdlt (Nat.zero_le p)
  -- `∑ S1 + p * ∑ T = n * p` and `∑ S1 < p` force `∑ S1 = 0`, `∑ T = n`
  have heq : ∑ d ∈ S1, d + p * ∑ d ∈ T, d = n * p := by rw [← hS2, ← hsplit, hsum]
  have hlt : ∑ d ∈ S1, d < p := lt_of_le_of_lt hS1le hσ
  have hT : ∑ d ∈ T, d = n := by
    have hmod := congrArg (· % p) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mul_mod_left, Nat.mod_eq_of_lt hlt] at hmod
    rw [hmod, zero_add, mul_comm n p] at heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  exact ⟨Nat.pos_of_ne_zero hn0, T, hTsub, hT⟩

/-- There are infinitely many weird numbers (Benkoski–Erdős 1974). -/
theorem infinite_weird : {n : ℕ | n.Weird}.Infinite := by
  have h70 : ∑ i ∈ (70 : ℕ).divisors, i = 144 := by decide
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 145)
  refine ⟨70 * p, weird_seventy.mul_prime hp (by omega), by omega⟩

end Nat
