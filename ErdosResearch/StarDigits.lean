module

public import Mathlib
public import ErdosResearch.OddWeirdLastPrime
public import ErdosResearch.SubsetSumSymChain

@[expose] public section

/-!
# Erdős Problem 470: soundness of the star loop (`pp_Mqe`) in `family`

See `paper/omega6-draft.md` §3 ("Star loop (soundness)") and `notes/erdos-470.md` (session 181).

For `N = M q^e` with `q` prime and `q ∤ M`, `scripts/odd_weird_family.py` (and its C port) certifies `N`
pseudoperfect by writing `σ(N) - 2N = ∑_{i<e} q^i s_i + q^e s_e`, where every `s_i` (`i < e`) is a subset sum of
the divisors of `M` and `s_e` is a subset sum of the proper divisors of `M` (digit-by-digit DFS).

* `pseudoperfect_of_digit_sets`: the certificate with explicit subsets `B i` gives a set of proper divisors
  `{q^i d : i ≤ e, d ∈ B i}` of `N` with sum `σ(N) - 2N`, so its complement sums to `N`.
* `pseudoperfect_of_digits`: the same with `IsSubsetSum` digits (the form used in the draft).
* That a certified `M q^e` covers every multiple (exponents `≥ e`) is `ErdosResearch.Upstream.Pseudoperfect.of_dvd`.

This proves the argument, not the code; the code is tied to it by `scripts/pstruct_check.py` and
`scripts/family_bruteforce_check.py`.
-/

namespace Erdos470Research.StarDigits

open Finset Erdos470Research.SymChain
open scoped ArithmeticFunction.sigma

/-- The map `(i, d) ↦ q^i d` is injective on pairs with `d ∣ M`, when `q` is prime and `q ∤ M`. -/
theorem pow_mul_inj {M q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) {i j d d' : ℕ}
    (hd : d ∣ M) (hd' : d' ∣ M) (h : q ^ i * d = q ^ j * d') : i = j ∧ d = d' := by
  have key : ∀ {i j d d' : ℕ}, d ∣ M → d' ∣ M → i ≤ j → q ^ i * d = q ^ j * d' → i = j ∧ d = d' := by
    intro i j d d' hd hd' hij h
    have hpos : 0 < q ^ i := pow_pos hq.pos i
    have h2 : q ^ i * d = q ^ i * (q ^ (j - i) * d') := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
    have h3 : d = q ^ (j - i) * d' := Nat.eq_of_mul_eq_mul_left hpos h2
    rcases Nat.eq_zero_or_pos (j - i) with h0 | h0
    · refine ⟨by omega, ?_⟩
      rw [h3, h0, pow_zero, one_mul]
    · exfalso
      apply hqM
      refine dvd_trans ?_ hd
      rw [h3]
      exact dvd_mul_of_dvd_left (dvd_pow_self q h0.ne') d'
  rcases le_total i j with hij | hij
  · exact key hd hd' hij h
  · obtain ⟨h1, h2⟩ := key hd' hd hij h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- Star-loop certificate with explicit digit sets: if `B i ⊆ divisors M` for `i < e`, `B e ⊆ properDivisors M` and
`∑_{i ≤ e} q^i ∑ (B i) + 2N = σ(N)` for `N = M q^e`, then `N` is pseudoperfect. -/
theorem pseudoperfect_of_digit_sets {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M)
    (B : ℕ → Finset ℕ) (hB : ∀ i < e, B i ⊆ M.divisors) (hBe : B e ⊆ M.properDivisors)
    (hsum : ∑ i ∈ range (e + 1), q ^ i * ∑ d ∈ B i, d + 2 * (M * q ^ e) = σ 1 (M * q ^ e)) :
    (M * q ^ e).Pseudoperfect := by
  have hBd : ∀ i ∈ range (e + 1), B i ⊆ M.divisors := by
    intro i hi
    rcases Nat.lt_or_ge i e with h | h
    · exact hB i h
    · have : i = e := by simp at hi; omega
      subst this; exact hBe.trans Nat.properDivisors_subset_divisors
  have hqpos : 0 < q ^ e := pow_pos hq.pos e
  have hN : 0 < M * q ^ e := Nat.mul_pos hM hqpos
  -- the index set of pairs and its image
  set P : Finset (ℕ × ℕ) := (range (e + 1)).sigma (fun i => B i) |>.map (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding
    with hP
  have hPmem : ∀ p ∈ P, p.1 ∈ range (e + 1) ∧ p.2 ∈ B p.1 := by
    intro p hp
    simp only [hP, mem_map, mem_sigma, Equiv.toEmbedding_apply] at hp
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hp
    exact ⟨ha, hb⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => q ^ p.1 * p.2) P := by
    intro p hp p' hp' h
    obtain ⟨hp1, hp2⟩ := hPmem p hp
    obtain ⟨hp1', hp2'⟩ := hPmem p' hp'
    have hd := Nat.dvd_of_mem_divisors (hBd _ hp1 hp2)
    have hd' := Nat.dvd_of_mem_divisors (hBd _ hp1' hp2')
    obtain ⟨h1, h2⟩ := pow_mul_inj hq hqM hd hd' h
    exact Prod.ext h1 h2
  set X := P.image (fun p : ℕ × ℕ => q ^ p.1 * p.2) with hX
  have hXsum : ∑ x ∈ X, x = ∑ i ∈ range (e + 1), q ^ i * ∑ d ∈ B i, d := by
    rw [hX, sum_image hinj, hP, sum_map, sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    rfl
  have hXsub : X ⊆ (M * q ^ e).properDivisors := by
    intro x hx
    rw [hX, mem_image] at hx
    obtain ⟨⟨i, d⟩, hp, rfl⟩ := hx
    obtain ⟨hi, hdB⟩ := hPmem _ hp
    simp only at hi hdB ⊢
    have hie : i ≤ e := by simp at hi; omega
    have hdM : d ∣ M := Nat.dvd_of_mem_divisors (hBd _ hi hdB)
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [mul_comm M]
      exact mul_dvd_mul (pow_dvd_pow q hie) hdM
    · rcases Nat.lt_or_ge i e with h | h
      · have h1 : q ^ i * d ≤ q ^ i * M := Nat.mul_le_mul_left _ (Nat.le_of_dvd hM hdM)
        have h2 : q ^ i < q ^ e := Nat.pow_lt_pow_right hq.one_lt h
        have h3 : q ^ i * M < q ^ e * M := Nat.mul_lt_mul_of_pos_right h2 hM
        rw [mul_comm M]; omega
      · have hi' : i = e := by omega
        subst hi'
        have hdlt : d < M := (Nat.mem_properDivisors.mp (hBe hdB)).2
        rw [mul_comm M]
        exact Nat.mul_lt_mul_of_pos_left hdlt hqpos
  refine Erdos470Research.pseudoperfect_of_compl hN hXsub ?_
  have hsig : σ 1 (M * q ^ e) = ∑ i ∈ (M * q ^ e).properDivisors, i + M * q ^ e := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- Star-loop certificate in the draft's form: digits `s i` that are subset sums of the divisors of `M` (`i < e`)
and of the proper divisors of `M` (`i = e`), with `∑_{i ≤ e} q^i s_i = σ(N) - 2N` for `N = M q^e`. -/
theorem pseudoperfect_of_digits {M q e : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M)
    (s : ℕ → ℕ) (hs : ∀ i < e, IsSubsetSum M.divisors (s i)) (hse : IsSubsetSum M.properDivisors (s e))
    (hsum : ∑ i ∈ range (e + 1), q ^ i * s i + 2 * (M * q ^ e) = σ 1 (M * q ^ e)) :
    (M * q ^ e).Pseudoperfect := by
  classical
  let B : ℕ → Finset ℕ := fun i =>
    if h : i < e then Classical.choose (hs i h) else Classical.choose hse
  have hBsum : ∀ i ∈ range (e + 1), ∑ d ∈ B i, d = s i := by
    intro i hi
    rcases Nat.lt_or_ge i e with h | h
    · simp only [B, h, dite_true]; exact (Classical.choose_spec (hs i h)).2
    · have : i = e := by simp at hi; omega
      subst this
      simp only [B, lt_irrefl, dite_false]; exact (Classical.choose_spec hse).2
  refine pseudoperfect_of_digit_sets hq hqM hM B ?_ ?_ ?_
  · intro i h
    simp only [B, h, dite_true]; exact (Classical.choose_spec (hs i h)).1
  · simp only [B, lt_irrefl, dite_false]; exact (Classical.choose_spec hse).1
  · rw [← hsum]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hBsum i hi]

/-- Example: `945 = 35 · 3^3`, `σ(945) - 2·945 = 30 = 6 + 3·8` with `6 = 1 + 5` and `8 = 1 + 7` (divisors of `35`). -/
example : (35 * 3 ^ 3).Pseudoperfect := by
  refine pseudoperfect_of_digit_sets (M := 35) (q := 3) (e := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun i => if i = 0 then {1, 5} else if i = 1 then {1, 7} else ∅) ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> decide
  · simp
  · rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel

end Erdos470Research.StarDigits
