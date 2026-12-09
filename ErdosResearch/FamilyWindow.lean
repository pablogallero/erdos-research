module

public import Mathlib
public import ErdosResearch.OddWeirdLastPrime
public import ErdosResearch.SubsetSumSymChain

@[expose] public section

/-!
# Erdős Problem 470: soundness of the window shortcut in `family`

See `paper/omega6-draft.md` §3 ("Windows") and `notes/erdos-470.md` (session 180).

In `scripts/odd_weird_family.py` (and its C port), for a deficient prefix `M` with `s = ∑ properDivisors M < M`,
`D = 2M - σ(M) = M - s` and an interval `[c, s - c]` of subset sums of the proper divisors of `M` (Lemma C,
`SubsetSumSymChain.lean`) with `c ≤ C`, the code tests one by one only the primes `q` in the three windows
`[q0, ⌊C/D⌋+1]`, `[⌊(s-C)/D⌋, ⌊(M+C)/D⌋+1]` and `[⌊(σ(M)-C)/D⌋, qtop]`, and declares every other prime pseudoperfect.

* `window_mem`: a `q` outside the windows has `Dq` in `[c, s - c]` or `Dq - M` in `[c, s - c]` (floor arithmetic).
* `pseudoperfect_of_window`: hence `M q` is pseudoperfect for every prime `q ∤ M` outside the windows
  (Lemma B with `a = 0`, i.e. `pseudoperfect_mul_prime` with `A = properDivisors M`, `k = D`).

This proves the argument, not the code; the code is tied to it by `scripts/pstruct_check.py`.
-/

namespace Erdos470Research.FamilyWindow

open Finset Erdos470Research.SymChain

/-- `⌊X/D⌋ + 1 < q ⇒ X < D q`. -/
theorem lt_mul_of_div_add_one_lt {D q X : ℕ} (hD : 0 < D) (h : X / D + 1 < q) : X < D * q := by
  have h1 : X < X / D * D + D := Nat.lt_div_mul_add hD
  have h2 : (X / D + 1) * D ≤ q * D := Nat.mul_le_mul_right D h.le
  nlinarith

/-- `q < ⌊X/D⌋ ⇒ D q + D ≤ X`. -/
theorem mul_add_le_of_lt_div {D q X : ℕ} (h : q < X / D) : D * q + D ≤ X := by
  have h1 : (q + 1) * D ≤ X / D * D := Nat.mul_le_mul_right D h
  have h2 : X / D * D ≤ X := Nat.div_mul_le_self X D
  nlinarith

/-- The window arithmetic: if `c ≤ C`, `s < M`, `D = M - s` and `q` lies outside the three windows, then
`Dq ∈ [c, s - c]` or `Dq - M ∈ [c, s - c]` (written without truncated subtraction). -/
theorem window_mem {M s c C q : ℕ} (hsM : s < M) (hcC : c ≤ C)
    (hlo : C / (M - s) + 1 < q)
    (hwin : q < (s - C) / (M - s) ∨ ((M + C) / (M - s) + 1 < q ∧ q < (s + M - C) / (M - s))) :
    (c ≤ (M - s) * q ∧ (M - s) * q + c ≤ s) ∨
      (M ≤ (M - s) * q ∧ c ≤ (M - s) * q - M ∧ (M - s) * q - M + c ≤ s) := by
  have hD : 0 < M - s := by omega
  have h0 := lt_mul_of_div_add_one_lt hD hlo
  rcases hwin with h | ⟨h1, h2⟩
  · have := mul_add_le_of_lt_div h
    left; omega
  · have := lt_mul_of_div_add_one_lt hD h1
    have := mul_add_le_of_lt_div h2
    right; omega

/-- Soundness of the window shortcut: with an interval `[c, s - c]` of subset sums of the proper divisors of a
deficient `M` (`s = ∑ properDivisors M < M`), every prime `q ∤ M` outside the three windows gives a pseudoperfect `M q`. -/
theorem pseudoperfect_of_window {M q c C : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (hM : 0 < M)
    (hsM : ∑ i ∈ M.properDivisors, i < M) (hI : SymInterval M.properDivisors c) (hcC : c ≤ C)
    (hlo : C / (M - ∑ i ∈ M.properDivisors, i) + 1 < q)
    (hwin : q < (∑ i ∈ M.properDivisors, i - C) / (M - ∑ i ∈ M.properDivisors, i) ∨
      ((M + C) / (M - ∑ i ∈ M.properDivisors, i) + 1 < q ∧
        q < (∑ i ∈ M.properDivisors, i + M - C) / (M - ∑ i ∈ M.properDivisors, i))) :
    (M * q).Pseudoperfect := by
  set s := ∑ i ∈ M.properDivisors, i with hs
  have hk : M - s ≤ M := Nat.sub_le M s
  have hA : ∑ i ∈ M.properDivisors, i = M - (M - s) := by omega
  rcases window_mem hsM hcC hlo hwin with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
  · obtain ⟨B, hB, hBsum⟩ := hI _ h1 h2
    exact pseudoperfect_mul_prime hq hqM hM subset_rfl
      (hB.trans Nat.properDivisors_subset_divisors) hk hA hBsum
  · obtain ⟨B, hB, hBsum⟩ := hI _ h1 h2
    have hMB : M ∉ B := fun h => by
      have := Nat.mem_properDivisors.mp (hB h); omega
    refine pseudoperfect_mul_prime hq hqM hM subset_rfl (B := insert M B) ?_ hk hA ?_
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact Nat.mem_divisors_self _ hM.ne'
      · exact Nat.properDivisors_subset_divisors (hB hx)
    · rw [sum_insert hMB, hBsum]; omega

end Erdos470Research.FamilyWindow
