module

public import Mathlib
public import ErdosResearch.KawaneStability

@[expose] public section

/-!
# Erdős Problem 470: Kawane's stability for several rays at once, in Lean

See `notes/kawane-v3-review.md` (sessions 187 and 210) and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3),
Lemma 2 ("simultaneously for all `E_i ≥ e_i`").

`KawaneStability.lean` proves Lemma 2 for one ray: a verified core of `N = p^e u` persists along `p^k N`. With several
rays, the paper applies it one prime at a time. That needs the bridge and `HighPow` of the *other* ray primes to
persist when a different prime is raised. This file proves exactly that:

* `bridge_mul_any`: `Bridge A q N → Bridge A q (r N)` for every prime `r` (`r = q` is `KawaneStability.bridge_mul`).
* `highPow_mul_any`: `HighPow K q N → HighPow K q (r N)` for every prime `r`.
* `inv_mul`: the invariant (small core, `Dense`, and `Bridge` + `HighPow` for every ray prime) passes from `X` to `r X`
  for every ray prime `r`.
* `symInterval_rays`: if the base `X` has a verified core with a bridge and `K ≤ q^(e_q)` for every ray prime `q`, then
  for every finite product `R` of ray primes (any exponents, all rays at once), the subset sums of the proper divisors
  of `R · X` cover `[A, s(R X) − A]`.
* `highPow_of_pow'`: `HighPow` at the base from `X = q^e u`, `K ≤ q^e` (a restatement of `KawaneStability.highPow_of_pow`).

This proves the multi-ray step from its stated hypotheses, not their C++ code.
-/

namespace Erdos470Research.KawaneMultiRay

open Finset Erdos470Research.SymChain Erdos470Research.KawaneStability

/-- The bridge of `q` persists when any prime `r` is multiplied in. -/
theorem bridge_mul_any {A q r N : ℕ} (hq : 0 < q) (hr : r.Prime) (hA : 1 ≤ A) (hN : 0 < N)
    (hB : Bridge A q N) : Bridge A q (r * N) := by
  unfold Bridge at *
  have hmul : q * (r * N) = r * (q * N) := by ring
  rw [hmul]
  exact scale_arith hr.two_le hA hB (sum_filter_mul_ge hr.two_le (by positivity) hN)

/-- `HighPow K q` persists when any prime `r` is multiplied in. -/
theorem highPow_mul_any {K q r N : ℕ} (hr : r.Prime) (hH : HighPow K q N) : HighPow K q (r * N) := by
  intro y hy hqy
  by_cases hyN : y ∣ N
  · exact hH y hyN (fun h => hqy (h.trans (Dvd.intro_left r rfl)))
  · obtain ⟨z, rfl, hzN⟩ := eq_mul_of_dvd_mul_not_dvd hr hy hyN
    have hqz : ¬ q * z ∣ N := fun h => hqy (by
      have : q * (r * z) = r * (q * z) := by ring
      rw [this]; exact Nat.mul_dvd_mul_left r h)
    have := hH z hzN hqz
    have : z ≤ r * z := Nat.le_mul_of_pos_left z hr.pos
    omega

/-- `HighPow` at the base: `X = q^e u` with `K ≤ q^e`. -/
theorem highPow_of_pow' {K q e u : ℕ} (hq : q.Prime) (hu : 0 < u) (hK : K ≤ q ^ e) : HighPow K q (q ^ e * u) :=
  highPow_of_pow hq hu hK

/-- The invariant carried along the rays. -/
def Inv (K A : ℕ) (Q : Finset ℕ) (X : ℕ) : Prop :=
  0 < X ∧ K ≤ X ∧ SymInterval (X.properDivisors.filter (· < K)) A ∧ Dense K A X ∧
    ∀ q ∈ Q, Bridge A q X ∧ HighPow K q X

/-- One step: multiplying by a ray prime keeps the invariant. -/
theorem inv_mul {K A : ℕ} {Q : Finset ℕ} {X r : ℕ} (hQ : ∀ q ∈ Q, q.Prime) (hA : 1 ≤ A) (hr : r ∈ Q)
    (h : Inv K A Q X) : Inv K A Q (r * X) := by
  obtain ⟨hX, hKX, hcore, hD, hBH⟩ := h
  have hrp := hQ r hr
  obtain ⟨hBr, hHr⟩ := hBH r hr
  refine ⟨by have := hrp.pos; positivity, le_trans hKX (Nat.le_mul_of_pos_left X hrp.pos), ?_,
    dense_mul hrp hA hX hD hBr hHr, fun q hq => ⟨bridge_mul_any (hQ q hq).pos hrp hA hX (hBH q hq).1,
    highPow_mul_any hrp (hBH q hq).2⟩⟩
  have := filter_lt_pow_mul hrp hHr hKX 1
  rw [pow_one] at this
  rw [this]
  exact hcore

/-- **Lemma 2 for several rays at once.** From a verified core at the base `X` (small-divisor interval, `Dense`, and for
every ray prime `q` a bridge and `HighPow`, e.g. from `X = q^(e_q) u_q` with `K ≤ q^(e_q)`), the interval `[A, s − A]` of
subset sums of the proper divisors holds for `R · X`, for every product `R` of ray primes (any exponents). -/
theorem symInterval_rays {K A : ℕ} {Q : Finset ℕ} {X : ℕ} (hQ : ∀ q ∈ Q, q.Prime) (hA : 1 ≤ A) (hX : 0 < X)
    (hKX : K ≤ X) (hcore : SymInterval (X.properDivisors.filter (· < K)) A) (hD : Dense K A X)
    (hBH : ∀ q ∈ Q, Bridge A q X ∧ HighPow K q X) :
    ∀ l : List ℕ, (∀ r ∈ l, r ∈ Q) → SymInterval (l.prod * X).properDivisors A := by
  have hinv : ∀ l : List ℕ, (∀ r ∈ l, r ∈ Q) → Inv K A Q (l.prod * X) := by
    intro l
    induction l with
    | nil => intro _; rw [List.prod_nil, one_mul]; exact ⟨hX, hKX, hcore, hD, hBH⟩
    | cons r l ih =>
      intro hl
      have := inv_mul hQ hA (hl r List.mem_cons_self) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
      rwa [List.prod_cons, mul_assoc]
  intro l hl
  obtain ⟨-, -, hc, hd, -⟩ := hinv l hl
  exact symInterval_of_dense hc hd

end Erdos470Research.KawaneMultiRay
