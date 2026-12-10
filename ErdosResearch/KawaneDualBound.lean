module

public import Mathlib
public import ErdosResearch.PerfectDivisors
public import ErdosResearch.KawaneStability

@[expose] public section

/-!
# Erdős Problem 470: Kawane's Lemma (5) (dual abundancy bounds and sliver pruning), in Lean

See `notes/kawane-v3-review.md` (session 188). Kawane's Lemma (5) tracks, for a box of candidates
`n = ∏ pᵢ^Eᵢ` with `Eᵢ ≥ eᵢ` (finite exponents exact, infinite rays unbounded), the two numbers
`I_lo = ∏ I(pᵢ^eᵢ)` and `I_ub = ∏_fin I(pᵢ^eᵢ) · ∏_inf pᵢ/(pᵢ - 1)`, where `I(n) = σ(n)/n`
(Mathlib's `Nat.abundancyIndex`). The pruning rules are sound because:

* `abundancyIndex_mul`: `I` is multiplicative on coprime factors.
* `abundancyIndex_prime_pow_lt`: `I(p^e) < p/(p-1)` for every prime `p` and every `e`.
* `abundancyIndex_le_prod_primeFactors`, `abundancyIndex_lt_prod_primeFactors`:
  `I(b) ≤ ∏_{p ∣ b} p/(p-1)`, strictly if `b ≠ 1`. Hence `I(a b) < I(a) · ∏_{p ∣ b} p/(p-1)` for coprime
  `a`, `b ≠ 1` (`abundancyIndex_mul_lt_ub`): this is `I(n) < I_ub`.
* `deficient_of_ub_le_two`: "ceiling pruning" `I_ub ≤ 2` ⇒ every `n` of the box is deficient.
* `not_deficient_of_lo`: `I_lo ≥ 2` ⇒ the minimal element is not deficient, so every other element of the box
  is abundant with a non-deficient proper divisor (Mathlib's `abundancyIndex_le_of_dvd` and
  `Nat.abundant_of_dvd_of_not_deficient`), hence not primitive abundant.
* Slivers of the sixth prime: `abundancyIndex_mul_prime_anti` (`q ≤ Q` primes coprime to `m` ⇒ `I(m Q) ≤ I(m q)`),
  so a certified non-deficient `m · P_lo` kills every prime `q ≤ P_lo` (`not_deficient_mul_prime_of_le`), and
  `deficient_mul_prime_pow_of_ge` (`I(m) · Q/(Q-1) ≤ 2`, `Q ≤ q` ⇒ `m q^e` deficient for all `e ≥ 1`) kills every
  `q ≥ Q`, leaving only the finite sliver `(P_lo, P_hi)` for the Pareto/Dickson enumeration (that enumeration is on
  paper only).
* `deficient_mul_prime_pow_of_code`, `not_abundant_mul_prime_of_code`, `eq_of_window`, `eq_ceil_of_window`: the exact
  conditions of their `certify_concrete_base` (cutoff `D q ≥ 2m`, `p_hi = ⌊(σ-1)/D⌋`, single `e₆ ≥ 2` candidate `⌈σ/D⌉`).
* `bridge_filter_eq`, `bridge_iff_code`: their Lemma (2) bridge test is `KawaneStability.Bridge` (`m0 = p^e u`, `p ∤ u`).
-/

namespace Erdos470Research.KawaneDualBound

open Finset
open scoped ArithmeticFunction.sigma

/-- `I(n) = σ(n)/n` in terms of `σ`. -/
theorem abundancyIndex_eq (n : ℕ) : n.abundancyIndex = (σ 1 n : ℚ) / n := by
  rw [Nat.abundancyIndex, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]

/-- The abundancy index is multiplicative on coprime factors. -/
theorem abundancyIndex_mul {a b : ℕ} (h : a.Coprime b) :
    (a * b).abundancyIndex = a.abundancyIndex * b.abundancyIndex := by
  rw [abundancyIndex_eq, abundancyIndex_eq, abundancyIndex_eq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [mul_div_mul_comm]

/-- `(p - 1) σ(p^e) = p^(e+1) - 1`, over `ℚ`. -/
theorem sigma_prime_pow_mul_sub {p e : ℕ} (hp : p.Prime) :
    (σ 1 (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul _ _

/-- `I(p^e) < p/(p-1)`. -/
theorem abundancyIndex_prime_pow_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).abundancyIndex < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have key := sigma_prime_pow_mul_sub (e := e) hp
  rw [abundancyIndex_eq, div_lt_div_iff₀ (by push_cast; exact hpe) (by linarith)]
  push_cast
  rw [key, pow_succ]
  linarith

/-- `I(b) ≤ ∏_{p ∣ b} p/(p-1)`, strictly when `b ≠ 1` (stated as a conjunction for the induction). -/
theorem abundancyIndex_prod_primeFactors_aux (b : ℕ) :
    b ≠ 0 → b.abundancyIndex ≤ ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1) ∧
      (b ≠ 1 → b.abundancyIndex < ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) := by
  induction b using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd rfl h
  | prime_pow p k hp =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Nat.abundancyIndex]
    · rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton]
      have := abundancyIndex_prime_pow_lt hp k
      exact ⟨this.le, fun _ => this⟩
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    obtain ⟨-, ha'⟩ := iha ha0
    obtain ⟨-, hb'⟩ := ihb hb0
    have ha'' := ha' (by omega)
    have hb'' := hb' (by omega)
    have hpos : ∀ c : ℕ, 0 ≤ c.abundancyIndex := fun c => by
      rw [Nat.abundancyIndex]; positivity
    have hlt : (a * b).abundancyIndex < ∏ p ∈ (a * b).primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
      rw [abundancyIndex_mul hab, Nat.Coprime.primeFactors_mul hab,
        prod_union hab.disjoint_primeFactors]
      exact mul_lt_mul'' ha'' hb'' (hpos a) (hpos b)
    exact ⟨hlt.le, fun _ => hlt⟩

theorem abundancyIndex_le_prod_primeFactors {b : ℕ} (hb : b ≠ 0) :
    b.abundancyIndex ≤ ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1) :=
  (abundancyIndex_prod_primeFactors_aux b hb).1

theorem abundancyIndex_lt_prod_primeFactors {b : ℕ} (hb : b ≠ 0) (hb1 : b ≠ 1) :
    b.abundancyIndex < ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1) :=
  (abundancyIndex_prod_primeFactors_aux b hb).2 hb1

/-- `I(a b) ≤ I(a) · ∏_{p ∣ b} p/(p-1)` for coprime `a`, `b` (`I(n) ≤ I_ub`; strict when `a ≠ 0`, `b ≠ 1`). -/
theorem abundancyIndex_mul_le_ub {a b : ℕ} (h : a.Coprime b) (hb : b ≠ 0) :
    (a * b).abundancyIndex ≤ a.abundancyIndex * ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  rw [abundancyIndex_mul h]
  exact mul_le_mul_of_nonneg_left (abundancyIndex_le_prod_primeFactors hb)
    (by rw [Nat.abundancyIndex]; positivity)

theorem abundancyIndex_mul_lt_ub {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) (hb1 : b ≠ 1) :
    (a * b).abundancyIndex < a.abundancyIndex * ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  rw [abundancyIndex_mul h]
  have ha' : 0 < a.abundancyIndex := by
    have hapos : (0 : ℚ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hs : (a : ℚ) ≤ ∑ i ∈ a.divisors, (i : ℚ) :=
      Finset.single_le_sum (f := fun i : ℕ => (i : ℚ)) (fun _ _ => by positivity)
        (Nat.mem_divisors_self a ha)
    rw [Nat.abundancyIndex]
    exact div_pos (hapos.trans_le (by push_cast; exact hs)) hapos
  exact mul_lt_mul_of_pos_left (abundancyIndex_lt_prod_primeFactors hb hb1) ha'

/-- `Deficient n ↔ I(n) < 2` (for `n ≠ 0`). -/
theorem deficient_iff_abundancyIndex_lt_two {n : ℕ} (hn : n ≠ 0) :
    n.Deficient ↔ n.abundancyIndex < 2 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Nat.Deficient, Nat.abundancyIndex, div_lt_iff₀ hn',
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  norm_cast
  omega

/-- Ceiling pruning: `I_ub = I(a) · ∏_{p ∣ b} p/(p-1) ≤ 2` with `b ≠ 1` ⇒ `a b` deficient. Every element of the box
has this shape (`a` = the finite-exponent part, `b` = the ray part, whose prime factors are fixed). -/
theorem deficient_of_ub_le_two {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) (hb1 : b ≠ 1)
    (hub : a.abundancyIndex * ∏ p ∈ b.primeFactors, (p : ℚ) / ((p : ℚ) - 1) ≤ 2) :
    (a * b).Deficient :=
  (deficient_iff_abundancyIndex_lt_two (Nat.mul_ne_zero ha hb)).mpr
    ((abundancyIndex_mul_lt_ub h ha hb hb1).trans_le hub)

/-- Abundance pruning: if the minimal element `m` (`I_lo = I(m)`) has `I(m) ≥ 2`, it is not deficient, and every other
element of the box (a proper multiple of `m`) is abundant with a non-deficient proper divisor. -/
theorem not_deficient_of_lo {m : ℕ} (hm : m ≠ 0) (hlo : 2 ≤ m.abundancyIndex) : ¬ m.Deficient := by
  rw [deficient_iff_abundancyIndex_lt_two hm]
  exact not_lt.mpr hlo

theorem abundant_of_lo {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hne : m ≠ n)
    (hlo : 2 ≤ m.abundancyIndex) : n.Abundant :=
  have hm : m ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hd)
  Nat.abundant_of_dvd_of_not_deficient (not_deficient_of_lo hm hlo) hd hne hn

/-- `q ≤ Q` primes ⇒ `I(Q) ≤ I(q)`. -/
theorem abundancyIndex_prime_anti {q Q : ℕ} (hq : q.Prime) (hQ : Q.Prime) (hle : q ≤ Q) :
    Q.abundancyIndex ≤ q.abundancyIndex := by
  rw [Nat.abundancyIndex, Nat.abundancyIndex, hq.sum_divisors, hQ.sum_divisors]
  have h1 : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have h2 : (0 : ℚ) < Q := by exact_mod_cast hQ.pos
  have h3 : (q : ℚ) ≤ Q := by exact_mod_cast hle
  rw [div_le_div_iff₀ h2 h1]
  push_cast
  nlinarith

/-- Sliver lower end: `q ≤ Q` primes not dividing `m` ⇒ `I(m Q) ≤ I(m q)`. -/
theorem abundancyIndex_mul_prime_anti {m q Q : ℕ} (hq : q.Prime) (hQ : Q.Prime) (hle : q ≤ Q)
    (hqm : ¬ q ∣ m) (hQm : ¬ Q ∣ m) :
    (m * Q).abundancyIndex ≤ (m * q).abundancyIndex := by
  rw [abundancyIndex_mul ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ).mpr hQm))),
    abundancyIndex_mul ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm)))]
  exact mul_le_mul_of_nonneg_left (abundancyIndex_prime_anti hq hQ hle)
    (by rw [Nat.abundancyIndex]; positivity)

/-- "Certifying concrete `m_lo p₆` kills `p₆ ≤ P_lo` forever": if `m · P` is not deficient then neither is `m · q`
for any prime `q ≤ P` with `q ∤ m`; so every proper multiple of `m q` is abundant and not primitive. -/
theorem not_deficient_mul_prime_of_le {m q P : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hP : P.Prime) (hle : q ≤ P)
    (hqm : ¬ q ∣ m) (hPm : ¬ P ∣ m) (hcert : ¬ (m * P).Deficient) : ¬ (m * q).Deficient := by
  rw [deficient_iff_abundancyIndex_lt_two (Nat.mul_ne_zero hm hP.ne_zero), not_lt] at hcert
  rw [deficient_iff_abundancyIndex_lt_two (Nat.mul_ne_zero hm hq.ne_zero), not_lt]
  exact hcert.trans (abundancyIndex_mul_prime_anti hq hP hle hqm hPm)

/-- `Q ≤ q` ⇒ `q/(q-1) ≤ Q/(Q-1)` (for `Q ≥ 2`). -/
theorem ratio_anti {q Q : ℕ} (hQ : 2 ≤ Q) (hle : Q ≤ q) :
    (q : ℚ) / ((q : ℚ) - 1) ≤ (Q : ℚ) / ((Q : ℚ) - 1) := by
  have h1 : (2 : ℚ) ≤ Q := by exact_mod_cast hQ
  have h2 : (Q : ℚ) ≤ q := by exact_mod_cast hle
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Sliver upper end: if `I(m) · Q/(Q-1) ≤ 2` then `m q^e` is deficient for every prime `q ≥ Q` with `q ∤ m` and
every `e ≥ 1`. -/
theorem deficient_mul_prime_pow_of_ge {m q Q e : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hQ : 2 ≤ Q) (hle : Q ≤ q)
    (hqm : ¬ q ∣ m) (he : e ≠ 0)
    (hub : m.abundancyIndex * ((Q : ℚ) / ((Q : ℚ) - 1)) ≤ 2) :
    (m * q ^ e).Deficient := by
  have hcop : m.Coprime (q ^ e) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm))
  have hq1 : q ^ e ≠ 1 := by
    intro h
    have := (Nat.pow_eq_one.mp h)
    rcases this with h' | h'
    · exact hq.one_lt.ne' h'
    · exact he h'
  refine deficient_of_ub_le_two hcop hm (pow_ne_zero _ hq.ne_zero) hq1 ?_
  rw [Nat.primeFactors_prime_pow he hq, prod_singleton]
  refine le_trans ?_ hub
  exact mul_le_mul_of_nonneg_left (ratio_anti hQ hle) (by rw [Nat.abundancyIndex]; positivity)

/-! ### Link to `certify_concrete_base` (their C++, l.744–860)

With `σ = σ(m)` and `D = 2m - σ` (`m` deficient): line 748 returns when `D · q_min ≥ 2m` (`deficient_mul_prime_pow_of_code`);
`p_hi = ⌊(σ - 1)/D⌋` bounds the `e₆ = 1` loop (`not_abundant_mul_prime_of_code`: `σ ≤ q D` ⇒ `m q` is not abundant); and for
`e₆ ≥ 2` only `p2u = ⌈σ/D⌉` is tried: for `q ≤ p_hi`, `m q` is abundant, so `m q^e` (`e ≥ 2`) has an abundant proper divisor,
and for `q > p_hi` the only prime with `m q^e` possibly abundant satisfies `σ ≤ q D < 2m = σ + D`, an interval of length `D`,
so that `q` is unique (`eq_of_window`) and equals `⌈σ/D⌉` (`eq_ceil_of_window`).
-/

/-- Line 748: `2m ≤ q (2m - σ(m))` with `q ≥ Q` prime, `q ∤ m` ⇒ `m q^e` deficient for every `e ≥ 1`. -/
theorem deficient_mul_prime_pow_of_code {m q e : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hqm : ¬ q ∣ m) (he : e ≠ 0)
    (hdef : σ 1 m < 2 * m) (hcode : 2 * m ≤ q * (2 * m - σ 1 m)) :
    (m * q ^ e).Deficient := by
  refine deficient_mul_prime_pow_of_ge hm hq (hq.two_le) le_rfl hqm he ?_
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have hc : (2 * m : ℚ) ≤ q * (2 * m - σ 1 m) := by
    have : ((2 * m : ℕ) : ℚ) ≤ ((q * (2 * m - σ 1 m) : ℕ) : ℚ) := by exact_mod_cast hcode
    push_cast [Nat.cast_sub hdef.le] at this
    linarith
  rw [abundancyIndex_eq, div_mul_div_comm, div_le_iff₀ (by nlinarith)]
  nlinarith

/-- `p_hi`: `σ(m) ≤ q (2m - σ(m))` ⇒ `m q` is not abundant (for a prime `q ∤ m`). -/
theorem not_abundant_mul_prime_of_code {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hdef : σ 1 m < 2 * m) (hcode : σ 1 m ≤ q * (2 * m - σ 1 m)) : ¬ (m * q).Abundant := by
  have hcop : m.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm)
  have hmq : m * q ≠ 0 := Nat.mul_ne_zero hm hq.ne_zero
  rw [Nat.abundant_iff_two_lt_abundancyIndex, not_lt, abundancyIndex_mul hcop,
    abundancyIndex_eq, Nat.abundancyIndex, hq.sum_divisors]
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hc : (σ 1 m : ℚ) ≤ q * (2 * m - σ 1 m) := by
    have : ((σ 1 m : ℕ) : ℚ) ≤ ((q * (2 * m - σ 1 m) : ℕ) : ℚ) := by exact_mod_cast hcode
    push_cast [Nat.cast_sub hdef.le] at this
    linarith
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- The window `σ ≤ q D < σ + D` contains at most one `q`. -/
theorem eq_of_window {s D q q' : ℕ} (h1 : s ≤ q * D) (h2 : q * D < s + D) (h1' : s ≤ q' * D)
    (h2' : q' * D < s + D) : q = q' := by
  rcases lt_trichotomy q q' with h | h | h
  · have : (q + 1) * D ≤ q' * D := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at this
    omega
  · exact h
  · have : (q' + 1) * D ≤ q * D := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at this
    omega

/-- …and that `q` is `p2u = ⌈s/D⌉` (written `s / D` if `D ∣ s`, else `s / D + 1`, as in the code). -/
theorem eq_ceil_of_window {s D q : ℕ} (hD : 0 < D) (h1 : s ≤ q * D) (h2 : q * D < s + D) :
    q = if s % D = 0 then s / D else s / D + 1 := by
  have hdm := Nat.div_add_mod s D
  have hlt := Nat.mod_lt s hD
  split_ifs with hr
  · refine eq_of_window h1 h2 ?_ ?_ <;> nlinarith
  · refine eq_of_window h1 h2 ?_ ?_
    · rw [Nat.add_mul, one_mul]; nlinarith
    · rw [Nat.add_mul, one_mul]; have : 0 < s % D := Nat.pos_of_ne_zero hr; nlinarith

/-! ### Their bridge test is our `KawaneStability.Bridge`

For `m0 = p^e u` with `p ∤ u`, the proper divisors of `p m0` below `m0` are the proper divisors of `m0` plus the `p^(e+1) d'`
with `d' ∣ u`, `p d' < u`. So `Bridge A p m0` (`m0 + 2A ≤ ∑_{w ∣ p m0, w < m0} w + 1`) is their test
`p · ∑_{d' ∣ u, d' < u/p} p^e d' ≥ D(m0) + 2A − 1` with `D(m0) = m0 − s(m0)`, written without subtraction. -/

theorem bridge_filter_eq {p e u : ℕ} (hp : p.Prime) (hu : 0 < u) :
    (p * (p ^ e * u)).properDivisors.filter (· < p ^ e * u) =
      (p ^ e * u).properDivisors ∪ (u.divisors.filter (fun d => p * d < u)).image (fun d => p ^ (e + 1) * d) := by
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  have hN : 0 < p ^ e * u := Nat.mul_pos hpe hu
  ext w
  simp only [mem_filter, Nat.mem_properDivisors, mem_union, mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hw, -⟩, hlt⟩
    by_cases hwN : w ∣ p ^ e * u
    · exact Or.inl ⟨hwN, hlt⟩
    · right
      obtain ⟨y, rfl, hy⟩ := KawaneStability.eq_mul_of_dvd_mul_not_dvd hp hw hwN
      obtain ⟨y1, y2, hy1, hy2, rfl⟩ := Nat.dvd_mul.mp hy
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy1
      have hae : a = e := by
        by_contra hne
        apply hwN
        have : a + 1 ≤ e := by omega
        calc p * (p ^ a * y2) = p ^ (a + 1) * y2 := by ring
          _ ∣ p ^ e * u := Nat.mul_dvd_mul (Nat.pow_dvd_pow p this) hy2
      subst hae
      refine ⟨y2, ⟨⟨hy2, hu.ne'⟩, ?_⟩, by ring⟩
      have : p ^ a * (p * y2) < p ^ a * u := by
        calc p ^ a * (p * y2) = p * (p ^ a * y2) := by ring
          _ < p ^ a * u := hlt
      exact Nat.lt_of_mul_lt_mul_left this
  · rintro (⟨hwN, hlt⟩ | ⟨d, ⟨⟨hd, -⟩, hdlt⟩, rfl⟩)
    · refine ⟨⟨Dvd.dvd.mul_left hwN p, ?_⟩, hlt⟩
      have := hp.two_le
      nlinarith
    · have hlt : p ^ (e + 1) * d < p ^ e * u := by
        calc p ^ (e + 1) * d = p ^ e * (p * d) := by ring
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_left hdlt hpe
      refine ⟨⟨?_, ?_⟩, hlt⟩
      · calc p ^ (e + 1) * d = p ^ e * p * d := by ring
          _ ∣ p * (p ^ e * u) := by
            rw [show p * (p ^ e * u) = p ^ e * p * u by ring]
            exact Nat.mul_dvd_mul_left _ hd
      · have := hp.two_le
        nlinarith

/-- `Bridge A p (p^e u)` ⇔ their bridge test (in additive form). -/
theorem bridge_iff_code {A p e u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : 0 < u) :
    KawaneStability.Bridge A p (p ^ e * u) ↔
      p ^ e * u + 2 * A ≤ ∑ w ∈ (p ^ e * u).properDivisors, w +
        p * ∑ d ∈ u.divisors.filter (fun d => p * d < u), p ^ e * d + 1 := by
  unfold KawaneStability.Bridge
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  rw [bridge_filter_eq hp hu, sum_union, sum_image, mul_sum]
  · simp only [pow_succ]
    rw [show (∑ x ∈ u.divisors.filter (fun d => p * d < u), p ^ e * p * x) =
        ∑ x ∈ u.divisors.filter (fun d => p * d < u), p * (p ^ e * x) from
      sum_congr rfl fun x _ => by ring]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  · rw [disjoint_left]
    intro w hw hw'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hw'
    have hdvd := (Nat.mem_properDivisors.mp hw).1
    have : p ^ (e + 1) ∣ p ^ e * u := (Dvd.intro d rfl).trans hdvd
    rw [pow_succ] at this
    exact hpu (Nat.dvd_of_mul_dvd_mul_left hpe this)

end Erdos470Research.KawaneDualBound
