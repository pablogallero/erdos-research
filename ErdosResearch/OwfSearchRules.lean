module

public import Mathlib
public import ErdosResearch.OddWeird
public import ErdosResearch.OddWeirdCoprimeThree

@[expose] public section

/-!
# Erdős #470, ω = 6 search: the deficiency closing rule and the primality test

Reference: <https://www.erdosproblems.com/470>. See `notes/erdos-470.md` (session 211) and
`paper/omega6-verification.md` §3.

Two soundness steps of our search (`scripts/odd_weird_family.py`, line-by-line port
`scripts/odd_weird_family.c`) that the verification note had only argued in prose.

**Part 1: closing rule (1), "deficient by the stride-2 bound".** A node of the search is a prefix of
exact prime powers (product `X`) and *region* primes `G` (exponent bounded below only; their part of
`n` is `Y`), plus `j` primes still to choose, all `≥ q0`. The code keeps the bound
`U = σ(X)/X · ∏_{p ∈ G} p/(p - 1)` and closes the node when
`U · ∏_{i<j} (q0 + 2i)/(q0 + 2i - 1) < 2` (`search1`: the `j == 0` exit and the exit of the loop over
the next prime `q`; `family`: both deficiency exits of the star loop, with `j = 0` and `j = 1`).
`deficient_of_stride_bound` proves that every completion `X · Y · R` is then deficient.
The key step is `prod_f_le_B`: for `j` odd primes `≥ q0`, `∏ p/(p - 1) ≤ ∏_{i<j} (q0 + 2i)/(q0 + 2i - 1)`,
because the `i`-th smallest of them is at least `q0 + 2i`.

**Part 2: the primality test never rejects a prime.** The loop over the next prime steps over every
odd `q` and refines only those with `isprime(q)`. A composite accepted as prime only adds work, so
soundness needs only: `isprime(q)` holds for every prime `q`. `isprimeModel` is the code's test:
a sieve table below `2^24`, then trial division by the odd primes up to 37, then Miller–Rabin with
the 12 prime bases up to 37. `twoSplit` and `sqLoop` follow the code's two loops literally; the modular
power is modelled by its value `a ^ d % n`. The sieve enters only through what its loop ever clears
(`SV[0]`, `SV[1]` and the multiples `i * (i + t)` with `i ≥ 2`), the hypothesis `hsv`.
`isprimeModel_of_prime` proves the test accepts every prime.
-/

namespace Erdos470Research.OwfRules

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

local notation "f" => Erdos470Research.CoprimeThree.f

/-! ## Part 1: the stride-2 deficiency bound -/

/-- The search's bound `∏_{i<j} (q0 + 2i)/(q0 + 2i - 1)`. -/
noncomputable def B (q0 j : ℕ) : ℚ := ∏ i ∈ range j, ((q0 : ℚ) + 2 * i) / ((q0 : ℚ) + 2 * i - 1)

lemma B_zero (q0 : ℕ) : B q0 0 = 1 := by simp [B]

lemma B_succ (q0 j : ℕ) : B q0 (j + 1) = f q0 * B (q0 + 2) j := by
  unfold B Erdos470Research.CoprimeThree.f
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun i _ => ?_
    push_cast
    ring_nf

lemma B_one (q0 : ℕ) : B q0 1 = f q0 := by
  rw [B_succ, B_zero, mul_one]

lemma B_nonneg {q0 : ℕ} (hq0 : 2 ≤ q0) (j : ℕ) : 0 ≤ B q0 j := by
  unfold B
  refine prod_nonneg fun i _ => ?_
  have h : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0
  have hi : (0 : ℚ) ≤ i := by positivity
  exact div_nonneg (by linarith) (by linarith)

/-- `p/(p - 1)` decreases. -/
lemma f_anti {q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) : f p ≤ f q := by
  unfold Erdos470Research.CoprimeThree.f
  have h1 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have h2 : (q : ℚ) ≤ p := by exact_mod_cast hqp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma one_le_f {p : ℕ} (hp : 2 ≤ p) : 1 ≤ f p := by
  unfold Erdos470Research.CoprimeThree.f
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- `j` odd primes, all at least `q0 ≥ 2`: `∏ p/(p - 1) ≤ ∏_{i<j} (q0 + 2i)/(q0 + 2i - 1)`. -/
theorem prod_f_le_B : ∀ (j q0 : ℕ) (s : Finset ℕ), 2 ≤ q0 → s.card = j →
    (∀ p ∈ s, p.Prime ∧ Odd p ∧ q0 ≤ p) → ∏ p ∈ s, f p ≤ B q0 j
  | 0, q0, s, _, hc, _ => by
      rw [card_eq_zero] at hc
      subst hc
      simp [B]
  | j + 1, q0, s, hq0, hc, hs => by
      have hne : s.Nonempty := by rw [← card_pos, hc]; omega
      have hp : s.min' hne ∈ s := min'_mem s hne
      obtain ⟨_, hpo, hpq⟩ := hs _ hp
      have hrest : ∀ r ∈ s.erase (s.min' hne), r.Prime ∧ Odd r ∧ q0 + 2 ≤ r := by
        intro r hr
        obtain ⟨hrp, hrs⟩ := mem_erase.mp hr
        obtain ⟨h1, h2, _⟩ := hs r hrs
        refine ⟨h1, h2, ?_⟩
        have hle : s.min' hne ≤ r := min'_le s r hrs
        have hlt : s.min' hne < r := lt_of_le_of_ne hle (Ne.symm hrp)
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb⟩ := h2
        omega
      have hcard : (s.erase (s.min' hne)).card = j := by
        rw [card_erase_of_mem hp, hc]; rfl
      have ih := prod_f_le_B j (q0 + 2) (s.erase (s.min' hne)) (by omega) hcard hrest
      rw [← mul_prod_erase s _ hp, B_succ]
      have hfp : f (s.min' hne) ≤ f q0 := f_anti hq0 hpq
      have hfp0 : 0 ≤ f (s.min' hne) := le_trans zero_le_one (one_le_f (by omega))
      calc f (s.min' hne) * ∏ p ∈ s.erase (s.min' hne), f p
          ≤ f (s.min' hne) * B (q0 + 2) j := mul_le_mul_of_nonneg_left ih hfp0
        _ ≤ f q0 * B (q0 + 2) j := mul_le_mul_of_nonneg_right hfp (B_nonneg (by omega) j)

/-- The abundancy index is at most `∏_{p ∣ n} p/(p - 1)`, in `ℚ`. -/
theorem sigma_le_mul_prod_f (n : ℕ) : (σ 1 n : ℚ) ≤ n * ∏ p ∈ n.primeFactors, f p := by
  have h1 := sigma_mul_prod_sub_one_le n
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℚ) < (p : ℚ) - 1 := fun p hp => by
    have : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hD : (0 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := prod_pos hpos
  have h1q : (σ 1 n : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) ≤
      (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) := by
    have := (Nat.cast_le (α := ℚ)).mpr h1
    push_cast at this
    convert this using 2
    refine prod_congr rfl fun p hp => ?_
    have : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub this, Nat.cast_one]
  have hfprod : ∏ p ∈ n.primeFactors, f p =
      (∏ p ∈ n.primeFactors, (p : ℚ)) / ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    simp only [Erdos470Research.CoprimeThree.f]; rw [prod_div_distrib]
  rw [hfprod, mul_div_assoc', le_div_iff₀ hD]
  exact h1q

/-- **Closing rule (1) of the search.** `X` is the exact part of the prefix, `Y` the part over the
region primes `G`, and `R` the part over the `j` primes still to choose (odd, all `≥ q0`). If
`σ(X)/X · ∏_{p ∈ G} p/(p - 1) · ∏_{i<j} (q0 + 2i)/(q0 + 2i - 1) < 2`, then `X · Y · R` is deficient. -/
theorem deficient_of_stride_bound {X Y R q0 j : ℕ} {G : Finset ℕ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hR : R ≠ 0) (hXY : X.Coprime Y) (hXYR : (X * Y).Coprime R)
    (hG : Y.primeFactors = G) (hq0 : 2 ≤ q0)
    (hRp : ∀ p ∈ R.primeFactors, Odd p ∧ q0 ≤ p) (hj : R.primeFactors.card = j)
    (hbound : (σ 1 X : ℚ) / X * (∏ p ∈ G, f p) * B q0 j < 2) :
    (X * Y * R).Deficient := by
  have hmul : σ 1 (X * Y * R) = σ 1 X * σ 1 Y * σ 1 R := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hXYR,
      isMultiplicative_sigma.map_mul_of_coprime hXY]
  have hXq : (0 : ℚ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hYq : (0 : ℚ) < Y := by exact_mod_cast Nat.pos_of_ne_zero hY
  have hRq : (0 : ℚ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  -- the region part
  have hGp : ∀ p ∈ G, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hG ▸ hp)
  have hYb : (σ 1 Y : ℚ) ≤ Y * ∏ p ∈ G, f p := by
    rw [← hG]; exact sigma_le_mul_prod_f Y
  -- the primes still to choose
  have hRb : (σ 1 R : ℚ) ≤ R * B q0 j := by
    refine (sigma_le_mul_prod_f R).trans (mul_le_mul_of_nonneg_left ?_ hRq.le)
    exact prod_f_le_B j q0 R.primeFactors hq0 hj fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, (hRp p hp).1, (hRp p hp).2⟩
  have hGnn : 0 ≤ ∏ p ∈ G, f p := prod_nonneg fun p hp => le_trans zero_le_one (one_le_f (hGp p hp).two_le)
  have hσX : (σ 1 X : ℚ) = X * ((σ 1 X : ℚ) / X) := by field_simp
  have hσXnn : (0 : ℚ) ≤ σ 1 X := by positivity
  have hσYnn : (0 : ℚ) ≤ σ 1 Y := by positivity
  have hlt : (σ 1 (X * Y * R) : ℚ) < 2 * (X * Y * R : ℕ) := by
    rw [hmul]
    push_cast
    calc (σ 1 X : ℚ) * σ 1 Y * σ 1 R ≤ σ 1 X * σ 1 Y * (R * B q0 j) :=
          mul_le_mul_of_nonneg_left hRb (mul_nonneg hσXnn hσYnn)
      _ ≤ σ 1 X * (Y * ∏ p ∈ G, f p) * (R * B q0 j) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hRq.le (B_nonneg hq0 j))
          exact mul_le_mul_of_nonneg_left hYb hσXnn
      _ = (X * Y * R) * ((σ 1 X : ℚ) / X * (∏ p ∈ G, f p) * B q0 j) := by
          rw [hσX]; field_simp
      _ < (X * Y * R) * 2 := mul_lt_mul_of_pos_left hbound (by positivity)
      _ = 2 * (X * Y * R) := by ring
  have hσn : σ 1 (X * Y * R) < 2 * (X * Y * R) := by exact_mod_cast hlt
  have hsum : σ 1 (X * Y * R) = ∑ i ∈ (X * Y * R).properDivisors, i + X * Y * R := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

/-- The `j = 0` exits (`search1` with no prime left; star loop: `M q^e` with `U σ(q^e)/q^e < 2`). -/
theorem deficient_of_bound_zero {X Y : ℕ} {G : Finset ℕ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : X.Coprime Y) (hG : Y.primeFactors = G)
    (hbound : (σ 1 X : ℚ) / X * (∏ p ∈ G, f p) < 2) : (X * Y).Deficient := by
  have := deficient_of_stride_bound (R := 1) (q0 := 2) (j := 0) hX hY one_ne_zero hXY
    (Nat.coprime_one_right _) hG le_rfl (by simp) (by simp) (by rwa [B_zero, mul_one])
  simpa using this

/-- The end of the star loop: once `U · q/(q - 1) < 2`, every completion by an odd prime `r ≥ q`, with
any exponent, is deficient. -/
theorem deficient_of_bound_one {X Y q r e : ℕ} {G : Finset ℕ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : X.Coprime Y) (hXYr : (X * Y).Coprime (r ^ e)) (hG : Y.primeFactors = G)
    (hq : 2 ≤ q) (hr : r.Prime) (hro : Odd r) (hqr : q ≤ r) (he : 1 ≤ e)
    (hbound : (σ 1 X : ℚ) / X * (∏ p ∈ G, f p) * f q < 2) : (X * Y * r ^ e).Deficient := by
  have hpf : (r ^ e).primeFactors = {r} := Nat.primeFactors_prime_pow (by omega) hr
  refine deficient_of_stride_bound (j := 1) hX hY (pow_ne_zero _ hr.ne_zero) hXY hXYr hG hq
    ?_ (by rw [hpf]; rfl) (by rwa [B_one])
  intro p hp
  rw [hpf, mem_singleton] at hp
  subst hp
  exact ⟨hro, hqr⟩

/-! ## Part 2: the primality test accepts every prime -/

/-- `d = n - 1` split as `d' · 2^s` by the code's loop `while d % 2 == 0: d //= 2; s += 1`. -/
def twoSplit (d : ℕ) : ℕ × ℕ :=
  if d ≠ 0 ∧ d % 2 = 0 then ((twoSplit (d / 2)).1, (twoSplit (d / 2)).2 + 1) else (d, 0)
termination_by d
decreasing_by omega

theorem twoSplit_spec (d : ℕ) : (twoSplit d).1 * 2 ^ (twoSplit d).2 = d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rw [twoSplit]
    split_ifs with h
    · have := ih (d / 2) (by omega)
      rw [pow_succ, ← mul_assoc, this]
      omega
    · simp

/-- The inner loop `for _ in range(k): x = x*x % n; if x == n-1: break` (`true`: found `n - 1`). -/
def sqLoop (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, k + 1 => (x * x % n == n - 1) || sqLoop n (x * x % n) k

/-- One Miller–Rabin round with base `a`: `x = a^d mod n`; pass if `x ∈ {1, n-1}`, or if one of the
next `s - 1` squarings gives `n - 1`. -/
def mrRound (n a : ℕ) : Bool :=
  (a ^ (twoSplit (n - 1)).1 % n == 1) || (a ^ (twoSplit (n - 1)).1 % n == n - 1) ||
    sqLoop n (a ^ (twoSplit (n - 1)).1 % n) ((twoSplit (n - 1)).2 - 1)

/-- Trial-division primes and Miller–Rabin bases of the code. -/
def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
def bases : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- The code's `isprime`, with the sieve table `sv` below `2^24`. -/
def isprimeModel (sv : ℕ → Bool) (n : ℕ) : Bool :=
  if n < 2 ^ 24 then sv n
  else
    match smallPrimes.find? (fun p => n % p == 0) with
    | some p => n == p
    | none => bases.all (fun a => mrRound n a)

lemma sq_step (n a d t : ℕ) :
    (a ^ (d * 2 ^ t) % n) * (a ^ (d * 2 ^ t) % n) % n = a ^ (d * 2 ^ (t + 1)) % n := by
  rw [← Nat.mul_mod, ← pow_add]
  congr 2
  rw [pow_succ]
  ring

lemma sqLoop_true {n a d : ℕ} : ∀ (k t i : ℕ), 1 ≤ i → i ≤ k →
    a ^ (d * 2 ^ (t + i)) % n = n - 1 → sqLoop n (a ^ (d * 2 ^ t) % n) k = true
  | 0, _, _, h1, hk, _ => by omega
  | k + 1, t, i, h1, hk, hx => by
      simp only [sqLoop, sq_step, Bool.or_eq_true, beq_iff_eq]
      rcases Nat.lt_or_ge i 2 with hi | hi
      · left
        have : i = 1 := by omega
        subst this
        exact hx
      · right
        exact sqLoop_true k (t + 1) (i - 1) (by omega) (by omega)
          (by rw [show t + 1 + (i - 1) = t + i by omega]; exact hx)

lemma natCast_sub_one_eq_neg_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rw [Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma mod_eq_iff_zmod {n x m : ℕ} (hm : m < n) : x % n = m ↔ (x : ZMod n) = (m : ZMod n) := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm]

/-- A prime `n` passes the Miller–Rabin round for every base `a` it does not divide. -/
theorem mrRound_of_prime {n a : ℕ} (hn : n.Prime) (ha : ¬ n ∣ a) : mrRound n a = true := by
  have := Fact.mk hn
  have hn2 := hn.two_le
  set d := (twoSplit (n - 1)).1 with hd
  set s := (twoSplit (n - 1)).2 with hs
  have hds : d * 2 ^ s = n - 1 := twoSplit_spec (n - 1)
  have ha0 : (a : ZMod n) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  -- `y k = a^(d·2^k)` in `ZMod n`
  have hcast : ∀ k : ℕ, (((a ^ (d * 2 ^ k) : ℕ)) : ZMod n) = (a : ZMod n) ^ (d * 2 ^ k) := by
    intro k; push_cast; rfl
  have hys : (a : ZMod n) ^ (d * 2 ^ s) = 1 := by
    rw [hds]; exact ZMod.pow_card_sub_one_eq_one ha0
  have hone : ∀ k, a ^ (d * 2 ^ k) % n = 1 ↔ (a : ZMod n) ^ (d * 2 ^ k) = 1 := by
    intro k
    rw [mod_eq_iff_zmod (by omega), hcast, Nat.cast_one]
  have hneg : ∀ k, a ^ (d * 2 ^ k) % n = n - 1 ↔ (a : ZMod n) ^ (d * 2 ^ k) = -1 := by
    intro k
    rw [mod_eq_iff_zmod (by omega), hcast, natCast_sub_one_eq_neg_one (by omega)]
  unfold mrRound
  rw [← hd, ← hs]
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases h0 : (a : ZMod n) ^ (d * 2 ^ 0) = 1
  · left; left
    have := (hone 0).mpr h0
    simpa using this
  by_cases h0' : (a : ZMod n) ^ (d * 2 ^ 0) = -1
  · left; right
    have := (hneg 0).mpr h0'
    simpa using this
  right
  -- the least `m` with `y m = 1`
  have hex : ∃ m, (a : ZMod n) ^ (d * 2 ^ m) = 1 := ⟨s, hys⟩
  classical
  set m := Nat.find hex with hm
  have hmspec : (a : ZMod n) ^ (d * 2 ^ m) = 1 := Nat.find_spec hex
  have hms : m ≤ s := Nat.find_min' hex hys
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hmspec; exact h0 hmspec
  have hprev : (a : ZMod n) ^ (d * 2 ^ (m - 1)) ≠ 1 := Nat.find_min hex (by omega)
  have hsq : (a : ZMod n) ^ (d * 2 ^ (m - 1)) * (a : ZMod n) ^ (d * 2 ^ (m - 1)) = 1 := by
    rw [← pow_add, ← hmspec]
    congr 1
    have h2 : 2 ^ m = 2 ^ (m - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [h2]
    ring
  have hm1 : (a : ZMod n) ^ (d * 2 ^ (m - 1)) = -1 := by
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact absurd h hprev
    · exact h
  have hm1' : m - 1 ≠ 0 := by
    intro h; rw [h] at hm1; exact h0' hm1
  have := sqLoop_true (n := n) (a := a) (d := d) (s - 1) 0 (m - 1) (by omega) (by omega)
    (by rw [zero_add]; exact (hneg (m - 1)).mpr hm1)
  simpa using this

/-- **The search's primality test accepts every prime**, for any sieve table that clears only `0`, `1`
and products `i · m` with `i, m ≥ 2` (what the code's sieve loop writes). So the loop over the next
prime never skips a prime. -/
theorem isprimeModel_of_prime (sv : ℕ → Bool)
    (hsv : ∀ j, sv j = false → j < 2 ∨ ∃ i m, 2 ≤ i ∧ 2 ≤ m ∧ j = i * m)
    {n : ℕ} (hn : n.Prime) : isprimeModel sv n = true := by
  unfold isprimeModel
  split_ifs with hlt
  · by_contra hf
    rcases hsv n (by simpa using hf) with h | ⟨i, m, hi, hm, rfl⟩
    · exact absurd hn.two_le (by omega)
    · rcases hn.eq_one_or_self_of_dvd i (dvd_mul_right i m) with h | h
      · omega
      · nlinarith
  · split
    · rename_i p hp
      have hmem := List.mem_of_find?_eq_some hp
      have hdiv := List.find?_some hp
      simp only [beq_iff_eq] at hdiv
      have hp2 : 2 ≤ p := by
        simp only [smallPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hmem
        omega
      rcases hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hdiv) with h | h
      · omega
      · simp [h]
    · rw [List.all_eq_true]
      intro a ha
      apply mrRound_of_prime hn
      have ha' : 2 ≤ a ∧ a ≤ 37 := by
        simp only [bases, List.mem_cons, List.mem_nil_iff, or_false] at ha
        omega
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega

end Erdos470Research.OwfRules
