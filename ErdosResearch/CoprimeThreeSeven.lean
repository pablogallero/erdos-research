module

public import Mathlib
public import ErdosResearch.CoprimeThreeSevenData
public import ErdosResearch.OddWeirdCoprimeThree
public import ErdosResearch.OddWeirdLastPrime

@[expose] public section

/-!
# Erdős #470: odd numbers prime to 3 with seven prime factors: prime sets and exponent coverage (session 212)

Fix one of the four prime sets `{5, 7, 11, 13, 17, 19, q}` (`q = 23, 29, 31, 37`; `notes/erdos-470.md`, sessions 176, 179, 212).
`chk` walks a fixed-shape tree over the exponent vectors: at position `(p, c)` the children are the exact exponents
`1 … c - 1` and the region `[c, ∞)`. A node is a leaf when

* every member is non-abundant: `∏_{exact} σ(p^a)/p^a · ∏_{region or undecided} p/(p - 1) ≤ 2`, or
* every member is componentwise `≥` a listed primitive vector (`covers`).

`chk_sound`: if the checker accepts, every exponent vector `a ≥ 1` is non-abundant (`σ ≤ 2·n`, written with
`sigProd` / `powProd`) or a multiple of a listed primitive number. The checker accepts the set with `q = 23`
(`decide +kernel`, ≈ 9 s; session 212), but for `q = 29, 31, 37` this fixed-shape tree is too heavy for the kernel (≈ 66 s for
`q = 37` and several GB of kernel memory for `q = 29, 31`). So all four sets are closed with the smaller interval-split
certificates of `CoprimeThreeSevenCert` instead (session 213), and the `q = 23` check `chk23` was dropped from this module.
The data is generated (`ErdosResearch/CoprimeThreeSevenData.lean`, `scripts/coprime3_omega7/gen_lean.py`).

`primeFactors_of_abundant`: an odd abundant `n` with `3 ∤ n` and seven distinct prime factors has prime set
`{5, 7, 11, 13, 17, 19, q}` with `q ∈ {23, 29, 31, 37}`. Drop the largest prime `M`: the other six give
`∏ p/(p - 1) ≤ 323323/165888` (`CoprimeThree.prod_f_le`), so `M ≥ 41` would give `∏ ≤ 323323/165888 · 41/40 < 2`.
So every prime is `≤ 37`, and `small_sets` checks the 120 seven-element sets of primes in `[5, 37]` by `decide +kernel`.

`sigma_prime_pow` (`σ(p^a) = geom p a`) and `sigma_powProd` (over distinct primes, `σ(powProd) = sigProd`).

`witOK_sound` + `wits23_ok` … `wits37_ok`: all 229 primitive numbers are pseudoperfect (excess witnesses, `decide +kernel`);
`prims_eq`: the witness list and the coverage data list the same vectors.

The assembly `odd weird ∧ 3 ∤ n ⇒ ω ≥ 8` is `CoprimeThreeSevenFinal.eight_le_card_primeFactors_of_odd_weird`.
-/

namespace Erdos470Research.CoprimeThreeSeven

/-- `geom p a = 1 + p + ⋯ + p^a`, which is `σ(p^a)` for a prime `p` (Horner form). -/
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => 1 + p * geom p a

/-- `∏ p` over the positions. -/
def tailN : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: r => p * tailN r

/-- `∏ (p - 1)` over the positions. -/
def tailD : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: r => (p - 1) * tailD r

/-- `∏ σ(p^a)` over the positions, with exponents `a`. -/
def sigProd : List (ℕ × ℕ) → List ℕ → ℕ
  | (p, _) :: r, a :: as => geom p a * sigProd r as
  | _, _ => 1

/-- `∏ p^a` over the positions, with exponents `a`. -/
def powProd : List (ℕ × ℕ) → List ℕ → ℕ
  | (p, _) :: r, a :: as => p ^ a * powProd r as
  | _, _ => 1

/-- Some listed number divides `w`. -/
def covers (prims : List ℕ) (w : ℕ) : Bool := prims.any (fun m => decide (w % m = 0))

/-- The coverage checker. `num / den` bounds the abundancy of the decided positions (exact or region), and `w` is
`∏ p^lo` over them (`lo` = the exponent, or the start of the region). -/
def chk (prims : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], num, den, w => decide (num ≤ 2 * den) || covers prims w
  | (p, c) :: rest, num, den, w =>
      decide (num * (p * tailN rest) ≤ 2 * den * ((p - 1) * tailD rest)) ||
      covers prims (w * (p * tailN rest)) ||
      ((List.range' 1 (c - 1)).all (fun a => chk prims rest (num * geom p a) (den * p ^ a) (w * p ^ a)) &&
        chk prims rest (num * p) (den * (p - 1)) (w * p ^ c))

/-! ### Soundness -/

theorem geom_mul_add_one (r : ℕ) : ∀ a, geom (r + 1) a * r + 1 = (r + 1) ^ (a + 1)
  | 0 => by simp [geom]
  | a + 1 => by
    have ih := geom_mul_add_one r a
    simp only [geom]
    calc (1 + (r + 1) * geom (r + 1) a) * r + 1 = (r + 1) * (geom (r + 1) a * r + 1) := by ring
      _ = (r + 1) ^ (a + 1 + 1) := by rw [ih]; ring

/-- `σ(p^a)/p^a ≤ p/(p - 1)`, cross-multiplied. -/
theorem geom_mul_le {p : ℕ} (hp : 1 ≤ p) (a : ℕ) : geom p a * (p - 1) ≤ p * p ^ a := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have h := geom_mul_add_one r a
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at h
  linarith

theorem tailD_pos : ∀ {ps : List (ℕ × ℕ)}, (∀ q ∈ ps, 2 ≤ q.1) → 0 < tailD ps
  | [], _ => by simp [tailD]
  | (p, c) :: rest, h => by
    have hp : 2 ≤ p := h (p, c) (by simp)
    have := tailD_pos (ps := rest) (fun q hq => h q (by simp [hq]))
    simp only [tailD]
    exact Nat.mul_pos (by omega) this

theorem sig_tail_le : ∀ {ps : List (ℕ × ℕ)} {a : List ℕ}, a.length = ps.length → (∀ q ∈ ps, 2 ≤ q.1) →
    sigProd ps a * tailD ps ≤ tailN ps * powProd ps a
  | [], [], _, _ => by simp [sigProd, tailD, tailN, powProd]
  | (p, c) :: rest, a0 :: as, hl, h => by
    have hp : 2 ≤ p := h (p, c) (by simp)
    have ih := sig_tail_le (ps := rest) (a := as) (by simpa using hl) (fun q hq => h q (by simp [hq]))
    have hg := geom_mul_le (p := p) (by omega) a0
    simp only [sigProd, tailD, tailN, powProd]
    calc geom p a0 * sigProd rest as * ((p - 1) * tailD rest)
        = (geom p a0 * (p - 1)) * (sigProd rest as * tailD rest) := by ring
      _ ≤ (p * p ^ a0) * (tailN rest * powProd rest as) := Nat.mul_le_mul hg ih
      _ = p * tailN rest * (p ^ a0 * powProd rest as) := by ring
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem tailN_dvd : ∀ {ps : List (ℕ × ℕ)} {a : List ℕ}, a.length = ps.length → (∀ x ∈ a, 1 ≤ x) →
    tailN ps ∣ powProd ps a
  | [], [], _, _ => by simp [tailN, powProd]
  | (p, c) :: rest, a0 :: as, hl, h => by
    have h0 : 1 ≤ a0 := h a0 (by simp)
    have ih := tailN_dvd (ps := rest) (a := as) (by simpa using hl) (fun x hx => h x (by simp [hx]))
    simp only [tailN, powProd]
    exact Nat.mul_dvd_mul (dvd_pow_self p (by omega)) ih
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem covers_spec {prims : List ℕ} {w : ℕ} (h : covers prims w = true) : ∃ m ∈ prims, m ∣ w := by
  simp only [covers, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, hm, h0⟩ := h
  exact ⟨m, hm, Nat.dvd_of_mod_eq_zero h0⟩

/-- **Soundness of the checker.** If `chk` accepts, then for every exponent vector `a ≥ 1` (one per position) and every
prefix with abundancy `N / D ≤ num / den` and value `B` divisible by `w`: either the whole number is non-abundant
(`N · ∏ σ(p^a) ≤ 2 · D · ∏ p^a`), or a listed number divides `B · ∏ p^a`. -/
theorem chk_sound (prims : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (num den w B N D : ℕ) (a : List ℕ),
      chk prims ps num den w = true → (∀ q ∈ ps, 2 ≤ q.1) → 0 < den → w ∣ B →
      N * den ≤ num * D → a.length = ps.length → (∀ x ∈ a, 1 ≤ x) →
      N * sigProd ps a ≤ 2 * D * powProd ps a ∨ ∃ m ∈ prims, m ∣ B * powProd ps a
  | [], num, den, w, B, N, D, a, h, _, hden, hwB, hND, hl, _ => by
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst ha
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [sigProd, powProd, mul_one]
    rcases h with h | h
    · left
      have : N * den ≤ 2 * D * den := by
        calc N * den ≤ num * D := hND
          _ ≤ 2 * den * D := Nat.mul_le_mul_right _ h
          _ = 2 * D * den := by ring
      exact Nat.le_of_mul_le_mul_right this hden
    · obtain ⟨m, hm, hmw⟩ := covers_spec h
      exact Or.inr ⟨m, hm, hmw.trans hwB⟩
  | (p, c) :: rest, num, den, w, B, N, D, a, h, hps, hden, hwB, hND, hl, ha => by
    obtain ⟨a0, as, rfl⟩ : ∃ a0 as, a = a0 :: as := by
      cases a with
      | nil => simp at hl
      | cons a0 as => exact ⟨a0, as, rfl⟩
    have hp : 2 ≤ p := hps (p, c) (by simp)
    have hrest : ∀ q ∈ rest, 2 ≤ q.1 := fun q hq => hps q (by simp [hq])
    have hlr : as.length = rest.length := by simpa using hl
    have ha0 : 1 ≤ a0 := ha a0 (by simp)
    have has : ∀ x ∈ as, 1 ≤ x := fun x hx => ha x (by simp [hx])
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with (hNA | hcov) | ⟨hall, hreg⟩
    · -- every member is non-abundant
      left
      have hST := sig_tail_le (ps := (p, c) :: rest) (a := a0 :: as) hl hps
      have hTD := tailD_pos hps
      simp only [sigProd, tailD, tailN, powProd] at hST hTD ⊢
      have key : (N * (geom p a0 * sigProd rest as)) * (den * ((p - 1) * tailD rest)) ≤
          (2 * D * (p ^ a0 * powProd rest as)) * (den * ((p - 1) * tailD rest)) := by
        calc (N * (geom p a0 * sigProd rest as)) * (den * ((p - 1) * tailD rest))
            = (N * den) * (geom p a0 * sigProd rest as * ((p - 1) * tailD rest)) := by ring
          _ ≤ (num * D) * (p * tailN rest * (p ^ a0 * powProd rest as)) := Nat.mul_le_mul hND hST
          _ = (num * (p * tailN rest)) * (D * (p ^ a0 * powProd rest as)) := by ring
          _ ≤ (2 * den * ((p - 1) * tailD rest)) * (D * (p ^ a0 * powProd rest as)) :=
              Nat.mul_le_mul_right _ hNA
          _ = (2 * D * (p ^ a0 * powProd rest as)) * (den * ((p - 1) * tailD rest)) := by ring
      exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hden hTD)
    · -- every member is a multiple of a listed number
      right
      obtain ⟨m, hm, hmw⟩ := covers_spec hcov
      have hT := tailN_dvd (ps := (p, c) :: rest) (a := a0 :: as) hl ha
      simp only [tailN, powProd] at hT ⊢
      exact ⟨m, hm, hmw.trans (Nat.mul_dvd_mul hwB hT)⟩
    · have hpa : 0 < p ^ a0 := pow_pos (by omega) a0
      by_cases hc : a0 < c
      · -- exact child `a0`
        have hmem : a0 ∈ List.range' 1 (c - 1) := by
          rw [List.mem_range'_1]; omega
        have ih := chk_sound prims rest (num * geom p a0) (den * p ^ a0) (w * p ^ a0) (B * p ^ a0)
          (N * geom p a0) (D * p ^ a0) as (hall a0 hmem) hrest (Nat.mul_pos hden hpa)
          (Nat.mul_dvd_mul_right hwB _)
          (by
            calc N * geom p a0 * (den * p ^ a0) = (N * den) * (geom p a0 * p ^ a0) := by ring
              _ ≤ (num * D) * (geom p a0 * p ^ a0) := Nat.mul_le_mul_right _ hND
              _ = num * geom p a0 * (D * p ^ a0) := by ring)
          hlr has
        simp only [sigProd, powProd]
        rcases ih with ih | ⟨m, hm, hmd⟩
        · left
          calc N * (geom p a0 * sigProd rest as) = N * geom p a0 * sigProd rest as := by ring
            _ ≤ 2 * (D * p ^ a0) * powProd rest as := ih
            _ = 2 * D * (p ^ a0 * powProd rest as) := by ring
        · right
          exact ⟨m, hm, by rw [← mul_assoc]; exact hmd⟩
      · -- region child `[c, ∞)`
        have hca : c ≤ a0 := by omega
        have hg := geom_mul_le (p := p) (by omega) a0
        have ih := chk_sound prims rest (num * p) (den * (p - 1)) (w * p ^ c) (B * p ^ a0)
          (N * geom p a0) (D * p ^ a0) as hreg hrest (Nat.mul_pos hden (by omega))
          (Nat.mul_dvd_mul hwB (Nat.pow_dvd_pow p hca))
          (by
            calc N * geom p a0 * (den * (p - 1)) = (N * den) * (geom p a0 * (p - 1)) := by ring
              _ ≤ (num * D) * (p * p ^ a0) := Nat.mul_le_mul hND hg
              _ = num * p * (D * p ^ a0) := by ring)
          hlr has
        simp only [sigProd, powProd]
        rcases ih with ih | ⟨m, hm, hmd⟩
        · left
          calc N * (geom p a0 * sigProd rest as) = N * geom p a0 * sigProd rest as := by ring
            _ ≤ 2 * (D * p ^ a0) * powProd rest as := ih
            _ = 2 * D * (p ^ a0 * powProd rest as) := by ring
        · right
          exact ⟨m, hm, by rw [← mul_assoc]; exact hmd⟩

/-! ### The prime set -/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

open Erdos470Research.CoprimeThree (f prod_f_le nonneg_f)

/-- The ten primes in `[5, 37]`. -/
def U : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

/-- The seven-element sets of primes in `[5, 37]` with `∏ p/(p-1) > 2`. -/
theorem small_sets : ∀ t ∈ U.powersetCard 7, 2 * ∏ p ∈ t, (p - 1) < ∏ p ∈ t, p →
    t = {5, 7, 11, 13, 17, 19, 23} ∨ t = {5, 7, 11, 13, 17, 19, 29} ∨
    t = {5, 7, 11, 13, 17, 19, 31} ∨ t = {5, 7, 11, 13, 17, 19, 37} := by
  decide +kernel

lemma f_le_41 {p : ℕ} (hp : 41 ≤ p) : f p ≤ 41 / 40 := by
  unfold f
  have h : (41 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- An odd abundant number prime to 3 with seven distinct prime factors has prime set `{5, …, 19, q}`,
`q ∈ {23, 29, 31, 37}`. -/
theorem primeFactors_of_abundant {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 7)
    (hab : 2 * n < σ 1 n) :
    n.primeFactors = {5, 7, 11, 13, 17, 19, 23} ∨ n.primeFactors = {5, 7, 11, 13, 17, 19, 29} ∨
    n.primeFactors = {5, 7, 11, 13, 17, 19, 31} ∨ n.primeFactors = {5, 7, 11, 13, 17, 19, 37} := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ 5 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    by_contra hlt
    push Not at hlt
    have h2 := hpr.two_le
    interval_cases p
    · exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpd)
    · exact h3 hpd
    · norm_num at hpr
  have h1 := sigma_mul_prod_sub_one_le n
  have hD : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos (fun p hp => by have := (hs p hp).2; omega)
  have key : 2 * ∏ p ∈ n.primeFactors, (p - 1) < ∏ p ∈ n.primeFactors, p := by
    by_contra hcon
    push Not at hcon
    have ha := Nat.mul_lt_mul_of_pos_right hab hD
    have hb := Nat.mul_le_mul_left n hcon
    nlinarith
  have hle : ∀ p ∈ n.primeFactors, p ≤ 40 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨M, hM, hM41⟩ := hcon
    have hs' : ∀ p ∈ n.primeFactors.erase M, p.Prime ∧ 5 ≤ p := fun p hp => hs p (mem_of_mem_erase hp)
    have hcard' : (n.primeFactors.erase M).card ≤ 6 := by rw [card_erase_of_mem hM]; omega
    have hpf := prod_f_le hs' hcard'
    have hfM : f M ≤ 41 / 40 := f_le_41 (by omega)
    have hprod : ∏ p ∈ n.primeFactors, f p = f M * ∏ p ∈ n.primeFactors.erase M, f p :=
      (mul_prod_erase _ f hM).symm
    have hnn : 0 ≤ ∏ p ∈ n.primeFactors.erase M, f p :=
      prod_nonneg fun p hp => nonneg_f (hs' p hp).1.two_le
    have hlt : ∏ p ∈ n.primeFactors, f p < 2 := by
      rw [hprod]
      calc f M * ∏ p ∈ n.primeFactors.erase M, f p ≤ 41 / 40 * (323323 / 165888) :=
            mul_le_mul hfM hpf hnn (by norm_num)
        _ < 2 := by norm_num
    have hfprod : ∏ p ∈ n.primeFactors, f p =
        (∏ p ∈ n.primeFactors, (p : ℚ)) / ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
      simp only [f]; rw [prod_div_distrib]
    have hDq : (0 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) :=
      prod_pos fun p hp => by
        have : (5 : ℚ) ≤ p := by exact_mod_cast (hs p hp).2
        linarith
    have keyq : 2 * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) < ∏ p ∈ n.primeFactors, (p : ℚ) := by
      have := (Nat.cast_lt (α := ℚ)).mpr key
      push_cast at this
      convert this using 2
      refine prod_congr rfl fun p hp => ?_
      have : 1 ≤ p := by have := (hs p hp).2; omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hfprod, div_lt_iff₀ hDq] at hlt
    linarith
  have hsub : n.primeFactors ⊆ U := by
    intro p hp
    obtain ⟨hpr, h5⟩ := hs p hp
    have h40 := hle p hp
    simp only [U, mem_insert, mem_singleton]
    interval_cases p <;> first | decide | (norm_num at hpr)
  exact small_sets _ (mem_powersetCard.mpr ⟨hsub, hcard⟩) key

/-! ### `σ` over the positions -/

theorem geom_eq_sum (p : ℕ) : ∀ a, geom p a = ∑ k ∈ range (a + 1), p ^ k
  | 0 => by simp [geom]
  | a + 1 => by
    rw [geom, geom_eq_sum p a, sum_range_succ' _ (a + 1), mul_sum]
    simp only [pow_succ, pow_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ => by ring

/-- `σ(p^a) = geom p a` for a prime `p`. -/
theorem sigma_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : σ 1 (p ^ a) = geom p a := by
  rw [sigma_one_apply_prime_pow hp, geom_eq_sum]

theorem coprime_powProd {p : ℕ} (hp : p.Prime) :
    ∀ {ps : List (ℕ × ℕ)} {a : List ℕ}, (∀ q ∈ ps, q.1.Prime ∧ q.1 ≠ p) → Nat.Coprime p (powProd ps a)
  | [], _, _ => by simp [powProd]
  | (q, c) :: rest, [], _ => by simp [powProd]
  | (q, c) :: rest, b :: bs, h => by
    have hq := h (q, c) (by simp)
    have ih := coprime_powProd hp (ps := rest) (a := bs) (fun r hr => h r (by simp [hr]))
    simp only [powProd]
    exact Nat.Coprime.mul_right (((Nat.coprime_primes hp hq.1).mpr hq.2.symm).pow_right b) ih

/-- Over distinct primes, `σ(∏ p^a) = ∏ σ(p^a)`. -/
theorem sigma_powProd : ∀ {ps : List (ℕ × ℕ)} {a : List ℕ}, (∀ q ∈ ps, q.1.Prime) →
    (ps.map Prod.fst).Nodup → σ 1 (powProd ps a) = sigProd ps a
  | [], a, _, _ => by cases a <;> simp [powProd, sigProd]
  | (p, c) :: rest, [], _, _ => by simp [powProd, sigProd]
  | (p, c) :: rest, b :: bs, hpr, hnd => by
    have hp : p.Prime := hpr (p, c) (by simp)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hcop : Nat.Coprime (p ^ b) (powProd rest bs) := by
      refine Nat.Coprime.pow_left b (coprime_powProd hp fun q hq => ⟨hpr q (by simp [hq]), ?_⟩)
      rintro rfl
      exact hnd.1 ⟨q, hq, rfl⟩
    simp only [powProd, sigProd]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime_pow hp,
      sigma_powProd (fun q hq => hpr q (by simp [hq])) hnd.2]

/-! ### The 229 pseudoperfect witnesses -/

/-- Witness check: `m = powProd pos v > 0`, and `D` is a list of distinct proper divisors of `m` with
`ΣD + 2m = σ(m)` (computed as `sigProd pos v`). -/
def witOK (pos : List (ℕ × ℕ)) (v D : List ℕ) : Bool :=
  decide (0 < powProd pos v) && decide D.Nodup &&
    D.all (fun d => decide (d < powProd pos v ∧ powProd pos v % d = 0)) &&
    decide (D.sum + 2 * powProd pos v = sigProd pos v)

theorem witOK_sound {pos : List (ℕ × ℕ)} {v D : List ℕ} (hpr : ∀ q ∈ pos, q.1.Prime)
    (hnd : (pos.map Prod.fst).Nodup) (h : witOK pos v D = true) : (powProd pos v).Pseudoperfect := by
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hm, hnodup⟩, hall⟩, hsum⟩ := h
  refine pseudoperfect_of_compl hm (X := D.toFinset) ?_ ?_
  · intro d hd
    rw [List.mem_toFinset] at hd
    obtain ⟨hlt, hmod⟩ := hall d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩
  · have hX : ∑ i ∈ D.toFinset, i = D.sum := by
      rw [List.sum_toFinset _ hnodup, List.map_id']
    have hσ : σ 1 (powProd pos v) = ∑ i ∈ (powProd pos v).properDivisors, i + powProd pos v := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have := sigma_powProd (a := v) hpr hnd
    omega

theorem wits23_ok : wits23.all (fun x => witOK pos23 x.1 x.2) = true := by decide +kernel
theorem wits29_ok : wits29.all (fun x => witOK pos29 x.1 x.2) = true := by decide +kernel
theorem wits31_ok : wits31.all (fun x => witOK pos31 x.1 x.2) = true := by decide +kernel
theorem wits37_ok : wits37.all (fun x => witOK pos37 x.1 x.2) = true := by decide +kernel

theorem prims_eq : prims23 = wits23.map Prod.fst ∧ prims29 = wits29.map Prod.fst ∧
    prims31 = wits31.map Prod.fst ∧ prims37 = wits37.map Prod.fst := by decide +kernel

end Erdos470Research.CoprimeThreeSeven
