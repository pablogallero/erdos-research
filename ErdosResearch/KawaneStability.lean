module

public import Mathlib
public import ErdosResearch.SubsetSumSymChain

@[expose] public section

/-!
# Erdős Problem 470: Kawane's interval core (Lemma 1, chain part) and infinite-exponent stability (Lemma 2), in Lean

See `notes/kawane-v3-review.md` (session 187) and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3), Lemmas (1)–(2).

Kawane's core of a deficient `m` is a cutoff `K` and a margin `A`: the proper divisors `< K` have every sum in `[A, S - A]`
(`S` = their total, checked by computer), and every proper divisor `d ≥ K` satisfies the inductive condition
`d + 2A - 1 ≤ ∑_{w ∣ m, w < d} w` (`Dense`). Lemma (1) (the chain part): then the subset sums of all proper divisors cover
`[A, s(m) - A]` (`symInterval_of_dense`).

Lemma (2): if `m₀ = p^e u` with `p^e ≥ K`, the core persists when the exponent of `p` grows, provided `m₀` itself is
bridged (`Bridge`: `m₀ + 2A - 1 ≤ ∑_{w ∣ p m₀, w < m₀} w`). The new divisors of `p m₀` are `m₀` (the bridge) and
`x = p y` with `y` a proper divisor of `m₀` divisible by `p^e` (so `y ≥ K`); scaling `y`'s inequality by `p` and adding
the divisor `1` gives `x`'s (`sum_filter_mul_ge`, needs `A ≥ 1`). The bridge and the `p^e ≥ K` property scale the same way,
so the core holds for `p^k m₀` for every `k` (`dense_pow_mul`, `symInterval_pow_mul`).

This proves the lemmas from their stated hypotheses, not their C++ code. The low holes `H_low` and the upper band
`[m + A, σ(m) - A]` of Lemma (1) are not formalised here.
-/

namespace Erdos470Research.KawaneStability

open Finset Erdos470Research.SymChain

/-- Kawane's inductive condition for the divisors `≥ K`: `d + 2A - 1 ≤ ∑_{w ∣ N, w < d} w`. -/
def Dense (K A N : ℕ) : Prop :=
  ∀ d ∈ N.properDivisors, K ≤ d → d + 2 * A ≤ ∑ w ∈ N.properDivisors.filter (· < d), w + 1

/-- The bridge for raising the exponent of `p`: `N + 2A - 1 ≤ ∑_{w ∣ p N, w < N} w`. -/
def Bridge (A p N : ℕ) : Prop :=
  N + 2 * A ≤ ∑ w ∈ (p * N).properDivisors.filter (· < N), w + 1

/-- Every divisor `y` of `N` such that `p y ∤ N` is at least `K` (true for `N = p^e u` with `p^e ≥ K`). -/
def HighPow (K p N : ℕ) : Prop :=
  ∀ y, y ∣ N → ¬ p * y ∣ N → K ≤ y

/-- Scaling: the divisors of `p M` below `p d` include `p ·` (those of `M` below `d`) and `1`. -/
theorem sum_filter_mul_ge {p M d : ℕ} (hp : 2 ≤ p) (hM : 0 < M) (hd : 1 ≤ d) :
    p * ∑ w ∈ M.properDivisors.filter (· < d), w + 1 ≤
      ∑ w ∈ (p * M).properDivisors.filter (· < p * d), w := by
  set F := M.properDivisors.filter (· < d)
  have h1 : (1 : ℕ) ∉ F.image (p * ·) := by
    intro h
    obtain ⟨w, _, hw⟩ := mem_image.1 h
    have : p * w ≠ 1 := by
      intro h'; have := Nat.eq_one_of_mul_eq_one_right h'; omega
    exact this hw
  have hsub : insert 1 (F.image (p * ·)) ⊆ (p * M).properDivisors.filter (· < p * d) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · refine mem_filter.2 ⟨Nat.mem_properDivisors.2 ⟨one_dvd _, ?_⟩, ?_⟩ <;> nlinarith
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      obtain ⟨hwM, hwlt⟩ := Nat.mem_properDivisors.1 hw1
      refine mem_filter.2 ⟨Nat.mem_properDivisors.2 ⟨Nat.mul_dvd_mul_left p hwM, ?_⟩, ?_⟩
      · exact Nat.mul_lt_mul_of_pos_left hwlt (by omega)
      · exact Nat.mul_lt_mul_of_pos_left hw2 (by omega)
  have := sum_le_sum_of_subset (f := fun w => w) hsub
  rw [sum_insert h1, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h), ← mul_sum] at this
  simp only at this
  omega

/-- The arithmetic of the scaling step (needs `A ≥ 1`). -/
theorem scale_arith {p y S T A : ℕ} (hp : 2 ≤ p) (hA : 1 ≤ A) (hy : y + 2 * A ≤ S + 1)
    (hT : p * S + 1 ≤ T) : p * y + 2 * A ≤ T + 1 := by
  have h1 : p * (y + 2 * A) ≤ p * (S + 1) := Nat.mul_le_mul_left p hy
  have h2 : 2 * A * 2 ≤ 2 * A * p := Nat.mul_le_mul_left _ hp
  nlinarith

/-- A divisor of `p N` that does not divide `N` is `p y` with `y ∣ N`. -/
theorem eq_mul_of_dvd_mul_not_dvd {p N d : ℕ} (hp : p.Prime) (hd : d ∣ p * N) (hdN : ¬ d ∣ N) :
    ∃ y, d = p * y ∧ y ∣ N := by
  have hpd : p ∣ d := by
    by_contra h
    exact hdN ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h)).dvd_of_dvd_mul_left hd)
  obtain ⟨y, rfl⟩ := hpd
  exact ⟨y, rfl, Nat.dvd_of_mul_dvd_mul_left hp.pos hd⟩

/-- **Lemma (2), one step.** The core persists from `N` to `p N`. -/
theorem dense_mul {K A p N : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hN : 0 < N)
    (hD : Dense K A N) (hB : Bridge A p N) (hH : HighPow K p N) : Dense K A (p * N) := by
  have hp2 := hp.two_le
  intro d hd hKd
  obtain ⟨hdpN, hdlt⟩ := Nat.mem_properDivisors.1 hd
  by_cases hdN : d ∣ N
  · rcases Nat.lt_or_ge d N with hlt | hge
    · -- an old divisor: its sum only grows
      have hmem : d ∈ N.properDivisors := Nat.mem_properDivisors.2 ⟨hdN, hlt⟩
      have h := hD d hmem hKd
      have hsub : N.properDivisors.filter (· < d) ⊆ (p * N).properDivisors.filter (· < d) := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
        obtain ⟨hwN, hwlt⟩ := Nat.mem_properDivisors.1 hw1
        exact mem_filter.2 ⟨Nat.mem_properDivisors.2 ⟨hwN.mul_left p, by nlinarith⟩, hw2⟩
      have := sum_le_sum_of_subset (f := fun w => w) hsub
      omega
    · -- `d = N`: the bridge
      have : d = N := le_antisymm (Nat.le_of_dvd hN hdN) hge
      subst this
      exact hB
  · -- a new divisor `d = p y`
    obtain ⟨y, rfl, hyN⟩ := eq_mul_of_dvd_mul_not_dvd hp hdpN hdN
    have hyK : K ≤ y := hH y hyN hdN
    have hylt : y < N := Nat.lt_of_mul_lt_mul_left hdlt
    have hy0 : 1 ≤ y := Nat.pos_of_ne_zero (by rintro rfl; have := Nat.eq_zero_of_zero_dvd hyN; omega)
    have h := hD y (Nat.mem_properDivisors.2 ⟨hyN, hylt⟩) hyK
    exact scale_arith hp2 hA h (sum_filter_mul_ge hp2 hN hy0)

/-- The bridge scales: `Bridge A p N → Bridge A p (p N)`. -/
theorem bridge_mul {A p N : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hN : 0 < N) (hB : Bridge A p N) :
    Bridge A p (p * N) := by
  have hp2 := hp.two_le
  unfold Bridge at *
  exact scale_arith hp2 hA hB (sum_filter_mul_ge hp2 (by positivity) hN)

/-- `HighPow` scales. -/
theorem highPow_mul {K p N : ℕ} (hp : p.Prime) (hH : HighPow K p N) : HighPow K p (p * N) := by
  intro y hy hpy
  have hyN : ¬ y ∣ N := fun h => hpy (Nat.mul_dvd_mul_left p h)
  obtain ⟨z, rfl, hzN⟩ := eq_mul_of_dvd_mul_not_dvd hp hy hyN
  have := hH z hzN hyN
  have : z ≤ p * z := Nat.le_mul_of_pos_left z hp.pos
  omega

/-- `HighPow` holds for `p^e u` with `p ∤ u` and `K ≤ p^e`. -/
theorem highPow_of_pow {K p e u : ℕ} (hp : p.Prime) (hu : 0 < u) (hK : K ≤ p ^ e) :
    HighPow K p (p ^ e * u) := by
  intro y hy hpy
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := Nat.dvd_mul.1 hy
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy1
  have hie : i = e := by
    by_contra hne
    apply hpy
    have hi' : i + 1 ≤ e := by omega
    have : p * (p ^ i * y2) = p ^ (i + 1) * y2 := by ring
    rw [this]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hi') hy2
  subst hie
  have : 1 ≤ y2 := Nat.pos_of_dvd_of_pos hy2 hu
  nlinarith

/-- **Lemma (2).** The core persists for every exponent `p^k N`, `k ≥ 0`. -/
theorem dense_pow_mul {K A p N : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hN : 0 < N)
    (hD : Dense K A N) (hB : Bridge A p N) (hH : HighPow K p N) :
    ∀ k, Dense K A (p ^ k * N) ∧ Bridge A p (p ^ k * N) ∧ HighPow K p (p ^ k * N)
  | 0 => by simpa using ⟨hD, hB, hH⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := dense_pow_mul hp hA hN hD hB hH k
    have hpos : 0 < p ^ k * N := by have := hp.pos; positivity
    have e : p ^ (k + 1) * N = p * (p ^ k * N) := by ring
    rw [e]
    exact ⟨dense_mul hp hA hpos h1 h2 h3, bridge_mul hp hA hpos h2, highPow_mul hp h3⟩

/-- **Lemma (1), chain part.** If the proper divisors `< K` have every sum in `[A, S - A]` and every proper divisor
`≥ K` satisfies the inductive condition, then all proper divisors have every sum in `[A, s(N) - A]`. -/
theorem symInterval_of_dense {K A N : ℕ} (hcore : SymInterval (N.properDivisors.filter (· < K)) A)
    (hD : Dense K A N) : SymInterval N.properDivisors A := by
  have step : ∀ t, SymInterval (N.properDivisors.filter (· < K + t)) A := by
    intro t
    induction t with
    | zero => simpa using hcore
    | succ t ih =>
      by_cases hm : K + t ∈ N.properDivisors
      · have e : N.properDivisors.filter (· < K + (t + 1)) =
            insert (K + t) (N.properDivisors.filter (· < K + t)) := by
          ext w; simp only [mem_filter, mem_insert]; constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_or_ge w (K + t) with h | h
            · exact Or.inr ⟨h1, h⟩
            · exact Or.inl (by omega)
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hm, by omega⟩
            · exact ⟨h1, by omega⟩
        rw [e]
        exact interval_insert ih (by simp) (hD _ hm (by omega))
      · have e : N.properDivisors.filter (· < K + (t + 1)) = N.properDivisors.filter (· < K + t) := by
          ext w; simp only [mem_filter]; constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rcases Nat.lt_or_ge w (K + t) with h | h
            · exact h
            · exact absurd (show w = K + t by omega ▸ h1) hm
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [e]; exact ih
  have e : N.properDivisors.filter (· < K + N) = N.properDivisors := by
    apply filter_true_of_mem
    intro w hw
    have := (Nat.mem_properDivisors.1 hw).2
    omega
  rw [← e]; exact step N

/-- A divisor `w < K` of `p M` divides `M` when `HighPow K p M`. -/
theorem dvd_of_dvd_mul_of_lt {K p M w : ℕ} (hp : p.Prime) (hH : HighPow K p M) (hw : w ∣ p * M)
    (hwK : w < K) : w ∣ M := by
  by_contra hwM
  obtain ⟨y, rfl, hyM⟩ := eq_mul_of_dvd_mul_not_dvd hp hw hwM
  have := hH y hyM hwM
  have : y ≤ p * y := Nat.le_mul_of_pos_left y hp.pos
  omega

/-- The small-divisor core does not change along the ray: the proper divisors `< K` of `p^k N` are those of `N`. -/
theorem filter_lt_pow_mul {K p N : ℕ} (hp : p.Prime) (hH : HighPow K p N) (hKN : K ≤ N) (k : ℕ) :
    (p ^ k * N).properDivisors.filter (· < K) = N.properDivisors.filter (· < K) := by
  have hdvd : ∀ k w, w ∣ p ^ k * N → w < K → w ∣ N := by
    intro k
    induction k with
    | zero => intro w hw _; simpa using hw
    | succ k ih =>
      intro w hw hwK
      have hHk : ∀ j, HighPow K p (p ^ j * N) := by
        intro j
        induction j with
        | zero => simpa using hH
        | succ j ihj =>
          have e : p ^ (j + 1) * N = p * (p ^ j * N) := by ring
          rw [e]; exact highPow_mul hp ihj
      have e : p ^ (k + 1) * N = p * (p ^ k * N) := by ring
      rw [e] at hw
      exact ih w (dvd_of_dvd_mul_of_lt hp (hHk k) hw hwK) hwK
  have hpk : N ≤ p ^ k * N := Nat.le_mul_of_pos_left N (pow_pos hp.pos k)
  ext w
  simp only [mem_filter, Nat.mem_properDivisors]
  constructor
  · rintro ⟨⟨hw, _⟩, hwK⟩
    exact ⟨⟨hdvd k w hw hwK, by omega⟩, hwK⟩
  · rintro ⟨⟨hw, hwN⟩, hwK⟩
    exact ⟨⟨hw.mul_left _, by omega⟩, hwK⟩

/-- **Lemmas (1) + (2), with the core checked once.** If `N = p^e u` (`u ≥ 1`, `K ≤ p^e`) has a verified core
(small-divisor interval, `Dense`, `Bridge`), then the subset sums of the proper divisors of `p^k N` cover
`[A, s(p^k N) - A]` for every `k`. -/
theorem symInterval_pow_mul' {K A p e u : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hu : 0 < u) (hK : K ≤ p ^ e)
    (hcore : SymInterval ((p ^ e * u).properDivisors.filter (· < K)) A)
    (hD : Dense K A (p ^ e * u)) (hB : Bridge A p (p ^ e * u)) (k : ℕ) :
    SymInterval (p ^ k * (p ^ e * u)).properDivisors A := by
  have hN : 0 < p ^ e * u := by have := hp.pos; positivity
  have hH := highPow_of_pow (u := u) hp hu hK
  have hKN : K ≤ p ^ e * u := le_trans hK (Nat.le_mul_of_pos_right _ hu)
  refine symInterval_of_dense ?_ (dense_pow_mul hp hA hN hD hB hH k).1
  rw [filter_lt_pow_mul hp hH hKN k]
  exact hcore

/-- **Lemmas (1) + (2).** A verified core of `p^e u` (`p ∤ u` not needed, `K ≤ p^e`) with a bridge gives the interval
`[A, s - A]` of subset sums of the proper divisors of `p^(e+k) u` for every `k`, provided the small-divisor core
interval holds there too. -/
theorem symInterval_pow_mul {K A p e u : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hu : 0 < u) (hK : K ≤ p ^ e)
    (hD : Dense K A (p ^ e * u)) (hB : Bridge A p (p ^ e * u)) (k : ℕ)
    (hcore : SymInterval ((p ^ k * (p ^ e * u)).properDivisors.filter (· < K)) A) :
    SymInterval (p ^ k * (p ^ e * u)).properDivisors A := by
  have hN : 0 < p ^ e * u := by have := hp.pos; positivity
  exact symInterval_of_dense hcore
    (dense_pow_mul hp hA hN hD hB (highPow_of_pow hp hu hK) k).1

end Erdos470Research.KawaneStability
