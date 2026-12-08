module

public import Mathlib
public import ErdosResearch.Upstream

@[expose] public section

/-!
# Erdős Problem 470: the reduction behind the `ω = K` search

Reference: <https://www.erdosproblems.com/470>. See `paper/omega6-draft.md` §2–3 and
`notes/erdos-470.md` (session 165).

These are the elementary reduction steps the result note relies on (classical; they are not
a new result, only a Lean check of the glue of the soundness argument):

* `exists_dvd_primitive`: a nonzero non-deficient `n` has a divisor `m` that is non-deficient and
  all of whose proper divisors are deficient (*primitive non-deficient*).
* `exists_primitive_weird_dvd` (**Lemma A** of the draft): a weird `n` has a primitive weird divisor
  `m`. In particular `m` is abundant, not perfect, odd if `n` is odd, and `ω(m) ≤ ω(n)`.
* `not_weird_of_primitive`: to rule out odd weird numbers with `ω ≤ K` it suffices to show that every
  odd primitive abundant `m` with `ω(m) ≤ K` is pseudoperfect.
* `pseudoperfect_of_dvd_of_not_deficient` (**reason 2** of the search): if there is no odd weird number
  with `ω < K`, every nonzero multiple of an odd non-deficient `M` with `ω(M) < K` is pseudoperfect.
-/

namespace Erdos470Research

open Nat Finset ErdosResearch.Upstream

/-- Every nonzero non-deficient `n` has a primitive non-deficient divisor. -/
theorem exists_dvd_primitive {n : ℕ} (hn : n ≠ 0) (h : ¬ n.Deficient) :
    ∃ m : ℕ, m ∣ n ∧ ¬ m.Deficient ∧ ∀ d : ℕ, d ∣ m → d ≠ m → d.Deficient := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hall : ∀ d : ℕ, d ∣ n → d ≠ n → d.Deficient
    · exact ⟨n, dvd_rfl, h, hall⟩
    · push Not at hall
      obtain ⟨d, hd, hdn, hnd⟩ := hall
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hdn
      obtain ⟨m, hm, h1, h2⟩ := ih d hlt hd0 hnd
      exact ⟨m, hm.trans hd, h1, h2⟩

/-- A non-deficient number that is not pseudoperfect is abundant (perfect numbers are
pseudoperfect). -/
theorem abundant_of_not_deficient_of_not_pseudoperfect {m : ℕ} (hm : m ≠ 0)
    (hd : ¬ m.Deficient) (hp : ¬ m.Pseudoperfect) : m.Abundant := by
  rcases deficient_or_perfect_or_abundant (Ne.symm hm) with h | h | h
  · exact absurd h hd
  · exact h
  · exact absurd h.pseudoperfect hp

/-- **Lemma A.** Every weird number has a weird divisor whose proper divisors are all
deficient. -/
theorem exists_primitive_weird_dvd {n : ℕ} (hw : n.Weird) :
    ∃ m : ℕ, m ∣ n ∧ m.Weird ∧ ∀ d : ℕ, d ∣ m → d ≠ m → d.Deficient := by
  obtain ⟨m, hm, hnd, hprim⟩ :=
    exists_dvd_primitive hw.pos.ne' (fun h => Deficient.not_weird h hw)
  have hm0 : m ≠ 0 := by rintro rfl; exact hw.pos.ne' (zero_dvd_iff.mp hm)
  have hnp : ¬ m.Pseudoperfect := Weird.not_pseudoperfect_of_dvd hw hm
  exact ⟨m, hm, ⟨abundant_of_not_deficient_of_not_pseudoperfect hm0 hnd hnp, hnp⟩, hprim⟩

/-- **Lemma A**, in the form used by the search: an odd weird `n` with `ω(n) ≤ K` has an odd
primitive weird divisor `m` with `ω(m) ≤ K`. -/
theorem exists_odd_primitive_weird_dvd {n K : ℕ} (hw : n.Weird) (ho : Odd n)
    (hK : n.primeFactors.card ≤ K) :
    ∃ m : ℕ, m ∣ n ∧ Odd m ∧ m.primeFactors.card ≤ K ∧ m.Weird ∧
      ∀ d : ℕ, d ∣ m → d ≠ m → d.Deficient := by
  obtain ⟨m, hm, hmw, hprim⟩ := exists_primitive_weird_dvd hw
  exact ⟨m, hm, Odd.of_dvd_nat ho hm,
    (card_le_card (primeFactors_mono hm hw.pos.ne')).trans hK, hmw, hprim⟩

/-- **The reduction.** If every odd primitive abundant `m` with `ω(m) ≤ K` is pseudoperfect, there is
no odd weird number with `ω ≤ K`. -/
theorem not_weird_of_primitive {K : ℕ}
    (h : ∀ m : ℕ, Odd m → m.primeFactors.card ≤ K → m.Abundant →
      (∀ d : ℕ, d ∣ m → d ≠ m → d.Deficient) → m.Pseudoperfect)
    {n : ℕ} (ho : Odd n) (hK : n.primeFactors.card ≤ K) : ¬ n.Weird := fun hw => by
  obtain ⟨m, -, hmo, hmK, hmw, hprim⟩ := exists_odd_primitive_weird_dvd hw ho hK
  exact hmw.2 (h m hmo hmK hmw.1 hprim)

/-- **Reason 2 of the search.** If there is no odd weird number with `ω < K`, then every nonzero
multiple of an odd non-deficient `M` with `ω(M) < K` is pseudoperfect. -/
theorem pseudoperfect_of_dvd_of_not_deficient {K M n : ℕ}
    (hK : ∀ m : ℕ, Odd m → m.primeFactors.card < K → ¬ m.Weird)
    (hMo : Odd M) (hM : ¬ M.Deficient) (hMK : M.primeFactors.card < K)
    (hd : M ∣ n) (hn : n ≠ 0) : n.Pseudoperfect := by
  have hM0 : M ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  obtain ⟨m, hm, hnd, -⟩ := exists_dvd_primitive hM0 hM
  have hm0 : m ≠ 0 := by rintro rfl; exact hM0 (zero_dvd_iff.mp hm)
  have hmK : m.primeFactors.card < K :=
    lt_of_le_of_lt (card_le_card (primeFactors_mono hm hM0)) hMK
  have hmp : m.Pseudoperfect := by
    by_contra hc
    exact hK m (Odd.of_dvd_nat hMo hm) hmK
      ⟨abundant_of_not_deficient_of_not_pseudoperfect hm0 hnd hc, hc⟩
  exact Pseudoperfect.of_dvd hmp (hm.trans hd) hn

end Erdos470Research
