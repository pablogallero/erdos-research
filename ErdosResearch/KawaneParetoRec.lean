module

public import Mathlib
public import ErdosResearch.KawanePareto

@[expose] public section

/-!
# Erdős Problem 470: an abstract model of Kawane's Pareto recursion (`find_minA_fixed` / `enum_pareto`)

See `notes/kawane-v3-review.md` (sessions 182, 208, 209 and 210) and Kawane, *Erdős #470, ω ≥ 7*, Zenodo record 24995153 (v3),
`scripts/verify_part1_opan6_full.cpp`, lines 921–991 (`find_minA_fixed`) and 996–1145 (`enum_pareto`).

Inside a sliver, a family is a list of prime positions. A position is either *fixed* (one exponent) or a *ray*
(exponents `emin + step·k`). The last position is the sixth prime, a ray with `emin = 1, step = 1`. A member has value
`∏ f_i(e_i)`, with `f_i(e) = I(p_i^e)` (abundancy index), and it is *abundant* when the value is `> 2`.

* `F ps cur` models `find_minA_fixed`: the least value `> 2` among the completions (times `cur`), or `none`.
  At a ray it first sends the exponent to infinity (factor `L = p/(p-1)`). That recursive call gives `sub`. Then it
  stops at `khi`, the first `k` with `sub / L · f(emin + step·k) > 2`. This is `min_e_for_A`: `KawanePareto.code_test_iff`
  and `KawanePareto.abundancyIndex_prime_pow_mul_eq` show that their integer test is exactly this inequality.
* `E ps cur` models `enum_pareto`: the list of leaves, with the same `khi` bounds.

At the last position, the generic ray rule records exactly one leaf: the least `e6` with value `> 2`. That is what
the C++ does at `idx == 5`.

`F` and `E` leave out the code's early cuts: `cur · suf_inf ≤ 2 → return`, `nxt ≥ 2 → return` at positions `< 5`
(l. 941, 981), the loop `break` and the l. 1039 prefix test. `Fc` and `Ec` put them back, and `Fc_eq` / `Ec_eq` prove
that under the code's entry condition `ub_rat < 2` (l. 1188) they change nothing. This includes the worry of session 209,
a cut inside the call at infinity followed by `!sf → return` (l. 1109). Still not modelled: the branch `c_inf ≥ 2` of a
ray (never taken under the entry condition, by `cut_invariant`), the 160/200/250 caps and the 500 000 budget (they only
make the code give up, i.e. `UNRES`, and their run had `UNRES = 0`), and the 768-bit arithmetic.

Main results (positions only need `Pos.Good`: `0 < f`, `f ≤ L`, `f` monotone, and `f` gets arbitrarily close to `L`
along each ray):

* `F_spec`: `F ps cur` is *exactly* the minimum. When it returns `some v`, then `v` is the value of an abundant member.
  Every abundant member has value `≥ v`, and `F` returns `some` as soon as one abundant member exists.
* `E_mem`: every leaf is an abundant member.
* `E_complete`: every abundant member is componentwise `≥` some leaf. So, inside the family, it is a multiple of a leaf,
  and a pseudoperfect leaf covers it. This is the soundness of their Pareto enumeration: stopping each ray at `khi`
  loses no abundant member.
* `F_eq_none_of_ub`, `E_eq_nil_of_ub`: when `cur · ub ≤ 2` (the code's `cur · suf_inf ≤ 2 → return`), the model finds
  nothing either, so leaving that pruning out changes nothing.
* `cut_invariant`: the s209 argument for the early cuts. If `cur · ub < 2` over the positions before the sixth prime,
  every product the code compares with `2` there is `< 2`, and this passes to the recursive calls. So those cuts never
  fire. (Factors `≥ 1`: `primePos_one_le`.)
* `primePos_good`: real positions (`f e = I(p^e)`, `L = p/(p-1)`, rays with `step ≥ 1`) satisfy `Pos.Good`. This uses
  the closed form `I(p^e) = L · (1 - p^-(e+1))`.
* `Fc_eq`, `Ec_eq`: the code's early cuts put back (`nxt ≥ 2`, the loop `break`, the l. 1039 prefix test, the
  `suf_inf` return). Under the entry condition, `find_minA_fixed` and `enum_pareto` with their cuts (`Fc`, `Ec`) return
  exactly `F` and `E`.
* `pareto_sound`: the same result for numbers. Over distinct primes, every abundant member `N` is a multiple of an
  abundant leaf. `pareto_sound_code`: the same for the leaves of `Ec` (the code with its cuts), given the entry condition.
-/

namespace Erdos470Research.KawaneParetoRec

open scoped ArithmeticFunction.sigma

/-- The kind of a position: a fixed exponent, or a ray `emin + step·k`. -/
inductive Kind where
  | fixed (e : ℕ)
  | ray (emin step : ℕ)

/-- A prime position of a sliver family: `f e` is the abundancy index of `p^e`, `L = p/(p-1)` its limit. -/
structure Pos where
  f : ℕ → ℚ
  L : ℚ
  kind : Kind

/-- The exponents a position allows. -/
def Pos.Allowed (P : Pos) (e : ℕ) : Prop :=
  match P.kind with
  | .fixed e0 => e = e0
  | .ray emin step => ∃ k, e = emin + step * k

/-- What the proofs need from a position (true for `f e = I(p^e)`, `L = p/(p-1)` and `step ≥ 1`). -/
structure Pos.Good (P : Pos) : Prop where
  pos : ∀ e, 0 < P.f e
  le_L : ∀ e, P.f e ≤ P.L
  mono : Monotone P.f
  approach : ∀ emin step, P.kind = .ray emin step → ∀ c < P.L, ∃ k, c < P.f (emin + step * k)

/-- The value of a member: `∏ f_i(e_i)`. -/
def val : List Pos → List ℕ → ℚ
  | P :: ps, e :: es => P.f e * val ps es
  | _, _ => 1

/-- `es` is a member of the family `ps` (one allowed exponent per position). -/
def Mem : List Pos → List ℕ → Prop
  | [], [] => True
  | P :: ps, e :: es => P.Allowed e ∧ Mem ps es
  | _, _ => False

/-- Minimum of two optional values (`none` = nothing found). -/
def omin : Option ℚ → Option ℚ → Option ℚ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)

/-- `foldMin g n`: the minimum of the values `g k`, `k < n`, that are `some`. -/
def foldMin (g : ℕ → Option ℚ) : ℕ → Option ℚ
  | 0 => none
  | n + 1 => omin (foldMin g n) (g n)

open Classical in
/-- `min_e_for_A`: the first `k` with `sub / L · f(emin + step·k) > 2` (junk `0` if there is none). -/
noncomputable def khi (P : Pos) (emin step : ℕ) (sub : ℚ) : ℕ :=
  if h : ∃ k, 2 < sub / P.L * P.f (emin + step * k) then Nat.find h else 0

/-- Model of `find_minA_fixed`: the least value `> 2` of `cur · val ps es` over the members `es`, with each ray
stopped at its nested bound `khi`. -/
noncomputable def F : List Pos → ℚ → Option ℚ
  | [], cur => if 2 < cur then some cur else none
  | P :: ps, cur =>
    match P.kind with
    | .fixed e => F ps (cur * P.f e)
    | .ray emin step =>
      match F ps (cur * P.L) with
      | none => none
      | some sub => foldMin (fun k => F ps (cur * P.f (emin + step * k))) (khi P emin step sub + 1)

/-- Model of `enum_pareto`: the leaves (exponent lists), with each ray stopped at the same bound `khi`. -/
noncomputable def E : List Pos → ℚ → List (List ℕ)
  | [], cur => if 2 < cur then [[]] else []
  | P :: ps, cur =>
    match P.kind with
    | .fixed e => (E ps (cur * P.f e)).map (e :: ·)
    | .ray emin step =>
      match F ps (cur * P.L) with
      | none => []
      | some sub => (List.range (khi P emin step sub + 1)).flatMap
          (fun k => (E ps (cur * P.f (emin + step * k))).map ((emin + step * k) :: ·))

/-! ### Small lemmas -/

theorem omin_eq_some {a b : Option ℚ} {v : ℚ} (h : omin a b = some v) : a = some v ∨ b = some v := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [omin, Option.some.injEq, reduceCtorEq] at h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h])
  · rcases min_choice a b with hm | hm
    · exact Or.inl (by rw [← h, hm])
    · exact Or.inr (by rw [← h, hm])

theorem omin_le_left {a b : Option ℚ} {w : ℚ} (h : a = some w) : ∃ v, omin a b = some v ∧ v ≤ w := by
  subst h
  rcases b with _ | b
  · exact ⟨w, rfl, le_rfl⟩
  · exact ⟨min w b, rfl, min_le_left _ _⟩

theorem omin_le_right {a b : Option ℚ} {w : ℚ} (h : b = some w) : ∃ v, omin a b = some v ∧ v ≤ w := by
  subst h
  rcases a with _ | a
  · exact ⟨w, rfl, le_rfl⟩
  · exact ⟨min a w, rfl, min_le_right _ _⟩

theorem foldMin_eq_some {g : ℕ → Option ℚ} : ∀ {n : ℕ} {v : ℚ}, foldMin g n = some v → ∃ k < n, g k = some v
  | 0, v, h => by simp [foldMin] at h
  | n + 1, v, h => by
    rcases omin_eq_some h with h | h
    · obtain ⟨k, hk, hg⟩ := foldMin_eq_some h
      exact ⟨k, by omega, hg⟩
    · exact ⟨n, by omega, h⟩

theorem foldMin_le {g : ℕ → Option ℚ} {w : ℚ} :
    ∀ {n k : ℕ}, k < n → g k = some w → ∃ v, foldMin g n = some v ∧ v ≤ w
  | 0, k, hk, _ => by omega
  | n + 1, k, hk, hg => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · obtain ⟨v, hv, hvw⟩ := foldMin_le hk hg
      obtain ⟨v', hv', hv'v⟩ := omin_le_left (b := g n) hv
      exact ⟨v', hv', hv'v.trans hvw⟩
    · subst hk
      exact omin_le_right hg

theorem val_pos : ∀ {ps : List Pos}, (∀ P ∈ ps, P.Good) → ∀ es, 0 < val ps es
  | [], _, es => by cases es <;> simp [val]
  | P :: ps, h, [] => by simp [val]
  | P :: ps, h, e :: es => by
    simp only [val]
    exact mul_pos ((h P List.mem_cons_self).pos e)
      (val_pos (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) es)

theorem Pos.Good.L_pos {P : Pos} (hP : P.Good) : 0 < P.L := (hP.pos 0).trans_le (hP.le_L 0)

/-- The bound `khi` works: with `sub = cur · L · val R > 2` (the minimum at infinity, reached at `R`), the member with
the ray at `khi` and the rest `R` is abundant. -/
theorem khi_spec {P : Pos} (hP : P.Good) {emin step : ℕ} (hk : P.kind = .ray emin step) {cur vR sub : ℚ}
    (hcur : 0 < cur) (hvR : 0 < vR) (hsub : sub = cur * P.L * vR) (h2 : 2 < sub) :
    2 < cur * P.f (emin + step * khi P emin step sub) * vR := by
  have hL := hP.L_pos
  have hcv : 0 < cur * vR := mul_pos hcur hvR
  have hdiv : sub / P.L = cur * vR := by rw [hsub]; field_simp
  have hex : ∃ k, 2 < sub / P.L * P.f (emin + step * k) := by
    have hc : 2 / (cur * vR) < P.L := by
      rw [div_lt_iff₀ hcv]; nlinarith
    obtain ⟨k, hk'⟩ := hP.approach emin step hk _ hc
    refine ⟨k, ?_⟩
    rw [hdiv]
    rw [div_lt_iff₀ hcv] at hk'
    linarith
  have hspec := Nat.find_spec hex
  have hkhi : khi P emin step sub = Nat.find hex := by
    unfold khi
    split_ifs
    rfl
  rw [hkhi]
  generalize Nat.find hex = K at hspec ⊢
  rw [hdiv] at hspec
  linarith

/-! ### `find_minA_fixed` computes the exact minimum -/

/-- `F ps cur` is the least value `> 2` of `cur · val ps es` over the members `es`: when it is `some v`, `v` is reached by an
abundant member. Every abundant member has value `≥ v`, and `F` is `some` as soon as one abundant member exists. -/
theorem F_spec : ∀ (ps : List Pos), (∀ P ∈ ps, P.Good) → ∀ cur : ℚ, 0 < cur →
    (∀ v, F ps cur = some v → ∃ es, Mem ps es ∧ v = cur * val ps es ∧ 2 < v) ∧
    (∀ es, Mem ps es → 2 < cur * val ps es → ∃ v, F ps cur = some v ∧ v ≤ cur * val ps es)
  | [], _, cur, _ => by
    refine ⟨fun v hv => ?_, fun es hes h2 => ?_⟩
    · simp only [F] at hv
      split_ifs at hv with h
      · simp only [Option.some.injEq] at hv
        exact ⟨[], trivial, by simp [val, hv], hv ▸ h⟩
    · cases es with
      | nil =>
        simp only [val, mul_one] at h2 ⊢
        exact ⟨cur, by simp [F, h2], le_rfl⟩
      | cons e es => exact hes.elim
  | P :: ps, hgood, cur, hcur => by
    have hP : P.Good := hgood P List.mem_cons_self
    have hps : ∀ Q ∈ ps, Q.Good := fun Q hQ => hgood Q (List.mem_cons_of_mem _ hQ)
    have IH := F_spec ps hps
    rcases hk : P.kind with e0 | ⟨emin, step⟩
    · -- fixed position
      have hF : F (P :: ps) cur = F ps (cur * P.f e0) := by simp only [F, hk]
      have hc' : 0 < cur * P.f e0 := mul_pos hcur (hP.pos e0)
      refine ⟨fun v hv => ?_, fun es hes h2 => ?_⟩
      · rw [hF] at hv
        obtain ⟨es, hes, hv', h2⟩ := (IH _ hc').1 v hv
        refine ⟨e0 :: es, ⟨by simp only [Pos.Allowed, hk], hes⟩, ?_, h2⟩
        simp only [val]; rw [hv']; ring
      · cases es with
        | nil => exact hes.elim
        | cons e es =>
          obtain ⟨he, hes⟩ := hes
          simp only [Pos.Allowed, hk] at he
          subst he
          simp only [val] at h2 ⊢
          rw [hF]
          rw [← mul_assoc] at h2 ⊢
          exact (IH _ hc').2 es hes h2
    · -- ray position
      have hL := hP.L_pos
      have hinf : 0 < cur * P.L := mul_pos hcur hL
      refine ⟨fun v hv => ?_, fun es hes h2 => ?_⟩
      · simp only [F, hk] at hv
        rcases hsub : F ps (cur * P.L) with _ | sub
        · rw [hsub] at hv; exact absurd hv (by simp)
        · rw [hsub] at hv
          simp only at hv
          obtain ⟨k, -, hg⟩ := foldMin_eq_some hv
          obtain ⟨es, hes, hv', h2⟩ := (IH _ (mul_pos hcur (hP.pos _))).1 v hg
          refine ⟨(emin + step * k) :: es, ⟨by simp only [Pos.Allowed, hk]; exact ⟨k, rfl⟩, hes⟩, ?_, h2⟩
          simp only [val]; rw [hv']; ring
      · cases es with
        | nil => exact hes.elim
        | cons e es =>
          obtain ⟨he, hes⟩ := hes
          simp only [Pos.Allowed, hk] at he
          obtain ⟨k0, rfl⟩ := he
          simp only [val] at h2 ⊢
          have hval := val_pos hps es
          rw [← mul_assoc] at h2 ⊢
          have h2' := h2
          -- the call at infinity finds `sub ≤ cur · L · val es`, reached at some `R`
          have h2inf : 2 < cur * P.L * val ps es := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.le_L (emin + step * k0)) hcur.le)
              hval.le
            linarith
          obtain ⟨sub, hsub, hsub_le⟩ := (IH _ hinf).2 es hes h2inf
          obtain ⟨R, hR, hsubR, hsub2⟩ := (IH _ hinf).1 sub hsub
          have hvR := val_pos hps R
          have hF : F (P :: ps) cur =
              foldMin (fun k => F ps (cur * P.f (emin + step * k))) (khi P emin step sub + 1) := by
            simp only [F, hk, hsub]
          rw [hF]
          rcases le_or_gt k0 (khi P emin step sub) with hk0 | hk0
          · obtain ⟨w, hw, hwle⟩ := (IH _ (mul_pos hcur (hP.pos _))).2 es hes h2'
            obtain ⟨v, hv, hvw⟩ := foldMin_le (g := fun k => F ps (cur * P.f (emin + step * k)))
              (show k0 < khi P emin step sub + 1 by omega) hw
            exact ⟨v, hv, hvw.trans hwle⟩
          · set K := khi P emin step sub with hKdef
            have hK2 := khi_spec hP hk hcur hvR hsubR hsub2
            rw [← hKdef] at hK2
            obtain ⟨w, hw, hwle⟩ := (IH _ (mul_pos hcur (hP.pos _))).2 R hR hK2
            obtain ⟨v, hv, hvw⟩ := foldMin_le (g := fun k => F ps (cur * P.f (emin + step * k)))
              (show K < K + 1 by omega) hw
            refine ⟨v, hv, ?_⟩
            have hRle : val ps R ≤ val ps es := by
              have : cur * P.L * val ps R ≤ cur * P.L * val ps es := by rw [← hsubR]; exact hsub_le
              exact le_of_mul_le_mul_left this hinf
            have hfle : P.f (emin + step * K) ≤ P.f (emin + step * k0) :=
              hP.mono (by have := Nat.mul_le_mul_left step hk0.le; omega)
            have hfpos := hP.pos (emin + step * K)
            have h1 : cur * P.f (emin + step * K) * val ps R ≤
                cur * P.f (emin + step * k0) * val ps es := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hfle hcur.le) hRle hvR.le
              exact (mul_pos hcur (hP.pos _)).le
            linarith

/-! ### `enum_pareto` loses no abundant member -/

/-- Every leaf is an abundant member. -/
theorem E_mem : ∀ (ps : List Pos) (cur : ℚ) (l : List ℕ), l ∈ E ps cur → Mem ps l ∧ 2 < cur * val ps l
  | [], cur, l, hl => by
    simp only [E] at hl
    split_ifs at hl with h
    · simp only [List.mem_singleton] at hl
      subst hl
      exact ⟨trivial, by simpa [val] using h⟩
    · simp at hl
  | P :: ps, cur, l, hl => by
    rcases hk : P.kind with e0 | ⟨emin, step⟩
    · simp only [E, hk, List.mem_map] at hl
      obtain ⟨l', hl', rfl⟩ := hl
      obtain ⟨hm, h2⟩ := E_mem ps _ l' hl'
      refine ⟨⟨by simp only [Pos.Allowed, hk], hm⟩, ?_⟩
      simp only [val]; rw [← mul_assoc]; exact h2
    · simp only [E, hk] at hl
      rcases hsub : F ps (cur * P.L) with _ | sub
      · rw [hsub] at hl; simp at hl
      · rw [hsub] at hl
        simp only [List.mem_flatMap, List.mem_map] at hl
        obtain ⟨k, -, l', hl', rfl⟩ := hl
        obtain ⟨hm, h2⟩ := E_mem ps _ l' hl'
        refine ⟨⟨by simp only [Pos.Allowed, hk]; exact ⟨k, rfl⟩, hm⟩, ?_⟩
        simp only [val]; rw [← mul_assoc]; exact h2

/-- Every abundant member is componentwise `≥` some leaf (so it is a multiple, inside the family, of a leaf). -/
theorem E_complete : ∀ (ps : List Pos), (∀ P ∈ ps, P.Good) → ∀ cur : ℚ, 0 < cur →
    ∀ es, Mem ps es → 2 < cur * val ps es → ∃ l ∈ E ps cur, List.Forall₂ (· ≤ ·) l es
  | [], _, cur, _, es, hes, h2 => by
    cases es with
    | nil =>
      simp only [val, mul_one] at h2
      exact ⟨[], by simp [E, h2], List.Forall₂.nil⟩
    | cons e es => exact hes.elim
  | P :: ps, hgood, cur, hcur, es, hes, h2 => by
    have hP : P.Good := hgood P List.mem_cons_self
    have hps : ∀ Q ∈ ps, Q.Good := fun Q hQ => hgood Q (List.mem_cons_of_mem _ hQ)
    cases es with
    | nil => exact hes.elim
    | cons e es =>
      obtain ⟨he, hes⟩ := hes
      simp only [val] at h2
      rw [← mul_assoc] at h2
      rcases hk : P.kind with e0 | ⟨emin, step⟩
      · simp only [Pos.Allowed, hk] at he
        subst he
        obtain ⟨l', hl', hle⟩ := E_complete ps hps _ (mul_pos hcur (hP.pos e)) es hes h2
        exact ⟨e :: l', by simp only [E, hk]; exact List.mem_map_of_mem hl', List.Forall₂.cons le_rfl hle⟩
      · simp only [Pos.Allowed, hk] at he
        obtain ⟨k0, rfl⟩ := he
        have hL := hP.L_pos
        have hinf : 0 < cur * P.L := mul_pos hcur hL
        have hval := val_pos hps es
        have h2' := h2
        have h2inf : 2 < cur * P.L * val ps es := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.le_L (emin + step * k0)) hcur.le)
            hval.le
          linarith
        obtain ⟨sub, hsub, hsub_le⟩ := (F_spec ps hps _ hinf).2 es hes h2inf
        obtain ⟨R, hR, hsubR, hsub2⟩ := (F_spec ps hps _ hinf).1 sub hsub
        have hvR := val_pos hps R
        have hE : E (P :: ps) cur = (List.range (khi P emin step sub + 1)).flatMap
            (fun k => (E ps (cur * P.f (emin + step * k))).map ((emin + step * k) :: ·)) := by
          simp only [E, hk, hsub]
        rw [hE]
        rcases le_or_gt k0 (khi P emin step sub) with hk0 | hk0
        · obtain ⟨l', hl', hle⟩ := E_complete ps hps _ (mul_pos hcur (hP.pos _)) es hes h2'
          refine ⟨(emin + step * k0) :: l', ?_, List.Forall₂.cons le_rfl hle⟩
          exact List.mem_flatMap.2 ⟨k0, List.mem_range.2 (by omega), List.mem_map_of_mem hl'⟩
        · set K := khi P emin step sub with hKdef
          have hK2 := khi_spec hP hk hcur hvR hsubR hsub2
          rw [← hKdef] at hK2
          have hRle : val ps R ≤ val ps es := by
            have : cur * P.L * val ps R ≤ cur * P.L * val ps es := by rw [← hsubR]; exact hsub_le
            exact le_of_mul_le_mul_left this hinf
          have hfpos := hP.pos (emin + step * K)
          have h2K : 2 < cur * P.f (emin + step * K) * val ps es := by
            have : cur * P.f (emin + step * K) * val ps R ≤ cur * P.f (emin + step * K) * val ps es :=
              mul_le_mul_of_nonneg_left hRle (mul_pos hcur hfpos).le
            linarith
          obtain ⟨l', hl', hle⟩ := E_complete ps hps _ (mul_pos hcur hfpos) es hes h2K
          refine ⟨(emin + step * K) :: l', ?_, List.Forall₂.cons ?_ hle⟩
          · exact List.mem_flatMap.2 ⟨K, List.mem_range.2 (by omega), List.mem_map_of_mem hl'⟩
          · have := Nat.mul_le_mul_left step hk0.le; omega

/-! ### The pruning `cur · suf_inf ≤ 2 → return` changes nothing -/

/-- `ub ps`: the product over the positions of `f e` (fixed) or `L` (ray); the code's `suf_inf`. -/
noncomputable def ub : List Pos → ℚ
  | [] => 1
  | P :: ps => (match P.kind with | .fixed e => P.f e | .ray _ _ => P.L) * ub ps

theorem val_le_ub : ∀ {ps : List Pos}, (∀ P ∈ ps, P.Good) → ∀ {es : List ℕ}, Mem ps es → val ps es ≤ ub ps
  | [], _, es, hes => by
    cases es with
    | nil => simp [val, ub]
    | cons e es => exact hes.elim
  | P :: ps, hgood, es, hes => by
    have hP : P.Good := hgood P List.mem_cons_self
    have hps : ∀ Q ∈ ps, Q.Good := fun Q hQ => hgood Q (List.mem_cons_of_mem _ hQ)
    cases es with
    | nil => exact hes.elim
    | cons e es =>
      obtain ⟨he, hes⟩ := hes
      have ih := val_le_ub hps hes
      have hv := val_pos hps es
      simp only [val, ub]
      rcases hk : P.kind with e0 | ⟨emin, step⟩
      · simp only [Pos.Allowed, hk] at he
        subst he
        exact mul_le_mul_of_nonneg_left ih (hP.pos e).le
      · exact mul_le_mul (hP.le_L e) ih hv.le hP.L_pos.le

/-- If `cur · ub ≤ 2`, no member is abundant: `F` is `none` (so the code's early return agrees with the model). -/
theorem F_eq_none_of_ub {ps : List Pos} (hgood : ∀ P ∈ ps, P.Good) {cur : ℚ} (hcur : 0 < cur)
    (h : cur * ub ps ≤ 2) : F ps cur = none := by
  rcases hF : F ps cur with _ | v
  · rfl
  · obtain ⟨es, hes, hv, h2⟩ := (F_spec ps hgood cur hcur).1 v hF
    have := mul_le_mul_of_nonneg_left (val_le_ub hgood hes) hcur.le
    linarith

/-- If `cur · ub ≤ 2`, there is no leaf. -/
theorem E_eq_nil_of_ub {ps : List Pos} (hgood : ∀ P ∈ ps, P.Good) {cur : ℚ} (hcur : 0 ≤ cur)
    (h : cur * ub ps ≤ 2) : E ps cur = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro l hl
  obtain ⟨hm, h2⟩ := E_mem ps cur l hl
  have := mul_le_mul_of_nonneg_left (val_le_ub hgood hm) hcur
  linarith

/-- `ub ps ≥ 1` when every factor is `≥ 1` (true for abundancy indices). -/
theorem one_le_ub : ∀ {ps : List Pos}, (∀ P ∈ ps, P.Good) → (∀ P ∈ ps, ∀ e, 1 ≤ P.f e) → 1 ≤ ub ps
  | [], _, _ => by simp [ub]
  | P :: ps, hgood, h1 => by
    have hP : P.Good := hgood P List.mem_cons_self
    have ih := one_le_ub (fun Q hQ => hgood Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => h1 Q (List.mem_cons_of_mem _ hQ))
    have hf : 1 ≤ (match P.kind with | .fixed e => P.f e | .ray _ _ => P.L) := by
      rcases P.kind with e0 | ⟨emin, step⟩
      · exact h1 P List.mem_cons_self e0
      · exact (h1 P List.mem_cons_self 0).trans (hP.le_L 0)
    simp only [ub]
    nlinarith

/-- **The invariant behind the early cuts** (s209, paper argument). Write the positions before the sixth prime as
`P :: pre`. If `cur · ub (P :: pre) < 2` (the code enters the sliver with `ub_rat < 2`, l. 1188), then every product the
code compares with `2` at this position is `< 2`: `cur · f e` for each allowed `e`, and `cur · L` at a ray. So the cuts
`nxt ≥ 2` (l. 941, 981) and the branch `c_inf ≥ 2` never fire. The invariant also passes to every recursive call
(`cur · f e` and `cur · L` with the rest `pre`). -/
theorem cut_invariant {P : Pos} {pre : List Pos} (hP : P.Good) (hgood : ∀ Q ∈ pre, Q.Good)
    (h1 : ∀ Q ∈ pre, ∀ e, 1 ≤ Q.f e) {cur : ℚ} (hcur : 0 ≤ cur) (h : cur * ub (P :: pre) < 2)
    {e : ℕ} (he : P.Allowed e) :
    (cur * P.f e * ub pre < 2 ∧ cur * P.f e < 2) ∧
      ∀ emin step, P.kind = .ray emin step → cur * P.L * ub pre < 2 ∧ cur * P.L < 2 := by
  have hub := one_le_ub hgood h1
  have hfe : 0 ≤ cur * P.f e := mul_nonneg hcur (hP.pos e).le
  have hcL : 0 ≤ cur * P.L := mul_nonneg hcur hP.L_pos.le
  rcases hk : P.kind with e0 | ⟨emin, step⟩
  · simp only [ub, hk] at h
    simp only [Pos.Allowed, hk] at he
    subst he
    have hA : cur * P.f e * ub pre < 2 := by rw [← mul_assoc] at h; exact h
    refine ⟨⟨hA, by nlinarith⟩, fun _ _ h' => by simp at h'⟩
  · simp only [ub, hk] at h
    have hB : cur * P.L * ub pre < 2 := by rw [← mul_assoc] at h; exact h
    have hle : cur * P.f e * ub pre ≤ cur * P.L * ub pre :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.le_L e) hcur) (by linarith)
    refine ⟨⟨by linarith, by nlinarith⟩, fun _ _ _ => ⟨hB, by nlinarith⟩⟩


/-! ### The early cuts, put back: `Fc` (with the cuts) equals `F` under the entry condition -/

/-- `foldMin` with the code's early exit: `g k` counts only if no `stop k'` fired for `k' ≤ k`. -/
def foldMinCut (stop : ℕ → Bool) (g : ℕ → Option ℚ) : ℕ → Option ℚ
  | 0 => none
  | n + 1 => if (List.range (n + 1)).any stop then foldMinCut stop g n else omin (foldMinCut stop g n) (g n)

theorem foldMinCut_eq {stop : ℕ → Bool} {g g' : ℕ → Option ℚ} :
    ∀ {n : ℕ}, (∀ k < n, stop k = false) → (∀ k < n, g k = g' k) → foldMinCut stop g n = foldMin g' n
  | 0, _, _ => rfl
  | n + 1, hs, hg => by
    have hany : (List.range (n + 1)).any stop = false := by
      rw [List.any_eq_false]
      intro k hk
      rw [List.mem_range] at hk
      simp [hs k hk]
    simp only [foldMinCut, foldMin, hany, Bool.false_eq_true, ↓reduceIte]
    rw [foldMinCut_eq (fun k hk => hs k (by omega)) (fun k hk => hg k (by omega)), hg n (by omega)]

open Classical in
/-- `find_minA_fixed` WITH its early cuts: `cur · suf_inf ≤ 2 → return`; at a position before the sixth prime,
`nxt ≥ 2 → return` (fixed, l. 941) and the loop exit `nxt ≥ 2` (ray, l. 981); the branch `c_inf ≥ 2` is not modelled
(it returns `none` here) because it is never taken under the entry condition. -/
noncomputable def Fc : List Pos → ℚ → Option ℚ
  | [], cur => if 2 < cur then some cur else none
  | P :: ps, cur =>
    if cur * ub (P :: ps) ≤ 2 then none else
    match P.kind with
    | .fixed e => if ps ≠ [] ∧ 2 ≤ cur * P.f e then none else Fc ps (cur * P.f e)
    | .ray emin step =>
      if ps ≠ [] ∧ 2 ≤ cur * P.L then none else
      match Fc ps (cur * P.L) with
      | none => none
      | some sub => foldMinCut (fun k => decide (ps ≠ [] ∧ 2 ≤ cur * P.f (emin + step * k)))
          (fun k => Fc ps (cur * P.f (emin + step * k))) (khi P emin step sub + 1)

theorem Fc_nil (cur : ℚ) : Fc [] cur = F [] cur := by simp only [Fc, F]

theorem F_fixed_eq {P : Pos} {ps : List Pos} {e : ℕ} (hk : P.kind = .fixed e) (cur : ℚ) :
    F (P :: ps) cur = F ps (cur * P.f e) := by simp only [F, hk]

theorem F_ray_eq {P : Pos} {ps : List Pos} {emin step : ℕ} (hk : P.kind = .ray emin step) (cur : ℚ) :
    F (P :: ps) cur = match F ps (cur * P.L) with
      | none => none
      | some sub => foldMin (fun k => F ps (cur * P.f (emin + step * k))) (khi P emin step sub + 1) := by
  simp only [F, hk]

theorem Fc_ub_eq {P : Pos} {ps : List Pos} {cur : ℚ} (hub : cur * ub (P :: ps) ≤ 2) : Fc (P :: ps) cur = none := by
  simp only [Fc]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hub)]

theorem Fc_fixed_eq {P : Pos} {ps : List Pos} {e : ℕ} {cur : ℚ} (hub : ¬ cur * ub (P :: ps) ≤ 2)
    (hk : P.kind = .fixed e) (hcut : ¬ (ps ≠ [] ∧ 2 ≤ cur * P.f e)) : Fc (P :: ps) cur = Fc ps (cur * P.f e) := by
  simp only [Fc]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hub)]
  simp only [hk]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]

theorem Fc_ray_eq {P : Pos} {ps : List Pos} {emin step : ℕ} {cur : ℚ} (hub : ¬ cur * ub (P :: ps) ≤ 2)
    (hk : P.kind = .ray emin step) (hcut : ¬ (ps ≠ [] ∧ 2 ≤ cur * P.L)) :
    Fc (P :: ps) cur = match Fc ps (cur * P.L) with
      | none => none
      | some sub => foldMinCut (fun k => decide (ps ≠ [] ∧ 2 ≤ cur * P.f (emin + step * k)))
          (fun k => Fc ps (cur * P.f (emin + step * k))) (khi P emin step sub + 1) := by
  simp only [Fc]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hub)]
  simp only [hk]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]

/-- **The cuts change nothing.** If `cur · ub < 2` over the positions before the sixth prime (`ps.dropLast`; this is
the code's entry condition `ub_rat < 2`, l. 1188, at the top call), then `find_minA_fixed` with its cuts (`Fc`) returns
exactly what the model `F` returns. -/
theorem Fc_eq : ∀ (ps : List Pos), (∀ P ∈ ps, P.Good) → (∀ P ∈ ps, ∀ e, 1 ≤ P.f e) → ∀ cur : ℚ, 0 < cur →
    cur * ub ps.dropLast < 2 → Fc ps cur = F ps cur
  | [], _, _, cur, _, _ => Fc_nil cur
  | P :: ps, hgood, h1, cur, hcur, hinv => by
    have hP : P.Good := hgood P List.mem_cons_self
    have hps : ∀ Q ∈ ps, Q.Good := fun Q hQ => hgood Q (List.mem_cons_of_mem _ hQ)
    have h1s : ∀ Q ∈ ps, ∀ e, 1 ≤ Q.f e := fun Q hQ => h1 Q (List.mem_cons_of_mem _ hQ)
    by_cases hub : cur * ub (P :: ps) ≤ 2
    · rw [F_eq_none_of_ub hgood hcur hub, Fc_ub_eq hub]
    rcases ps with _ | ⟨Q, qs⟩
    · -- `P` is the sixth prime: no cut applies
      have hnil : ∀ x : Prop, ¬ (([] : List Pos) ≠ [] ∧ x) := fun x h => h.1 rfl
      rcases hk : P.kind with e0 | ⟨emin, step⟩
      · rw [Fc_fixed_eq hub hk (hnil _), F_fixed_eq hk, Fc_nil]
      · rw [Fc_ray_eq hub hk (hnil _), F_ray_eq hk, Fc_nil]
        cases F [] (cur * P.L) with
        | none => rfl
        | some sub =>
          exact foldMinCut_eq (fun k _ => decide_eq_false (hnil _)) (fun k _ => Fc_nil _)
    · -- a position before the sixth prime: the invariant holds and passes down
      have hdl : (P :: Q :: qs).dropLast = P :: (Q :: qs).dropLast := rfl
      rw [hdl] at hinv
      have hpre : ∀ R ∈ (Q :: qs).dropLast, R.Good := fun R hR => hps R (List.dropLast_subset _ hR)
      have h1pre : ∀ R ∈ (Q :: qs).dropLast, ∀ e, 1 ≤ R.f e := fun R hR => h1s R (List.dropLast_subset _ hR)
      rcases hk : P.kind with e0 | ⟨emin, step⟩
      · have he0 : P.Allowed e0 := by simp only [Pos.Allowed, hk]
        obtain ⟨⟨hA, hB⟩, -⟩ := cut_invariant hP hpre h1pre hcur.le hinv he0
        have hcut : ¬ ((Q :: qs) ≠ [] ∧ 2 ≤ cur * P.f e0) := fun h => by linarith [h.2]
        rw [Fc_fixed_eq hub hk hcut, F_fixed_eq hk]
        exact Fc_eq (Q :: qs) hps h1s _ (mul_pos hcur (hP.pos e0)) hA
      · have he : ∀ k, P.Allowed (emin + step * k) := fun k => by
          simp only [Pos.Allowed, hk]; exact ⟨k, rfl⟩
        obtain ⟨-, hray⟩ := cut_invariant hP hpre h1pre hcur.le hinv (he 0)
        obtain ⟨hC, hD⟩ := hray emin step hk
        have hcut : ¬ ((Q :: qs) ≠ [] ∧ 2 ≤ cur * P.L) := fun h => by linarith [h.2]
        rw [Fc_ray_eq hub hk hcut, F_ray_eq hk, Fc_eq (Q :: qs) hps h1s _ (mul_pos hcur hP.L_pos) hC]
        cases F (Q :: qs) (cur * P.L) with
        | none => rfl
        | some sub =>
          apply foldMinCut_eq
          · intro k _
            obtain ⟨⟨_, hk2⟩, -⟩ := cut_invariant hP hpre h1pre hcur.le hinv (he k)
            exact decide_eq_false (fun h => by linarith [h.2])
          · intro k _
            obtain ⟨⟨hk1, _⟩, -⟩ := cut_invariant hP hpre h1pre hcur.le hinv (he k)
            exact Fc_eq (Q :: qs) hps h1s _ (mul_pos hcur (hP.pos _)) hk1

open Classical in
/-- `enum_pareto` WITH its early cuts: `cur · suf_inf ≤ 2 → return`; `nxt ≥ 2 → return` at a fixed position before the
sixth prime; at a ray, the loop `break` at `nxt ≥ 2`; at the sixth prime, the prefix test of l. 1039 (the five-prime part
non-deficient ⇒ no leaf); the branch `c_inf ≥ 2` is not modelled (never taken under the entry condition). The bound
`khi` comes from `Fc`, i.e. from `find_minA_fixed` with its cuts, as in the code. -/
noncomputable def Ec : List Pos → ℚ → List (List ℕ)
  | [], cur => if 2 < cur then [[]] else []
  | P :: ps, cur =>
    if cur * ub (P :: ps) ≤ 2 then [] else
    match P.kind with
    | .fixed e => if ps ≠ [] ∧ 2 ≤ cur * P.f e then [] else (Ec ps (cur * P.f e)).map (e :: ·)
    | .ray emin step =>
      if ps = [] ∧ 2 ≤ cur then [] else
      if ps ≠ [] ∧ 2 ≤ cur * P.L then [] else
      match Fc ps (cur * P.L) with
      | none => []
      | some sub => ((List.range (khi P emin step sub + 1)).takeWhile
            (fun k => !decide (ps ≠ [] ∧ 2 ≤ cur * P.f (emin + step * k)))).flatMap
          (fun k => (Ec ps (cur * P.f (emin + step * k))).map ((emin + step * k) :: ·))

theorem Ec_nil (cur : ℚ) : Ec [] cur = E [] cur := by simp only [Ec, E]

theorem E_fixed_eq {P : Pos} {ps : List Pos} {e : ℕ} (hk : P.kind = .fixed e) (cur : ℚ) :
    E (P :: ps) cur = (E ps (cur * P.f e)).map (e :: ·) := by simp only [E, hk]

theorem E_ray_eq {P : Pos} {ps : List Pos} {emin step : ℕ} (hk : P.kind = .ray emin step) (cur : ℚ) :
    E (P :: ps) cur = match F ps (cur * P.L) with
      | none => []
      | some sub => (List.range (khi P emin step sub + 1)).flatMap
          (fun k => (E ps (cur * P.f (emin + step * k))).map ((emin + step * k) :: ·)) := by
  simp only [E, hk]

theorem Ec_ub_eq {P : Pos} {ps : List Pos} {cur : ℚ} (hub : cur * ub (P :: ps) ≤ 2) : Ec (P :: ps) cur = [] := by
  simp only [Ec]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hub)]

theorem Ec_fixed_eq {P : Pos} {ps : List Pos} {e : ℕ} {cur : ℚ} (hub : ¬ cur * ub (P :: ps) ≤ 2)
    (hk : P.kind = .fixed e) (hcut : ¬ (ps ≠ [] ∧ 2 ≤ cur * P.f e)) :
    Ec (P :: ps) cur = (Ec ps (cur * P.f e)).map (e :: ·) := by
  simp only [Ec]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hub)]
  simp only [hk]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]

theorem Ec_ray_eq {P : Pos} {ps : List Pos} {emin step : ℕ} {cur : ℚ} (hub : ¬ cur * ub (P :: ps) ≤ 2)
    (hk : P.kind = .ray emin step) (hpre : ¬ (ps = [] ∧ 2 ≤ cur)) (hcut : ¬ (ps ≠ [] ∧ 2 ≤ cur * P.L)) :
    Ec (P :: ps) cur = match Fc ps (cur * P.L) with
      | none => []
      | some sub => ((List.range (khi P emin step sub + 1)).takeWhile
            (fun k => !decide (ps ≠ [] ∧ 2 ≤ cur * P.f (emin + step * k)))).flatMap
          (fun k => (Ec ps (cur * P.f (emin + step * k))).map ((emin + step * k) :: ·)) := by
  simp only [Ec]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hub)]
  simp only [hk]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hpre), ite_eq_right_of_eq_false _ _ (eq_false hcut)]

theorem flatMap_congr_range {n : ℕ} {f g : ℕ → List (List ℕ)} (h : ∀ k < n, f k = g k) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  apply List.flatMap_congr
  intro k hk
  exact h k (List.mem_range.1 hk)

/-- **The cuts change nothing in the enumeration either.** Under the entry condition (`cur · ub < 2` over the
positions before the sixth prime), `enum_pareto` with its cuts (`Ec`) returns exactly the leaves of the model `E`. -/
theorem Ec_eq : ∀ (ps : List Pos), (∀ P ∈ ps, P.Good) → (∀ P ∈ ps, ∀ e, 1 ≤ P.f e) → ∀ cur : ℚ, 0 < cur →
    cur * ub ps.dropLast < 2 → Ec ps cur = E ps cur
  | [], _, _, cur, _, _ => Ec_nil cur
  | P :: ps, hgood, h1, cur, hcur, hinv => by
    have hP : P.Good := hgood P List.mem_cons_self
    have hps : ∀ Q ∈ ps, Q.Good := fun Q hQ => hgood Q (List.mem_cons_of_mem _ hQ)
    have h1s : ∀ Q ∈ ps, ∀ e, 1 ≤ Q.f e := fun Q hQ => h1 Q (List.mem_cons_of_mem _ hQ)
    by_cases hub : cur * ub (P :: ps) ≤ 2
    · rw [E_eq_nil_of_ub hgood hcur.le hub, Ec_ub_eq hub]
    rcases ps with _ | ⟨Q, qs⟩
    · -- `P` is the sixth prime: only the prefix test applies, and it does not fire (`cur < 2`)
      have hnil : ∀ x : Prop, ¬ (([] : List Pos) ≠ [] ∧ x) := fun x h => h.1 rfl
      have hcur2 : cur < 2 := by simpa [ub] using hinv
      have hpre : ¬ (([] : List Pos) = [] ∧ 2 ≤ cur) := fun h => by linarith [h.2]
      rcases hk : P.kind with e0 | ⟨emin, step⟩
      · rw [Ec_fixed_eq hub hk (hnil _), E_fixed_eq hk, Ec_nil]
      · rw [Ec_ray_eq hub hk hpre (hnil _), E_ray_eq hk, Fc_nil]
        cases F [] (cur * P.L) with
        | none => rfl
        | some sub =>
          simp only
          rw [List.takeWhile_eq_self_iff.2 (fun k _ => by simp)]
          exact flatMap_congr_range (fun k _ => by rw [Ec_nil])
    · -- a position before the sixth prime: the invariant holds and passes down
      have hdl : (P :: Q :: qs).dropLast = P :: (Q :: qs).dropLast := rfl
      rw [hdl] at hinv
      have hpre' : ∀ R ∈ (Q :: qs).dropLast, R.Good := fun R hR => hps R (List.dropLast_subset _ hR)
      have h1pre : ∀ R ∈ (Q :: qs).dropLast, ∀ e, 1 ≤ R.f e := fun R hR => h1s R (List.dropLast_subset _ hR)
      rcases hk : P.kind with e0 | ⟨emin, step⟩
      · have he0 : P.Allowed e0 := by simp only [Pos.Allowed, hk]
        obtain ⟨⟨hA, hB⟩, -⟩ := cut_invariant hP hpre' h1pre hcur.le hinv he0
        have hcut : ¬ ((Q :: qs) ≠ [] ∧ 2 ≤ cur * P.f e0) := fun h => by linarith [h.2]
        rw [Ec_fixed_eq hub hk hcut, E_fixed_eq hk,
          Ec_eq (Q :: qs) hps h1s _ (mul_pos hcur (hP.pos e0)) hA]
      · have he : ∀ k, P.Allowed (emin + step * k) := fun k => by
          simp only [Pos.Allowed, hk]; exact ⟨k, rfl⟩
        obtain ⟨-, hray⟩ := cut_invariant hP hpre' h1pre hcur.le hinv (he 0)
        obtain ⟨hC, hD⟩ := hray emin step hk
        have hcut : ¬ ((Q :: qs) ≠ [] ∧ 2 ≤ cur * P.L) := fun h => by linarith [h.2]
        have hpre : ¬ ((Q :: qs) = [] ∧ 2 ≤ cur) := fun h => List.cons_ne_nil _ _ h.1
        rw [Ec_ray_eq hub hk hpre hcut, E_ray_eq hk, Fc_eq (Q :: qs) hps h1s _ (mul_pos hcur hP.L_pos) hC]
        cases F (Q :: qs) (cur * P.L) with
        | none => rfl
        | some sub =>
          simp only
          rw [List.takeWhile_eq_self_iff.2 (fun k _ => by
            obtain ⟨⟨_, hk2⟩, -⟩ := cut_invariant hP hpre' h1pre hcur.le hinv (he k)
            simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
            exact fun h => by linarith [h.2])]
          refine flatMap_congr_range (fun k _ => ?_)
          obtain ⟨⟨hk1, _⟩, -⟩ := cut_invariant hP hpre' h1pre hcur.le hinv (he k)
          rw [Ec_eq (Q :: qs) hps h1s _ (mul_pos hcur (hP.pos _)) hk1]

/-! ### The real positions: `f e = I(p^e)`, `L = p/(p-1)`, and the link to actual numbers -/

/-- The position of a prime `p` with kind `k`. -/
noncomputable def primePos (p : ℕ) (k : Kind) : Pos :=
  ⟨fun e => (p ^ e).abundancyIndex, (p : ℚ) / ((p : ℚ) - 1), k⟩

/-- `I(p^e) = p/(p-1) · (1 - 1/p^(e+1))`. -/
theorem abundancyIndex_prime_pow_closed {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).abundancyIndex = (p : ℚ) / ((p : ℚ) - 1) * (1 - 1 / (p : ℚ) ^ (e + 1)) := by
  have h := KawanePareto.abundancyIndex_prime_pow_mul_eq (e := e) (u := 1) hp (Nat.Prime.not_dvd_one hp)
  have h1 : (1 : ℕ).abundancyIndex = 1 := by simp [Nat.abundancyIndex]
  rw [mul_one, h1] at h
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpe : (0 : ℚ) < (p : ℚ) ^ (e + 1) := by positivity
  have hp0 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hI : (p ^ e).abundancyIndex = (p : ℚ) * ((p : ℚ) ^ (e + 1) - 1) / ((p : ℚ) ^ (e + 1) * ((p : ℚ) - 1)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]; linarith
  rw [hI]
  field_simp

/-- The real positions satisfy the hypotheses of the model (rays need `step ≥ 1`, as in the code: 2 for the five
primes, 1 for the sixth). -/
theorem primePos_good {p : ℕ} (hp : p.Prime) {k : Kind} (hk : ∀ emin step, k = .ray emin step → 1 ≤ step) :
    (primePos p k).Good where
  pos e := by
    show 0 < (p ^ e).abundancyIndex
    rw [KawaneDualBound.abundancyIndex_eq]
    have h1 : (0 : ℚ) < σ 1 (p ^ e) := by exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)
    have h2 : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hp.pos e
    exact div_pos h1 h2
  le_L e := (KawaneDualBound.abundancyIndex_prime_pow_lt hp e).le
  mono := monotone_nat_of_le_succ fun e =>
    Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow p (Nat.le_succ e))
  approach emin step hks c hc := by
    have hstep := hk emin step hks
    change c < (p : ℚ) / ((p : ℚ) - 1) at hc
    set L := (p : ℚ) / ((p : ℚ) - 1) with hL
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hLpos : 0 < L := div_pos (by linarith) (by linarith)
    have hδ : 0 < L - c := by linarith
    obtain ⟨j, hj⟩ := exists_nat_gt (L / (L - c))
    refine ⟨j, ?_⟩
    show c < (p ^ (emin + step * j)).abundancyIndex
    rw [abundancyIndex_prime_pow_closed hp, ← hL]
    set n := emin + step * j + 1
    have hjn : j ≤ n := by have := Nat.le_mul_of_pos_left j hstep; omega
    have hpow : (j : ℚ) < (p : ℚ) ^ n := by
      have : j < p ^ n := (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos hjn)
      exact_mod_cast this
    have hpn : (0 : ℚ) < (p : ℚ) ^ n := by positivity
    have h1 : L < (L - c) * (p : ℚ) ^ n := by
      rw [div_lt_iff₀ hδ] at hj; nlinarith
    have h2 : L / (p : ℚ) ^ n < L - c := by rw [div_lt_iff₀ hpn]; linarith
    have h3 : L * (1 - 1 / (p : ℚ) ^ n) = L - L / (p : ℚ) ^ n := by ring
    rw [h3]; linarith

/-- Real positions have factors `≥ 1`. -/
theorem primePos_one_le {p : ℕ} (hp : p.Prime) (k : Kind) (e : ℕ) : 1 ≤ (primePos p k).f e := by
  show 1 ≤ (p ^ e).abundancyIndex
  have h1 : (1 : ℕ).abundancyIndex = 1 := by simp [Nat.abundancyIndex]
  have := Nat.abundancyIndex_le_of_dvd (pow_ne_zero e hp.ne_zero) (one_dvd (p ^ e))
  rw [h1] at this
  exact this

/-- A family over a list of primes with their kinds. -/
noncomputable def fam : List ℕ → List Kind → List Pos
  | q :: qs, k :: ks => primePos q k :: fam qs ks
  | _, _ => []

/-- The number with exponents `es` over the primes `qs`. -/
def num : List ℕ → List ℕ → ℕ
  | q :: qs, e :: es => q ^ e * num qs es
  | _, _ => 1

theorem fam_good : ∀ {qs : List ℕ} {ks : List Kind}, (∀ q ∈ qs, q.Prime) →
    (∀ k ∈ ks, ∀ emin step, k = .ray emin step → 1 ≤ step) → ∀ P ∈ fam qs ks, P.Good
  | [], ks, _, _, P, hP => by simp [fam] at hP
  | q :: qs, [], _, _, P, hP => by simp [fam] at hP
  | q :: qs, k :: ks, hq, hk, P, hP => by
    simp only [fam, List.mem_cons] at hP
    rcases hP with rfl | hP
    · exact primePos_good (hq q List.mem_cons_self) (hk k List.mem_cons_self)
    · exact fam_good (fun r hr => hq r (List.mem_cons_of_mem _ hr)) (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) P hP

theorem not_dvd_num {q : ℕ} (hq : q.Prime) :
    ∀ {qs : List ℕ}, (∀ r ∈ qs, r.Prime) → q ∉ qs → ∀ es, ¬ q ∣ num qs es
  | [], _, _, es => by cases es <;> simpa [num] using Nat.Prime.not_dvd_one hq
  | r :: qs, _, _, [] => by simpa [num] using Nat.Prime.not_dvd_one hq
  | r :: qs, h, hn, e :: es => by
    simp only [num]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (h r List.mem_cons_self)).1 (hq.dvd_of_dvd_pow h1)
      exact hn (this ▸ List.mem_cons_self)
    · exact not_dvd_num hq (fun s hs => h s (List.mem_cons_of_mem _ hs))
        (fun hm => hn (List.mem_cons_of_mem _ hm)) es h1

/-- For distinct primes, `val` is the abundancy index of the number. -/
theorem val_fam : ∀ {qs : List ℕ} {ks : List Kind}, (∀ q ∈ qs, q.Prime) → qs.Nodup →
    ∀ {es : List ℕ}, Mem (fam qs ks) es → val (fam qs ks) es = (num qs es).abundancyIndex
  | [], ks, _, _, es, hes => by
    cases es with
    | nil => simp [fam, val, num, Nat.abundancyIndex]
    | cons e es => simp [fam, Mem] at hes
  | q :: qs, [], _, _, es, hes => by
    cases es with
    | nil => simp [fam, val, num, Nat.abundancyIndex]
    | cons e es => simp [fam, Mem] at hes
  | q :: qs, k :: ks, hq, hnd, es, hes => by
    cases es with
    | nil => simp [fam, Mem] at hes
    | cons e es =>
      simp only [fam, Mem] at hes
      obtain ⟨hqn, hnd'⟩ := List.nodup_cons.1 hnd
      have hq' : q.Prime := hq q List.mem_cons_self
      have hqs : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem _ hr)
      simp only [fam, val, num]
      rw [val_fam hqs hnd' hes.2, KawaneDualBound.abundancyIndex_mul
        (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq').2 (not_dvd_num hq' hqs hqn es)))]
      rfl

theorem num_dvd : ∀ {qs l es : List ℕ}, List.Forall₂ (· ≤ ·) l es → num qs l ∣ num qs es
  | [], l, es, _ => by cases l <;> cases es <;> simp [num]
  | q :: qs, [], [], .nil => dvd_rfl
  | q :: qs, a :: l, b :: es, .cons hab h => by
    simp only [num]; exact mul_dvd_mul (pow_dvd_pow q hab) (num_dvd h)

/-- **Soundness of Kawane's Pareto enumeration, in terms of numbers.** Over distinct primes, with fixed exponents and
rays of step `≥ 1`, every abundant member `N` of the family is a multiple of a leaf of `E` (the model of `enum_pareto`).
That leaf is itself an abundant member. So, when every leaf is pseudoperfect (which their code checks), every abundant
member is pseudoperfect, and stopping each ray at `khi` loses nothing. -/
theorem pareto_sound {qs : List ℕ} {ks : List Kind} (hq : ∀ q ∈ qs, q.Prime) (hnd : qs.Nodup)
    (hstep : ∀ k ∈ ks, ∀ emin step, k = .ray emin step → 1 ≤ step)
    {es : List ℕ} (hes : Mem (fam qs ks) es) (hab : (num qs es).Abundant) :
    ∃ l ∈ E (fam qs ks) 1, Mem (fam qs ks) l ∧ (num qs l).Abundant ∧ num qs l ∣ num qs es := by
  have hgood := fam_good hq hstep
  rw [Nat.abundant_iff_two_lt_abundancyIndex, ← val_fam hq hnd hes] at hab
  obtain ⟨l, hl, hle⟩ := E_complete _ hgood 1 one_pos es hes (by rw [one_mul]; exact hab)
  obtain ⟨hml, h2⟩ := E_mem _ 1 l hl
  refine ⟨l, hl, hml, ?_, num_dvd hle⟩
  rw [Nat.abundant_iff_two_lt_abundancyIndex, ← val_fam hq hnd hml]
  rwa [one_mul] at h2

theorem fam_one_le : ∀ {qs : List ℕ} {ks : List Kind}, (∀ q ∈ qs, q.Prime) → ∀ P ∈ fam qs ks, ∀ e, 1 ≤ P.f e
  | [], ks, _, P, hP => by simp [fam] at hP
  | q :: qs, [], _, P, hP => by simp [fam] at hP
  | q :: qs, k :: ks, hq, P, hP => by
    simp only [fam, List.mem_cons] at hP
    rcases hP with rfl | hP
    · exact primePos_one_le (hq q List.mem_cons_self) k
    · exact fam_one_le (fun r hr => hq r (List.mem_cons_of_mem _ hr)) P hP

/-- **The same, for the code with its cuts** (`Ec`). If the sliver is entered as in the code, with
`ub < 2` over the positions before the sixth prime (l. 1188), then every abundant member is a multiple of an abundant
leaf that `enum_pareto` with its early cuts records. -/
theorem pareto_sound_code {qs : List ℕ} {ks : List Kind} (hq : ∀ q ∈ qs, q.Prime) (hnd : qs.Nodup)
    (hstep : ∀ k ∈ ks, ∀ emin step, k = .ray emin step → 1 ≤ step)
    (hentry : ub (fam qs ks).dropLast < 2)
    {es : List ℕ} (hes : Mem (fam qs ks) es) (hab : (num qs es).Abundant) :
    ∃ l ∈ Ec (fam qs ks) 1, Mem (fam qs ks) l ∧ (num qs l).Abundant ∧ num qs l ∣ num qs es := by
  rw [Ec_eq _ (fam_good hq hstep) (fam_one_le hq) 1 one_pos (by rw [one_mul]; exact hentry)]
  exact pareto_sound hq hnd hstep hes hab

end Erdos470Research.KawaneParetoRec
