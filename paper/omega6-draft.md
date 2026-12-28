# DRAFT (not for publication): an independent verification, by exact search, of Kawane's bound ω ≥ 7 for odd weird numbers

> **Framing (Pablo, 2026-12-10; applied in session 205):** this is a **verification note** of Kawane's claim (Zenodo, 2026, §6), by an exact search with a
> different method, plus the state of the Lean formalisation of Kawane's five lemmas (all five have their mathematical content Lean-checked from their stated
> hypotheses, sessions 185–188: `ErdosResearch/KawaneCGE.lean`, `KawaneCGEPow.lean`, `KawaneModKill.lean`, `KawaneStability.lean`, `KawaneDualBound.lean`; not formalised:
> their hole bookkeeping, multi-ray combination, Pareto leaf enumeration, their C++ and its run; *session 210:* the bookkeeping, multi-ray combination and the Pareto recursion
> are now Lean-checked too, `KawaneHoles.lean`, `KawaneMultiRay.lean`, `KawaneParetoRec.lean`; their run was reproduced in s209). It is **not** a new result. *Session 208:* abstract and evidence table added below and the section headings renamed to the verification wording; the body still carries
> session-by-session notes, to be cut when the note is finalised (after CLOSED).
> *Session 209:* the clean text (no session notes) is now **`paper/omega6-verification.md`**; this file stays as the working log with the full history.
>
> **Status (2026-12-28, session 273): our search is FINISHED** (`51 CLOSED`, 0 failures; table in §4). The final text is `paper/omega6-verification.md`; this log is not updated any more, and what follows is the history.
> **Status of 2026-12-15 (session 209):** the ω = 6 search (generation v2) has
> finished roots 3^1 … 3^43 with no failure (last read 2026-12-15 00:10 UTC; roots 3^44 and 3^45 running; closing needs 3^1 … 3^51, see §4).
> **Kawane's own C++ run is REPRODUCED in full (session 209):** networkless Job (`deploy/kawane/`, run by Pablo 2026-12-15 01:07–02:58 UTC, card #395), binary compiled from exactly the published
> `verify_part1_opan6_full.cpp` (SHA-256 checked); **all 11 slices = 51 564 / 51 564 depth-4 tasks: EXIT = 0, weird = 0, UNRES = 0, and all 14 counters equal to their published
> `fixed_omega6_summary.json`** (`notes/data/kawane-v3/run/`, `scripts/kawane_v3_check/sum_slices.py` exit 0). The loop over the exponent of 3 cannot close before 3^51, and E* = 51 exactly (§3)
> (`notes/root-loop-3.md` §7; the earlier figure 42 came from the Fermat family only). This file is a skeleton, prepared ahead of time so that the write-up is quick if the search
> ends with CLOSED. Session 156 wrote out the proofs of §2 (Lemma A) and §3 (Lemmas B and C, star loop) and added brute-force checks.
> Nothing here may be uploaded (arXiv, Zenodo, erdosproblems.com) or sent anywhere without Pablo's approval.
> Authorship and AI-assistance wording are Pablo's decision.
>
> **Priority warning (session 175, 2026-12-09):** an unrefereed Zenodo preprint of 2026-12-06 (Kawane, doi 10.5281/zenodo.24899810, v2) claims
> exactly this result: all six-prime odd primitive abundant numbers are pseudoperfect, so every odd weird number has `ω ≥ 7`. See §6.
> **Read in session 182** (v3, doi 10.5281/zenodo.24995153; review `notes/kawane-v3-review.md`). All its explicit data check out against our code,
> and the 229 (`3 ∤ n`, ω = 7) are identical to ours. Its five closure lemmas and their code conditions hold up on a paper audit, but their run
> has not been reproduced. Unless it turns out to be wrong, this note can only be an **independent confirmation**, by a different method
> with partial Lean support, not a new result.

## Abstract (draft, session 208; superseded by `paper/omega6-verification.md`)

Kawane (Zenodo, December 2026, unrefereed) claims that every odd weird number has at least seven distinct prime factors, by a symbolic
family search over 51 564 depth-4 tasks closed by five lemmas. This note reports an independent verification of this bound. Our main check is an exact search with a
different method (exact roots `3^k`, `k = 1 … 51`, plus a region closure at the exactly computed threshold `E* = 51`) (all closed, no failure).
Three further checks back it up. First, Kawane's own C++ verifier, compiled from the published source, was re-run in an isolated environment without network:
all 51 564 depth-4 tasks finish with no weird number and no unresolved node, and every counter equals the published summary (4 225 650 depth-5 nodes, 11 711 133 Pareto leaves, 455 252 concrete subset-sum checks).
Second, a second program that shares no code with the main search enumerates all 22 110 180 odd primitive non-deficient numbers with `ω = 6` and `v₃ = 1`
and finds each one pseudoperfect, with an explicit, re-checked witness. Third, the mathematical content of Kawane's five closure lemmas and several steps of our
reduction are formalised in Lean 4 (no `sorry`, standard axioms). The full search is **not** formalised in Lean.

## Summary of the evidence (state on 2026-12-15, session 209)

| Piece | What it shows | How it is checked | State |
|---|---|---|---|
| Reduction (Lemma A, §2) | an odd weird `n` with `ω ≤ K` gives an odd primitive weird `m ∣ n` with `ω ≤ K` | Lean `OddWeirdReduction.lean` | done |
| `ω ≤ 4` | no odd weird number | Lean `Solution.lean` (default build, CI) | done |
| `ω = 5` | no odd weird number | Liddy–Riedl 2018; third-party Lean proof (Regnier) replayed piecewise on Lean 4.35; our search (`validate-owf.sh`) | done (replay is split, §5) |
| `3 ∤ n`, `ω ≤ 6` | deficient, so not weird | Lean `OddWeirdCoprimeThree.lean` | done |
| `3 ∤ n`, `ω = 7` | not weird (so odd weird ∧ `3 ∤ n` ⇒ `ω ≥ 8`) | Lean `CoprimeThreeSevenFinal.lean` (`eight_le_card_primeFactors_of_odd_weird`; interval-split coverage certificates + the 229 witnesses), session 213 | done |
| `ω = 6`, `3 ∣ n` | every odd non-deficient `n` is pseudoperfect | owf exact search (C, with a Python twin), roots `3^1 … 3^51` | done (2026-12-28), 0 failures |
| Closing rules of the search (§3) | rule (1) (stride-2 deficiency bound, also the end of each loop over `q`), the star loop's two deficiency exits, the primality test never rejecting a prime; rule (2), Lemma B (⇐), windows, Lemma C, digit certificates | Lean `OwfSearchRules.lean` (s211); `OddWeirdReduction`, `OddWeirdLastPrime`, `FamilyWindow`, `SubsetSumSymChain`, `StarDigits` | done (the search code itself is not formalised) |
| Region closure (§3) | the region child follows from root `3^51` and `E* = 51` | Lean `OddWeirdRegionClose.lean` + `three_e0_exact.py` (exact, no owf code) | done |
| Second program, root `3^1` | 22 110 180 numbers, all pseudoperfect | `scripts/root_indep/` (exact cover check; brute force ≤ 5·10^7 matches) | done |
| Bounded exponents ≤ 2 | ≈ 44.1 M numbers, all pseudoperfect | `bounded_exp_omega6_check.py` + C port | done |
| Checkpoint spot-check | sampled checkpoint lines re-solved with witnesses, 0 failures | `scripts/ck_spotcheck/` (no owf code) | sample, final checkpoint included; and (s256) the lines cover the whole search |
| Kawane's run | `UNRES = 0`, `weird = 0`, counters equal to the published summary | Kawane's C++ (source SHA-256 checked), networkless Job, `sum_slices.py` | done: 51 564 / 51 564 tasks reproduced, all 14 counters equal (2026-12-15) |
| Kawane's five lemmas | their mathematical content, from their stated hypotheses | Lean (Extra): `KawaneCGE`, `KawaneCGEPow`, `KawaneModKill`, `KawaneStability`, `KawaneDualBound`; the exponent bound of the Pareto step: `KawanePareto`; the Pareto recursion (abstract model of `find_minA_fixed`/`enum_pareto` with their early cuts, s210): `KawaneParetoRec`; the hole bookkeeping (coverage bands, s210): `KawaneHoles`; multi-ray combination (s210): `KawaneMultiRay` | done; not formalised: the code itself (bitset DP, 768-bit arithmetic, caps, wiring; its run is reproduced) (the enumeration is also tested: exact port vs brute force on 500 families, ≈ 9.5 M members, 2 negative controls caught, `pareto_port_check.py`, s209) |

## 1. Statement and priority

**Claim (first claimed by Kawane, 2026, §6; this note re-checks it independently once our search closes).** Every odd weird number `n` has `ω(n) ≥ 7`.

A number is *weird* if it is abundant (`σ(n) ≥ 2n`) and not pseudoperfect, which is Mathlib's `Nat.Weird`. Erdős Problem
#470(i) (Guy B2, $10) asks whether odd weird numbers exist. The previously known bound is `ω ≥ 6` (Liddy–Riedl 2018).

## 2. Reduction

1. **Lemma A (reduction; written in session 156).** Call `m` *primitive non-deficient* if `σ(m) ≥ 2m` and every proper
   divisor of `m` is deficient. If there is an odd weird `n` with `ω(n) ≤ K`, then there is an odd weird `m` with `ω(m) ≤ K`
   that is primitive non-deficient, and in fact primitive *abundant* (`σ(m) > 2m`).
   *Proof.* The divisors `d ∣ n` with `σ(d) ≥ 2d` include `n`. Let `m` be one that is minimal for divisibility. Then `m` is
   odd, `ω(m) ≤ ω(n) ≤ K`, and `m` is primitive non-deficient. If `m` were pseudoperfect, then so would be its multiple `n`
   (scale the subset: `d ↦ (n/m)·d` sends proper divisors of `m` to proper divisors of `n`), which is a contradiction. So `m` is not
   pseudoperfect. In particular `m` is not perfect (a perfect number is pseudoperfect: take all its proper divisors), so
   `σ(m) > 2m` and `m` is weird. ∎
   *Lean (session 165):* `exists_odd_primitive_weird_dvd` and `not_weird_of_primitive` in `ErdosResearch/OddWeirdReduction.lean`
   (Extra lib, standard axioms, no sorry).
   So it suffices to show: **every odd primitive abundant `m` with `ω(m) ≤ 6` is pseudoperfect**. Odd perfect divisors need no
   separate case: they are pseudoperfect, so the minimal `m` above is never perfect. The search proves the slightly stronger
   statement that every odd non-deficient `n` with `ω(n) = 6` is pseudoperfect, without using primitivity.
   (Also: an odd `n` with `3 ∤ n` and `ω(n) = 6` is deficient, because `∏_{p ∈ {5,7,11,13,17,19}} p/(p − 1) = 323323/165888 < 2`.
   The search does not use this fact. It covers that branch itself; see "Roots and the region test".
   *Lean (session 173):* `deficient_of_odd_of_not_three_dvd` and `not_weird_of_odd_of_not_three_dvd` in
   `ErdosResearch/OddWeirdCoprimeThree.lean` (Extra lib, standard axioms, no sorry) prove it for every `ω(n) ≤ 6`. So the `p1 ≥ 5` branch of the
   top-level loop is kernel-checked independently of the search, and only the `3 ∣ n` roots rest on owf.)
2. `ω ≤ 4`: proved in Lean (`not_weird_of_odd_of_card_primeFactors_le_four` in `Solution.lean`, default build, CI green).
3. `ω = 5`: Liddy–Riedl 2018. Independently re-checked by our search (`validate-owf.sh`: 706995 nodes, True, after the
   parity fix). Not in Lean.
4. `ω = 6`: the computer search described below.

## 3. Our search, a method different from Kawane's (written in session 155 from `scripts/odd_weird_family.py`, of which the `.c` is a line-by-line port)

**Nodes.** A node is a prefix `f = [(p1, e1), …, (pi, ei)]` of odd primes `3 ≤ p1 < … < pi`. Each prime is either *exact*
(exponent exactly `ei`) or *in region* (exponent `≥ ei`). It also carries `M = ∏ pi^ei`, `σ(M)`, the number `j = K − i` of primes
still to choose, a lower bound `q0` for the next prime, and an upper bound `U = un/ud` for the abundancy index of every completion
(factor `σ(p^e)/p^e` for an exact prime, `p/(p − 1)` for a region prime). The node stands for the set of odd `n` with exactly `K`
prime factors that match the prefix. Its answer is **True** only when one of these reasons holds for every such `n`:

1. *Deficient by the bound:* `U · ∏_{i<j} (q0 + 2i)/(q0 + 2i − 1) < 2` (the stride-2 bound over the smallest possible remaining
   primes). For `j = 0` this is just `U < 2`. *Lean (session 211):* `deficient_of_stride_bound` in `ErdosResearch/OwfSearchRules.lean`
   (exact part `X`, region part `Y` over the region primes `G`, remaining part `R` with `j` odd primes `≥ q0`; key step `prod_f_le_B`: the `i`-th
   smallest remaining prime is `≥ q0 + 2i`). The same bound with `q0 = q` closes the loop over the next prime `q`.
2. *Non-deficient prefix:* `σ(M) ≥ 2M` with `ω(M) < K`. Then `M` has a primitive non-deficient divisor, which is pseudoperfect
   by the result for smaller `ω` (§2), so every multiple of `M` is pseudoperfect. Precisely: let `m ∣ M` be minimal for
   divisibility with `σ(m) ≥ 2m`. If `m` is perfect, it is pseudoperfect. Otherwise `m` is odd and abundant with `ω(m) ≤ ω(M) < K`,
   and it is not weird by the case `ω < K`, so it is pseudoperfect. In both cases every multiple of `m` (so every `n` in the node)
   is pseudoperfect. In the code this test runs before `j = 0` can be reached (`j = 1` nodes go to `family`), so it is
   only applied with `ω(M) = K − j < K`. Induction hypothesis used for `K = 6`: no odd weird with `ω ≤ 5`
   (ω ≤ 4 in Lean; ω = 5 by Liddy–Riedl and our re-run). *Lean (session 165):* this step, with the induction hypothesis as a
   premise, is `pseudoperfect_of_dvd_of_not_deficient` in `ErdosResearch/OddWeirdReduction.lean`.
3. *Family certificate* (`j = 1`, below).

Otherwise the node returns **False**, and its parent refines it. For the next prime `q ≥ q0` and `e = 1, 2, …`, the parent first tries the
region child `(q, ≥ e)`. If that is True, every exponent `≥ e` is covered and it stops. If not, it requires the exact child `(q, e)` to be True and moves
on to `e + 1`. The loop over `q` stops when the bound (1) holds for all larger `q`. A False exact child makes the parent False.
A False at the top proves nothing. **True at the top is a proof for `ω = K`** (given `ω < K`), modulo bugs.

**Families (`j = 1`).** With one prime left, the node is the family `{M·q^e : q ≥ q0 prime, e ≥ 1}` (exponents of region primes
included), and it is decided without enumerating every `q`. Let `D = 2M − σ(M)` and `qtop = ⌊σ(M)/D⌋` (so `Mq` is abundant iff `q ≤ qtop`).
Let `P` be the set of subset sums of the proper divisors of `M`. If `U ≥ 2` already (the prefix itself may be non-deficient
for larger region exponents), the family is False and the parent splits the exponents further.
- `P` is computed exactly in compressed form (`Pstruct`): the exact bits below `C = 2^15`, an interval `[c, σ(M) − M − c] ⊆ P`
  (certified by the chain condition over the sorted divisors), and the symmetry `x ↔ σ(M) − M − x`. If this description does not
  exist, the family is False (`nostruct`).
- `q ∈ [q0, qtop]`: `Mq` is abundant, and it is pseudoperfect iff there are `a ∈ P` and `k = D + a` with `kq ∈ P` or `kq − M ∈ P`
  (Lemma B below). For `q` such that `Dq` stays at least `C` away from the boundaries of `P` and `P + M`, the interval part
  answers for all of them at once. Only the primes in three windows near the boundaries are tested one by one (counter `qchk`).

  **Lemma B (written in session 156).** Let `M ≥ 1` and let `q` be a prime with `q ∤ M`. Let `P` be the set of subset sums of
  the proper divisors of `M` (so `0 ∈ P`, and `P` is symmetric: `x ∈ P ⇔ s − x ∈ P`, where `s = σ(M) − M`), and let `D = 2M − σ(M)`.
  Then `Mq` is pseudoperfect iff there is `a ∈ P` with `k = D + a ≥ 0` such that `kq ∈ P` or `kq − M ∈ P`.
  *Proof.* Since `q ∤ M`, the proper divisors of `Mq` are, without repetition, the divisors `d ∣ M` (including `d = M`) and the
  numbers `qd` with `d ∣ M`, `d < M`. A subset of them therefore has sum `x + qy`, where `x` is a subset sum of all divisors of `M`
  (that is, `x ∈ P ∪ (P + M)`) and `y ∈ P`. Every such pair `(x, y)` occurs. So `Mq` is pseudoperfect iff `x + qy = Mq` for some
  such `x, y`. Put `a = s − y`; by symmetry, `y` ranges over `P` exactly when `a` does. Then
  `x = q(M − y) = q(M − s + a) = q(D + a) = kq`. So the condition reads `kq ∈ P ∪ (P + M)` for some `a ∈ P`, and `kq ≥ 0` forces
  `k ≥ 0`. ∎
  Only the direction "⇐" matters for soundness. It is in Lean as `pseudoperfect_mul_prime` (`ErdosResearch/OddWeirdLastPrime.lean`,
  with `A` = a set of proper divisors of `M` with sum `M − k = s − a = y`, and `B` = a set of divisors of `M` with sum `kq`). In the family, `q ≥ q0` exceeds every prime of `M`, so `q ∤ M`. Every `n = M′q^e` of
  the family (`M ∣ M′`, `e ≥ 1`) is a multiple of `Mq`, hence pseudoperfect once `Mq` is. `scripts/mq_criterion_check.py`
  checks both directions by brute force for odd `M < 700` and prime `q < 120` above every prime of `M` (4136 cases, 0 mismatches).

  **Windows.** If `Pstruct` returns an interval `[c, s − c] ⊆ P` with `c ≤ C`, take `a = 0`, `k = D`. The code tests one by one the
  primes in `[q0, ⌊C/D⌋+1]`, `[⌊(s−C)/D⌋, ⌊(M+C)/D⌋+1]` and `[⌊(σ(M)−C)/D⌋, qtop]`. For any `q ∈ [q0, qtop]` outside these windows,
  either `C < Dq < s − C` (so `Dq ∈ P`), or `M + C < Dq < σ(M) − C` (so `Dq − M ∈ [C, s − C] ⊆ P`). Either way Lemma B applies with
  `a = 0`. (Strict inequalities: `q > ⌊y⌋ + 1 ⇒ q > y` and `q < ⌊y⌋ ⇒ q < y`. Since `M` is deficient here, `s < M`, so the second window is
  non-empty and every `q` outside it falls in one of the two cases.)
  *Lean (session 180):* `window_mem` (the floor arithmetic) and `pseudoperfect_of_window` (with Lemma B, `a = 0`: every prime `q ∤ M` outside
  the three windows gives a pseudoperfect `Mq`, given `[c, s − c] ⊆ P` with `c ≤ C`) in `ErdosResearch/FamilyWindow.lean` (Extra lib, standard axioms, no sorry).

  **Lemma C (`Pstruct`, written in session 156).** Let `d1 < … < dt` be the proper divisors of `M`, `Si = d1 + … + di`, and `SSi` the
  subset sums of `{d1, …, di}`. (i) `SSi` is symmetric: `x ∈ SSi ⇔ Si − x ∈ SSi` (take complements). (ii) *Chain step:* if
  `[c, Si − c] ⊆ SSi` and `d(i+1) ≤ Si − 2c + 1`, then `[c, S(i+1) − c] ⊆ SS(i+1)`, because `[c, Si − c] ∪ [c + d(i+1), Si + d(i+1) − c]` has no gap.
  The code adds divisors exactly (bitset) while `Si < 2C`. At the first `i` with `Si + d(i+1) ≥ 2C`, it sets `c` = 1 + the largest
  `x ≤ ⌊Si/2⌋` not in `SSi` (all bits needed are `< C`). By (i), `[c, Si − c] ⊆ SSi`. Then it applies (ii) to every later divisor. The hop
  version with `bisect` checks the same inequality, since `d` and `S` both increase. On the first violation it returns `None`, and the
  family is then False (conservative). At the end `[c, s − c] ⊆ P` with `c ≤ ⌊Si/2⌋ + 1 ≤ C` and `s ≥ 2C`. *Low bits:* a subset sum
  `x < c` uses only divisors `≤ x < c`. The code adds to the prefix bitset exactly the later divisors `< c`, so the bits below `c`
  are exact. The bits in `[c, C)` are set, which is right because `C ≤ s − c`. So `inP` is exact: `x < C` by the bits, `x > s − C` by
  (i) and the bits, and otherwise `c ≤ C ≤ x ≤ s − C` is inside the interval. If `s < 2C` the loop never stops early, the bitset holds
  every sum `< C`, and (i) gives the rest. ∎
  *Lean (session 172):* (i), the start of the chain, the chain step (ii), its iteration over the later divisors and the exactness of the low bits
  are `subsetSum_symm`, `interval_of_half`, `interval_insert`, `interval_chain` and `isSubsetSum_filter_lt` in `ErdosResearch/SubsetSumSymChain.lean`
  (Extra lib, standard axioms, no sorry). They prove the lemma, not the code: that `Pstruct` implements it is covered by the empirical checks below.

  **Star loop (soundness).** For `N = M q^e` with `q ∤ M`, the proper divisors are `q^i d` (`d ∣ M`, `i < e`) and `q^e d` (`d ∣ M`, `d < M`).
  `N` is pseudoperfect iff some subset of them sums to `σ(N) − 2N` (complement of a subset summing to `N`), i.e. iff
  `σ(N) − 2N = Σ_{i<e} q^i s_i + q^e s_e` with `s_i ∈ P ∪ (P + M)` and `s_e ∈ P`. `pp_Mqe` returns True only after it has built such a
  representation digit by digit, so a True answer is a certificate. The budget cap only loses completeness. For `M q^e` not abundant,
  `U·σ(q^e)/q^e < 2` makes every `n` of the family with exponent exactly `e` deficient, because `U` bounds the abundancy of the other
  prime powers. An abundant `M q^e` that is certified pseudoperfect covers every exponent `≥ e` (multiples). `U·q/(q − 1) < 2` covers
  every larger `q` too, because `q/(q − 1)` decreases.
  *Lean (session 181):* the certificate direction is `pseudoperfect_of_digits` (digits as subset sums) and `pseudoperfect_of_digit_sets`
  (explicit subsets: `{q^i d : i ≤ e, d ∈ B_i}` is a set of proper divisors of `N` with sum `σ(N) − 2N`; injectivity of `(i, d) ↦ q^i d` comes from
  `q ∤ M`) in `ErdosResearch/StarDigits.lean` (Extra lib, standard axioms, no sorry). Coverage of multiples is `ErdosResearch.Upstream.Pseudoperfect.of_dvd`.
  The deficiency side is stated exactly in session 211 (`ErdosResearch/OwfSearchRules.lean`): `deficient_of_bound_zero` (`U·σ(q^e)/q^e < 2` ⇒ exponent exactly `e` deficient)
  and `deficient_of_bound_one` (`U·q/(q − 1) < 2` ⇒ every odd prime `r ≥ q`, any exponent, deficient).

  **Empirical checks of this section** (session 156; they run the script's own functions with a small `C` so that the compressed path
  is used): `scripts/pstruct_check.py` compares `inP`, `pp_Mq` and the window shortcut with brute force (`C ∈ {16, 64, 256}`,
  odd `M ≤ 60000` with ≤ 3 primes, 155 compressed descriptions, 315 primes decided only by the window argument, 2 600 688 comparisons,
  0 mismatches). `scripts/family_bruteforce_check.py` checks the *outputs*: for 17749 exact prefixes (≤ 4 primes, `M ≤ 2·10^5`) it calls
  `family()` and, for each of the 16116 True answers, brute-forces (plain subset-sum bitset) that every abundant `M q^e ≤ 6·10^6` is
  pseudoperfect (1511 numbers, 0 violations). These checks test the Python. The C port is tied to it by `validate-owf.sh` (identical counters and checkpoints for ω ≤ 5).
  *Correction (session 257):* `family_bruteforce_check.py` proves nothing about `family()`. No odd weird number exists in its range, so it cannot fail: with `family()` changed to "always closed"
  it still prints 0 violations (run). For the same reason the `pp_Mq` part of `pstruct_check.py` only sees the answer "yes", and its window part checks its own copy of the window formula, not the code. (Its `inP` part is a real test.)
  The tests that can fail are in `scripts/owf_control/weird_control.py` (base 2, where weird numbers exist; note §5.6).
  Every `n` in the family with such a `q` is a multiple of `Mq`.
- `q > qtop` (the *star* loop, counter `star`): `Mq` is not abundant. For each prime `q` (odd `q` only: this is the 2026-11-23 parity
  fix) and `e = 1, 2, …`: if `M q^e` is abundant, it must be certified pseudoperfect by an exact digit DFS (`σ(N) − 2N` written in
  base `q` with digits in the subset sums of the divisors of `M`; a capped DFS that gives up returns False). Otherwise
  `U·σ(q^e)/q^e < 2` must hold (every `n` with exponent exactly `e` is deficient), or the family is False. The loop over `q` ends
  with True as soon as `U·q/(q − 1) < 2`, and with False if it would pass `qtop + 10^4`.
- Primality: deterministic Miller–Rabin with the 12 prime bases up to 37 (exact for `n < ψ₁₂ ≈ 3.19·10^23`, corrected in session 248; a sieve below `2^24`). It never
  rejects a prime, so it never skips a `q`. A composite accepted as prime only adds work.
  *Lean (session 211):* `isprimeModel_of_prime` in `ErdosResearch/OwfSearchRules.lean`: `isprimeModel` follows the code (sieve table below `2^24`, trial division by the
  odd primes ≤ 37, the halving loop `twoSplit`, the squaring loop `sqLoop`, the 12 bases), and it accepts every prime for any sieve table that clears only `0`, `1` and products
  `i·m` with `i, m ≥ 2` (what the sieve loop writes). The model agrees with the Python round on every odd `n < 5000` and every base (8 073 passing pairs, 657 numbers pass all 12 bases).

**Roots and the region test.** The top-level loop is the one over the exponent `E` of 3. The *root* `3^E` is the exact child
`(3, E)`, and the *region test* is the child `(3, ≥ E)`. The search ends (CLOSED) when the region test is True. By §2's argument, the
region test is False for every `E < E0(m)`, for every `m` coprime to 6 with `ω(m) = K − 1`, where
`E0(m) = ⌈log_3(σ(m)/(3σ(m) − 4m))⌉`. For `K = 6` this reaches **51** at `m = 5^5·17^7·251·570407·3235871116301` (general scan
`scripts/three_e0_general.py`; the Fermat family `5^24·17^18·257^7·65537^3·4294967231` gives only 42). The same scan on `K = 5` gives
24, which is exactly the measured closing exponent. So at least the roots `3^1 … 3^50` have to be done.
That scan has heuristic caps, so 51 is only a lower bound for `E* = sup E0(m)`. `scripts/three_e0_exact.py` (session 161; no code shared with owf)
decides `E* ≤ T` exhaustively: `E0(m) ≤ T ⇔ σ(m)/m ∉ (4/3, 4·3^T/(3^{T+1} − 1))`. It runs a DFS with exact or region exponents and exact rationals, and
at the last prime it tests only the primes whose window can be hit. It reproduces `E* = 24` for `ω(m) = 4` (T = 23 fails at the genuine
`m = 5^5·17^7·251·570407^2`) and 5 and 11 for `ω(m) = 2, 3` (brute force agrees). **For `ω(m) = 5`, T = 51 returned True** (session 162, 2026-12-08;
52.8 M nodes, ≈ 3.3 core-hours over two sessions, resumed from the checkpoint `notes/data/e0exact-J5-T51.ck`). With the witness above (E0 = 51), **`E* = 51`
exactly**. The closing step can then be stated without the region search: for `E ≥ 51`, `3^E·m` is non-deficient
whenever `ρ(m) > 4/3`, and deficient for every `E` otherwise. The "deficient otherwise" half holds for every `m` with `3 ∤ m` and is
checked in Lean (`ErdosResearch/ThreePowAbundancy.lean`, session 163: `4·3^E·m + σ(m) ≤ 3^{E+1}·σ(m)`, hence `4m < 3σ(m)`). The other half rests on the computation above.
**The region test is implied by the exact root 3^51** (session 174, Lean: `not_weird_three_pow_of_root` / `region_of_root` in
`ErdosResearch/OddWeirdRegionClose.lean`, with the two facts below as premises). Let `e ≥ 51` and `3 ∤ m`. If `3^e·m` were weird, it would be non-deficient, so
`ρ(m) > 4/3` (the Lean half above). Then `3^51·m` is non-deficient (`E* = 51`), so, if the exact root `3^51` is True, it is pseudoperfect (or perfect, hence
pseudoperfect), and so is its multiple `3^e·m`. So the closing step needs only the exact roots `3^1 … 3^51` (the same code path as every other root) plus
the `E*` computation. The region-exponent code of owf is a shortcut, not a necessity.
Each root runs with `START3 = STOP3 = E` on the shared checkpoint and is recorded DONE when the exact child `(3, E)` is True.
CLOSED is recorded only when a run prints the top-level answer `6 True` (`deploy/owf/run-root.sh`). That needs the region child
`(3, ≥ E)` to be True **and** the rest of the top-level loop (`p1 ≥ 5`, i.e. `3 ∤ n`) to be True (that branch is also proved in Lean, §2.1). Together with roots `1 … E − 1`
DONE, that is the whole search. When writing up, check from the log that the CLOSED run started at the first root not yet DONE.

**Checkpoint and workers.** Every subtree of depth ≤ 3 decided True is appended to the checkpoint (repr of the node key) and
skipped on resume. Two workers take roots from a shared queue (`scripts/owf-queue.sh`). The checkpoint is stored in
`notes/data/omega6-v2*.ck.gz` (6 parts, 134 135 lines on 2026-12-14). Helper runs (`START3`) record only subtrees, never a root answer.

**Known bug, fixed.** Before 2026-11-23 the star loop started at an even `q` when `qtop` was odd, so it tested no prime and
returned True (`scripts/star_parity_repro.py`). All earlier ω = 6 data was discarded (`notes/omega6-invalidated.md`), and
generation v2 restarted from 3^1 with the fix.

## 4. Results of our search (generation v2, from `notes/data/omega6-v2-roots.txt`)

Table generated by `python3 -I scripts/omega6_close_check.py --table` (session 198), which also checks the two closing routes (§3):
route A = exact roots 3^1 … 3^51 all DONE with nfail 0; route B = a CLOSED root E with 3^1 … 3^(E−1) DONE.

| Roots | Outcome | Nodes (sum over the final run of each root) | Failures |
|---|---|---|---|
| 3^1 … 3^26 | DONE | 2 796 849 058 | 0 |
| 3^27 … 3^30 | DONE (resumed, `skip` > 0) | 129 112 335 | 0 |
| 3^31 … 3^36 | DONE | 830 000 734 | 0 |
| 3^37 … 3^40 | DONE (resumed, `skip` > 0) | 34 936 432 | 0 |
| 3^41 … 3^42 | DONE | 275 755 755 | 0 |
| 3^43 … 3^48 | DONE (resumed, `skip` > 0) | 225 049 718 | 0 |
| 3^49 … 3^50 | DONE | 282 306 328 | 0 |
| 3^51 and above | CLOSED (region `v₃ ≥ 51`) | 132 500 458 | 0 |
| total | 51 roots | 4 706 510 818 | 0 |

Resumed roots (after a worker restart) have node counts that cover only the resumed part.
Final state, read on 2026-12-28 at 07:37 UTC (session 273): route B holds at `E = 51` (`omega6_close_check.py` exit 0). Route A does not apply, because the region child closed and the exact root 3^51 was not needed.

## 5. Independent checks and Lean status (what is checked how)

- Lean (kernel-checked): ω ≤ 4; and for ω ≤ 6 the whole case `3 ∤ n` (deficient, session 173, `OddWeirdCoprimeThree.lean`); for `3 ∤ n` also ω = 7, so odd weird ∧ `3 ∤ n` ⇒ ω ≥ 8 (session 213, `CoprimeThreeSevenFinal.lean`); the reduction "region test ⇐ exact root 3^51 + E* = 51" (session 174, `OddWeirdRegionClose.lean`). The ω = 6 replay in Lean was **parked** (session 88: ≥ 500 kernel-hours per root).
- Third-party Lean (unreviewed by its author's community): ω = 5, in AndrewRegnier/erdos-470-six-primes (§6), commit 9a6cdbf.
  **Re-checked on our Lean/Mathlib 4.35 (split), sessions 166–168** (`scripts/regnier-omega5-replay.sh`, ledger
  `notes/data/regnier-omega5/ledger.txt`): the 22 support modules, all 57 certificate parts (000–018 in the real import chain, the rest
  split) and the final assembly compile with no error. The only port changes are 2 Mathlib renames (`notes/data/regnier-omega5/port.patch`).
  "Split" means that each part imports a verbatim copy of the statements of the earlier blocks it uses (`scripts/regnier_split.py`), proved
  there with `sorry` and for real in their own part. The `sorry` warnings of each part equal its interface count, and the final theorem's axioms
  are the standard three plus `sorryAx` from the interface only. So this is a piecewise check, not one end-to-end olean: a full chained
  build (≈ 4 CPU-h) would remove that caveat.
- Independent second algorithm, sub-cases only (session 157, `scripts/bounded_exp_omega6_check.py`, no code shared with owf):
  every odd primitive non-deficient `n` with `ω(n) = 6` and all exponents ≤ EMAX is pseudoperfect. It enumerates that finite set and
  tests whether `σ(n) − 2n` is a subset sum of the proper divisors. It is calibrated against brute force below 3·10^6.
  EMAX = 1: 14 172 numbers, all pseudoperfect (11 s). EMAX = 2 (session 158 onwards): pseudoperfection is shown by an explicit subset of
  proper divisors summing to `σ(n) − 2n`, found by a pruned depth-first search and re-checked exactly. There are millions of numbers, so the run is
  split into chunks by (p1^e1, p2, p3, p4). The ledger is `notes/data/omega6-emax2-chunks.txt`. **EMAX = 2 is complete (session 160):** ≈ 44.1 M
  numbers, all pseudoperfect by a witness, none perfect. The heaviest chunk, 3²·7²·11²·13² (37 444 278 numbers, abundancy of the prefix 1.99991, q6 up to
  9.7·10^7), was run by `scripts/emax2_tail.c`, a C port of the last two levels. The port was calibrated against the Python script on five chunks with equal counts. It does not cover the region test. EMAX = 3 was not run: a calibrated leaf-count estimate (`scripts/emax_leaf_estimate.py`, session 164) gives ≥ 5.7·10^8 numbers
  (lower bound, the estimate itself did not finish), i.e. ≥ 9 CPU-hours of the C port.
- Independent second program for a whole exact root (sessions 198–205, `scripts/root_indep/`, no owf code; notes `notes/root-independent-design.md`):
  `enum_root.py K E` lists **every** odd primitive non-deficient `n` with `ω(n) = K` and `v₃(n) = E` (Dickson cones, exact integers) and gives each one a re-checked
  subset-sum witness. Calibrated on K = 3 (8) and K = 4 (576, = Liddy–Riedl), K = 5 roots 3^1…3^6, a base-2 negative control (finds 70) and brute force.
  **Root 3^1 of K = 6 is complete (session 208): 22 110 180 numbers, every one pseudoperfect by a re-checked witness, 0 unknown** (ledger `notes/data/root-indep/K6-E1-chunks.txt`,
  819 items). Completeness is checked exactly by `check_cover.py` (it replays the enumerator's prime windows from the root): **cover complete and disjoint** (0 gaps, 0 overlaps). The 1 116 numbers ≤ 5·10^7 of this root
  found by a σ-sieve brute force (`brute_pnd.c`) are exactly the enumerator's numbers ≤ 5·10^7 (session 205), and each lies in exactly one finished item (`brute_items.py`, re-run on the final ledger in session 208). Only root 3^1 is in reach (root sizes vary enormously; the old «≈ 50× bigger» for deeper roots was wrong, session 248),
  so this is an independent cross-check of one root, not of the search.
- Computer only: ω = 5 (matches Liddy–Riedl) and ω = 6 (C program). `validate-owf.sh` checks that the C program and a
  Python version of the **same algorithm** give identical counters and byte-identical checkpoints for ω = 4 and ω = 5,
  and that resuming works across them. That tests the implementation, not the algorithm: it is not an independent check.
- TODO before any submission: independent re-check of the closing region test, ideally with a second implementation, and
  publication of the checkpoint so that any subtree can be re-verified.
  *Partial (sessions 161–163):* the closing **threshold** is re-checked independently: `E* = 51` exactly, by `scripts/three_e0_exact.py`, which shares no code with owf, plus the Lean
  "deficient otherwise" half. *Session 174:* the region child itself no longer needs a separate re-check, since it is implied by the exact root `3^51` plus `E* = 51`
  (§3, Lean `OddWeirdRegionClose.lean`). Still open: an independent check of the exact roots (the Lean replay, parked), and publication of the checkpoint.
  *Session 189 (spot-check of the checkpoint lines):* `scripts/ck_spotcheck/spotcheck.py` (no owf code) re-checks the bounded slice (extra exponents ≤ 2) of random
  checkpoint lines with re-checked subset-sum witnesses. 225 lines sampled, 10 492 completions, all pseudoperfect, 0 failures. Only shallow roots have a non-empty slice, so this
  is a sample, not a proof (`notes/ck-spotcheck.md`). *Session 190:* with a direct q-window for the last prime, 152 of the same lines re-run: 24 non-empty slices,
  14 667 completions (roots 3^1…3^27), all pseudoperfect, 0 failures. *Session 191:* the remaining 73 lines done (6 848 more, all pseudoperfect; sample
  finished: 210 of 225 lines checked, 15 TOO_BIG, 21 515 completions, 0 failures); stratified sample of roots 3^28…3^40 (103 lines, 6 non-empty slices, 193 completions, all pseudoperfect).
  *Session 209:* stratified sample extended to roots 3^40…3^43 (25 lines: 24 OK, 1 TOO_BIG, 1 non-empty slice with 1 completion, pseudoperfect; `notes/data/ck-spotcheck-s209-strat.txt`).
- **Re-run of Kawane's own verifier (sessions 206–209).** Their `verify_part1_opan6_full.cpp` (v3 zip, SHA-256 of the source printed by every pod and equal to the published file)
  was compiled with `g++ -O3 -std=c++17 -fopenmp` into an image and run as an Indexed Job in a sandbox with no network, no service-account token and a read-only root filesystem
  (`deploy/kawane/`), in 11 slices of ≤ 5 000 depth-4 tasks, one thread each (2026-12-15, 01:07–02:58 UTC; the heavy tail [40 000, 45 000) took 73 min).
  Every slice ended `EXIT=0`, `weird=0`, `UNRES=0`. Summed over the slices (`scripts/kawane_v3_check/sum_slices.py`; the counters are additive over tasks), all 14 counters equal
  their published `fixed_omega6_summary.json`: 51 564 tasks, 42 430 killed at depth 4, 4 225 650 depth-5 nodes (2 611 855 mod/CGE kills, 1 515 073 concrete windows),
  5 860 801 empty and 4 313 605 unrolled slivers, 11 711 133 Pareto leaves, 455 252 concrete subset-sum checks, and the audit counters 0 / 0 / 3.
  This shows that their published program, run as published, gives their published result. It does **not** show that the program is a correct implementation of
  their lemmas; that is what the hand audit (`notes/kawane-v3-review.md`), the Lean files on their lemmas and, independently, our own search are for.

## 6. Related work and comparison with Kawane

- Benkoski–Erdős 1974 (density of weird numbers). Fang, arXiv:2207.12906 (no odd weird number below 10^21).
- Liddy & Riedl 2018 (ω ≥ 6; Univ. of Akron honors project, not read: source not reachable).
- Amato–Hasler–Melfi–Parton, JNT 2019 (odd primitive abundant numbers by Ω).
- Zenodo preprint doi 10.5281/zenodo.24589880 (2026-11-27), "Unconditional 43-Smooth Exclusion … Odd Weird Numbers
  (Erdős #470)". **Read and reproduced in session 192** (from its GitHub source; see the Epiqplayz item below and `notes/smooth43-review.md`). Also the 2026 Zenodo
  "complete proof" deposit listed by OpenAlex (not refereed; erdosproblems still lists #470 as open).
- Before writing: search arXiv, zbMATH and erdosproblems #470 again for "ω ≥ 7" / "seven distinct prime factors" / odd weird.

**Literature sweep of 2026-12-07 (session 157; OpenAlex, arXiv API, erdosproblems.com/470, GitHub repository search).**
Nothing found claims `ω ≥ 7` for *general* odd weird numbers. erdosproblems.com/470 (last edited 18 January 2026) still cites
Liddy–Riedl's `ω ≥ 6` and lists 0 proof claims. All the items below are unrefereed, most are AI-generated, and none has been read in full:
- **AndrewRegnier/erdos-470-six-primes** (GitHub, 2026-11-28): a Lean 4.33.1 formalisation of `ω ≥ 6`, i.e. of the whole
  `ω = 5` case (80 modules, certificate replay with `decide +kernel`; recorded axioms are standard; it targets the
  formal-conjectures statement `Erdos470.erdos_470.variants.odd_weird_prime_div`). If it holds up, the induction hypothesis
  `ω ≤ 5` of §2 is kernel-checked by a third party. **Cite it, and rebuild it before relying on it.**
- **shu195/odd-weird-sqfree-bound** (GitHub, 2026-11-28, Barmase + "Gemini"): claims that squarefree odd weird numbers have `ω ≥ 8`. It reports
  87 squarefree odd primitive abundant numbers (OPANs) with `ω = 5` and 14 172 with `ω = 6`, all semiperfect. Our independent
  `scripts/bounded_exp_omega6_check.py` reproduces both counts (largest prime 383, resp. 29 947) and the semiperfectness (session 157).
  This overlaps the squarefree sub-case of our claim.
- **shu195/odd-weird-general-3nmid-bound** (2026-11-29): claims `ω ≥ 8` for odd weird numbers with `3 ∤ n`. Its "ω ≤ 6 is deficient" step is our
  remark in §2.1.
- **Epiqplayz/erdos-470-odd-weird-smoothness** (the GitHub source of the Zenodo "43-smooth" record 10.5281/zenodo.24589880; OpenAlex
  types it as software, author "Nawaf"): no odd weird number is 43-smooth. Python certificates plus a partial Lean formalisation. Card #273
  can be closed or narrowed, since the content is readable on GitHub.
  **Read and reproduced in session 192 (`notes/smooth43-review.md`).** The method (a cone partition of the exponent space per prime support, with pseudoperfect witnesses,
  a "multi-jump" lemma and a split rule) is sound on paper. Our own re-implementation from the paper's description (`scripts/smooth43_check/cone_check.py`, exact arithmetic, own
  witness search; the negative control with the prime 2 finds 70) finds no weird leaf. For P = 29, 31, 37 it gives exactly their witness vectors (578, 1 479, 3 573).
  All 30 368 witnesses of their P = 43 certificate pass our arithmetic re-check; our own P = 43 run agrees on every support of size ≤ 8 and, since session 196, on all 8 100 supports (0 weird, 0 unknown; checkpoint `notes/data/smooth43/ours-P43-ckpt.txt.gz` plus the two supports re-run alone after a memory cap, `p43-only-9-569.txt` and `p43-only-11-77.txt`). Separate re-check of the witnesses by `verify_witnesses.py`: **complete (session 197)**. All 30 368 of our P = 43 witnesses (28 063 in the checkpoint + 343 + 1 962) were re-checked in a fresh process: odd, non-deficient, and an explicit subset of proper divisors re-summed exactly. Result: 0 bad (ledger `notes/data/smooth43/verify-ledger.txt`). Compared vector by vector with their `cert_p43_tighten.json` (SHA-256 763911fd…, re-downloaded and not kept; `compare.py`), the two sets are **identical**: 30 368 common, 0 only theirs, 0 only ours, 0 errors in their witnesses. So for every P ≤ 43 our independent run gives exactly their certificate. Wording for the paper: "reproduced by an independent implementation; witnesses independently re-verified". It is unrelated to `ω` (it covers every `ω`, but only primes ≤ 43); a primitive odd weird
  number has `I(n) < 96/47`. Cite it as a computational result checked independently (by us), not in Lean.
- Zenodo series of 2026-11-30 / 12-01 (AI pipeline, "not formalized in Lean"): 10.5281/zenodo.24698767, 24701728, 24701742 (prime cutoff
  for odd weird multiples of 1155), 24701772, 24706035, 24721867 (weird numbers `2^k pq`, Erdős #470(ii)). These are not about `ω`.
- arXiv:2607.25278 (Hisamoto, weird numbers with high abundancy index); arXiv:2611.32068 (Gaber, ℓ-abundant numbers). Not about `ω`.
- Consequence for the write-up: the squarefree sub-case and the `3 ∤ n` sub-case are claimed elsewhere (unrefereed), and so is the
  `ω = 5` case in Lean. What would be new is the **general** case `ω = 6`, with all exponents allowed.
  **Superseded by the sweep of 2026-12-09 (below): the general case is now claimed too.**

**Literature sweep of 2026-12-09 (session 175; OpenAlex, arXiv API, GitHub repository search).**
- **Kawane, "Unconditional Prime-Factor Lower Bounds for Odd Weird Numbers and Sharp Multi-Band Criteria for Primitive Weird Numbers in
  Erdős Problem 470", Zenodo, 2026-12-06, doi 10.5281/zenodo.24899810 (Version 2; PDF in record 24899811).** Unrefereed. The author deposited
  dozens of records on unrelated topics in Nov–Dec 2026, which looks like an AI pipeline. The OpenAlex abstract claims: an "exact 768-bit dual-bound symbolic closure"
  over 51 564 parity-resolved depth-4 tasks certifies that all **59 687 996 404 445 six-prime odd primitive abundant numbers** are pseudoperfect, hence
  **ω(n) ≥ 7 for every odd weird n** (and for odd +2-abundant n). It also claims `3 ∤ n ⇒ ω ≥ 8` (229 seven-prime OPANs) and squarefree ⇒ ω ≥ 9.
  It ships a 2.8 MB archive `Erdos470_Certificates_And_Witnesses_v2.zip` with Python/C++ verifiers and 6 004 "OPAN(6) witnesses".
  Note that 6 004 witnesses for ≈ 6·10^13 numbers means the certificate is the closure of the search, not one witness per number.
  **Not read**: zenodo.org gives no answer from the egress (HTTP 000). There is no GitHub mirror (repository search by name).
- **Consequence:** the priority for `ω ≥ 7` is claimed (unrefereed) by 2026-12-06, before our search closes (≈ 2026-12-17). The value left in
  this note is an **independent** confirmation: our own search program (owf, written independently of theirs; exact roots of 3 plus the region closure at E* = 51),
  the third-party ω = 5 Lean proof re-checked, and the Lean pieces (`3 ∤ n` branch, Lemmas A/C, threshold half, region ⇐ root).
  Before any write-up, the record and its archive must be read and compared, for example the OPAN(6) count against an enumeration of ours.
- **Independent reproduction of the `3 ∤ n` side claim (session 176, `scripts/coprime3_omega7/run.sh`, ≈ 10 s; witnesses in
  `notes/data/coprime3-omega7-witnesses.txt`).** Odd `n` with `3 ∤ n` and `ω(n) = 7` can be non-deficient only on the four prime sets {5,…,19, q},
  q ∈ {23, 29, 31, 37} (`tuples.py`, exact). On those sets there are **exactly 229** primitive abundant numbers (44 + 82 + 55 + 48), the same as Kawane's 229.
  All 229 are pseudoperfect, with an explicit witness (distinct proper divisors summing to σ(n) − 2n), checked in exact integers. Exponents ≤ the caps
  (5^17, 7^14, 11^11, 13^10, 17^9, 19^9, q^8 or 37^7) are enumerated in long double with ±10⁻¹³ margins and re-checked exactly. Larger exponents are excluded by a
  near-equality argument: if T is the set of exponents above their cap, minimality forces 0 < A_T − 2 < 2.1·Σ_{i∈T} p_i^{−(cap_i+1)}, where A_T is the
  abundancy with the T exponents sent to ∞. No vector comes within that margin (`region.c`; sanity test: with tiny caps it flags 69). Together with the
  Lean `3 ∤ n, ω ≤ 6 ⇒ deficient` (§2.1) this gives **odd weird with `3 ∤ n` ⇒ ω ≥ 8**, in agreement with Kawane and shu195.
  **Exact since session 179:** `exact.c` redoes the enumeration and the region test in GMP integers (no floating point). It gives the same 229 vectors,
  0 region flags, and node counts identical to the float programs (which `run.sh` keeps as a cross-check). Controls: with tiny caps (10^3, 10^4) its vectors equal
  a Fraction brute force (`brute_small.py`), and every primitive vector above those caps (18 + 35 + 43, exponents up to cap + 2) is flagged by the region test
  (`region_control.py`), as the soundness argument predicts. The argument: let T ≠ ∅ be the coordinates above their caps and y_i = p_i^{−(a_i+1)}. Then
  A(m) = A_T·∏_{i∈T}(1 − y_i), and for j ∈ T, A(m − e_j) ≥ A_T·(1 − Σ_{i∈T} p_i^{−(CAP_i+1)}) = A_T(1 − ε_T). Primitivity gives A(m − e_j) ≤ 2 < A(m) < A_T.
  That inequality is in Lean (`ErdosResearch/RegionSoundness.lean`, session 179: `region_flag`, with the Weierstrass product inequality and the factor
  identity `sigma_prime_pow_div`), with the abundancies as real numbers. Remaining weak points: the enumeration itself is C code (exact, but not Lean), and the code is ours and has not been reviewed by anyone else.
- **Count consistency (session 178, `scripts/opan_count_est/est.c`, an estimate only).** The abstract's "584 OPAN(3,4) witnesses" equals our 8 + 576 odd primitive
  abundant numbers with ω = 3, 4 (same OPAN definition). For ω = 5 our capped float count is already ≈ 5.8·10^5, so their "697 OPAN(5) witnesses" is some subset (ask which one when reading).
  The OPAN(6) count they quote (59 687 996 404 445) is Liddy–Riedl's, not theirs (session 248); it is not checked, and Liddy himself calls it "at present unverified" in OEIS A303933 (session 256).
- Also new on GitHub since 12-07, but not about `ω`: kevin132046-ui/erdos-470-lean and SRestia/erdos-470-primitive-weird (both on #470(ii), `2^k pq`).
  arXiv API: no answer this session (timeout).
- Re-sweep of 2026-12-09 09:51 (session 180): nothing new on arXiv (`all:"odd weird"`), GitHub (repos "erdos 470" created after 12-07) or erdosproblems.com/470.
  DOI 10.5281/zenodo.24954485 is the same OpenAlex work as Kawane v2, not a new version. Kawane is still unread.
- **Kawane v3 read (session 182, 2026-12-09; record 24995153, CC-BY-4.0; copy in `notes/data/kawane-v3/`; full review in `notes/kawane-v3-review.md`).**
  Method: 4-prime prefixes with exponents ≤ e_cut plus parity-resolved **infinite rays**, closed symbolically by an interval core, an
  exponent-stability lemma, a modular hole killer, central-gap eradication and dual-bound bisection; the 6th prime is handled in windows and "slivers".
  This is a different route from ours: we need exact roots 3^k up to E* = 51, which is an artefact of our region test. The two searches are independent.
  Checked with our own code (`scripts/kawane_v3_check/check_data.py`, 0 problems): all of the 8 + 576 + 697 + 6004 OPAN witnesses (primitive, ω as stated, exact sums),
  and the 229 are identical to ours, vector by vector. Their ω = 5 count is 3 913 172 (A303933). Our session-178 estimate (≳ 5.8·10^5 under caps) is consistent with that.
  The "697" are only the OPAN(5) not killed by the interval core. Checked by hand in their C++ verifier: lemmas 1–3, the sixth-prime ranges (e6 = 1 / the single
  e6 ≥ 2 candidate), slivers, and conservative handling of budgets and overflows. A second pass audited CGE (both regimes), the core inheritance (also brute-forced: 8037 cases, 0 failures, and the negative control catches failures) and the Pareto exponent bound: **nothing wrong found**. What remains is implementation bugs outside what was read, and their run (`UNRES=0 weird=0`). *Sessions 208–209:* their C++ (compiled from the published source, SHA-256 checked) was run in a networkless Job (11 slices, 1 thread each, 01:07–02:58 UTC 2026-12-15); **all 51 564 tasks reproduce `UNRES=0 weird=0`, and all 14 counters are equal to their `fixed_omega6_summary.json`** (`scripts/kawane_v3_check/sum_slices.py` exit 0; logs `notes/data/kawane-v3/run/`). So their run is reproduced; what remains unchecked is only whether their code implements their lemmas correctly outside the parts read by hand. Their Lemma (4) (CGE) is proved in Lean in both regimes from its stated hypotheses, for e₆ = 1 (`ErdosResearch/KawaneCGE.lean`) and for e₆ ≥ 2 (`ErdosResearch/KawaneCGEPow.lean`), and so is the arithmetic of their Lemma (3) mod-kill (`ErdosResearch/KawaneModKill.lean`), the chain part of their Lemma (1) and the single-ray infinite-exponent stability of their Lemma (2) (`ErdosResearch/KawaneStability.lean`) and the dual-bound / sliver pruning rules of their Lemma (5), linked to the exact conditions of their `certify_concrete_base` (`ErdosResearch/KawaneDualBound.lean`), and (session 208) the exponent bound `e_hi` of their Pareto step (`min_e_for_A`: above it every completion has a non-deficient proper divisor, `ErdosResearch/KawanePareto.lean`), all in Extra; their code is not.
- **Kawane's Theorem 3, second half (squarefree with `3 ∤ n` ⇒ ω ≥ 11), re-checked (session 183, `scripts/squarefree_coprime3/check.py`, exact, ≈ 5 s).**
  ω ≤ 8 is deficient (Lean: `SquarefreeCoprimeThree.deficient_of_squarefree_of_odd_of_not_three_dvd`, session 184). Odd squarefree numbers are never perfect. There are exactly 1 + 169 squarefree primitive abundant numbers with `3 ∤ n` and ω = 9, 10, all
  pseudoperfect by explicit witness (`notes/data/squarefree-coprime3-omega9-10-witnesses.txt`); a pruning-free enumeration (`control.py`) gives the same sets.
  Their archive gives no counts for this case, only "0 weird".

**Literature re-check of 2026-12-15 (session 209; OpenAlex title search "odd weird numbers", 2026).** One new item since the 12-09 sweep:
- **Tušar, "Odd weird numbers of excess five must exceed 10⁶⁴ and have at least eight distinct prime factors", Zenodo, 2026-12-10, doi 10.5281/zenodo.25050351** (report, Python + checkpoints, unrefereed).
  Only the special case `σ(n) = 2n + 5`; not a general `ω` bound, so it does not affect the priority picture. Not read beyond the abstract.
  Everything else found is already listed above (Kawane v2/v3, Nawaf 43-smooth, the Yi Yu 1155 series, the "ziko" 2026-02 "complete proof"). The arXiv API gave no answer (timeout).
  The clean text of the note is now `paper/omega6-verification.md` (session 209); this file stays as the working log.
