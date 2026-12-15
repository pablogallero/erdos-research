# Kawane v3 (Zenodo 10.5281/zenodo.24995153): reading and comparison with our ω = 6 (session 182, 2026-12-09)

Card #309, answered by Pablo on 2026-12-09: zenodo.org is now in the egress.

## Provenance

- Record 24995153 (concept 24899810), published 2026-12-09, author Reid Ryo Kawane (R4 Industries Kauai LLC), licence **CC-BY-4.0**
  (so the copy in the repo is allowed, with attribution). Unrefereed preprint.
- Files, stored in `notes/data/kawane-v3/` (see `SHA256SUMS`):
  - `kawane-erdos470-v3.pdf`: 8 pages, 757 588 bytes, md5 7b0f32cc… (matches the Zenodo API).
  - `kawane-erdos470-v3.zip.part00..02`: the 2 796 150-byte zip, split because of the repo's 1 MB limit. Reassemble with
    `cat kawane-erdos470-v3.zip.part* > x.zip`. SHA-256 c63626429c…b66b88a matches the hash printed in the PDF.
- The text was extracted with pypdf, installed in /tmp (poppler is not available). The README inside the zip still says "(v2)", and page 1 cites the v2 DOI. Both are cosmetic.

## What it claims (Part I, the part that overlaps our work)

- **Theorem 1:** every odd weird number has ω ≥ 7. Every one of the 59 687 996 404 445 OPAN(6) (Liddy–Riedl's count) is pseudoperfect, by an exact 768-bit
  branch-and-bound: 51 564 "parity-resolved depth-4 tasks". Of these, 42 430 are killed at depth 4 and 9 134 go to depth 5 (4 225 650 nodes, 0 unresolved, 0 weird). The same holds for odd
  σ(n) = 2n + 2.
- **Theorem 2:** 3 ∤ n ⇒ ω ≥ 8, from the 229 OPANs on {5,…,19, q ∈ {23,29,31,37}}. **Theorem 3:** squarefree ⇒ ω ≥ 9 (confirming Amato–Hasler–Melfi–Parton), and
  squarefree with 3 ∤ n ⇒ ω ≥ 11.
- Part II (primitive weird numbers 2^k p q: a multi-band criterion, Melfi's constant improved from 1/10 to 1/√6, records) and Part III (DRAT) do not overlap with us, and I did not review them.

### Method, in short (from the PDF and the C++ verifier)

Prefixes of the first 4 primes take exponents e ≤ e_cut (4 for p = 3, 3 for p = 5, 2 otherwise) plus two **infinite rays** of fixed parity, `e_cut+1+2k` and `e_cut+2+2k`.
The rays are handled symbolically by five lemmas:
1. an interval core (sums of proper divisors cover `[A, s(m)−A]`, with explicit low holes);
2. "K-dense infinite-exponent stability" (the core persists as the exponent of a ray grows);
3. a modular killer for the holes (`G | gcd(m, σ(m))`, and `δ ≡ 2 mod 4` when `4 | σ(m)`);
4. central-gap eradication (CGE);
5. dual-bound bisection (`I_lo` / `I_ub`), with "slivers" of the sixth prime closed by Pareto/Dickson enumeration.

The 5th prime takes e ≤ 2 plus rays 3 + 2k / 4 + 2k. The 6th prime is handled in "windows" around the uncovered δ.

## Comparison with our ω = 6 (generation v2, `paper/omega6-draft.md`)

| | Kawane v3 | ours (owf v2) |
|---|---|---|
| Claim | ω ≥ 7, CLOSED | ω ≥ 7 only once roots 3^1…3^51 are DONE (E* = 51, exact) |
| Unbounded exponents | symbolic rays + stability lemma (any e ≥ e_cut) | explicit root 3^k for k ≤ 51; region test + Lean `OddWeirdRegionClose` beyond that |
| Arithmetic | exact 768-bit C++ (own bignum) | exact (Python ints / C port) |
| Status | finished, "0 unresolved" (their run) | roots 3^1…3^38 DONE, nfail 0 (read 2026-12-09 23:05); 3^39 and 3^40 running; 3^41…3^51 still to do |
| Formal backing | none (no Lean) | Lean for the reduction, Lemmas A–C, window, region and star loop (Extra); the search itself is not in Lean |
| 3 ∤ n, ω = 7 | 229 OPANs | **the same 229, vector by vector** (checked below) |
| ω = 3 / 4 / 5 | 8 / 576 / 3 913 172 (A303933) | 8 / 576 matched our estimate (session 178) |

Our E* = 51 is a property of **our** method (the region test at a fixed root), not of the problem. Kawane avoids it with lemma (2). The two approaches are independent,
which is what makes our run valuable as a cross-check if theirs is correct.

## What I checked (session 182)

**Data, with our own code** (`scripts/kawane_v3_check/check_data.py`, which parses the JSON as data and does not run their code; about 3 s): **0 problems.**
- The 8 + 576 OPAN(3,4), the 697 concrete OPAN(5) and the 6004 OPAN(6) "d5_concrete_e1" samples all pass: n equals the product, σ and δ are as stated, n is odd, ω is as stated,
  n is abundant and **primitive**, and the witness consists of distinct proper divisors summing to δ. The 15 odd abundant numbers pass the witness check.
- **The 229 (3 ∤ n, ω = 7) are identical to ours** (`notes/data/coprime3-omega7-witnesses.txt`): 229 in common, 0 on either side only.
- The task file has 51 564 tasks (42 430 `d4_full_kill` and 9 134 `d5_resolved`), consistent with the PDF.
- The arXiv references [9] Fang 2207.12906 and [10] Hisamoto 2607.25278 exist and match.

**Code read** (`scripts/verify_part1_opan6_full.cpp`, 1754 lines; read in full before deciding whether to run it):
- It has no network, files or `system` calls. The Python scripts only open the data files, and `verify_part2_and_part3.py` uses `subprocess` only to call drat-trim/gp, which are optional.
- Overflows end in `FATAL` (exit 3). Budget caps (Pareto 500 000, DFS 3·10^7 nodes, split depth 80, e ≤ 160/200/250) end in `UNRES`, `ok_all=false`, or "weird" (ALERT).
  All of these are conservative. Integers > 2^64 are treated as prime in the windows, which is also conservative (more checks).
- **Checked by hand and correct:**
  - Lemma (1): the inductive condition `d_j + 2A − 1 ≤ Σ_{i<j} d_i` and the symmetric low holes.
  - Lemma (2): stability via `y = p^e d'` scaled by p, plus 1, and `D(p m0) = p D(m0) − σ(u)`. It also holds with several rays at once (the LHS scales by ≥ q).
  - Lemma (3): `δ = σ(m) − p6 D(m p6^{e6−1})`, and the G / 2-adic guarantees for every e6, including odd rays (`p+1 | σ(p^E)`, E odd).
  - The sixth prime: `e6 = 1 ⇔ p6 < σ(m)/D(m)`, while e6 ≥ 2 forces `p6 = ⌈σ(m)/D(m)⌉ < 2m/D(m)` (an interval of length 1, so at most one prime). The code checks exactly that.
  - Slivers: "`p6 ≤ P_lo` ⇒ a multiple of `m_lo p6` (abundant)" is correct (non-primitive, or exactly `m_lo p6`, which is checked).
  - The upper-bound pruning `ub · Π q/(q−1)` over consecutive primes is exact near 2 (rationals).
- **Checked in the second pass (same session):**
  - (a) CGE, lemma (4). The **k = 1 regime** (`p6 ≥ D + 2A`) is exact. `D ≥ 2` (an odd exponent) together with δ in the gap gives `p6·D < m + A`. The code condition `5A ≤ m(1 − 4/p)`
    implies the condition that is needed, `m ≥ 2D + 5A` (since `2D < 2(m+A)/p`). It also holds for e6 ≥ 2, **with `D = D(m)` itself** (correction, session 186: their Pareto leaf l.1050–1066 uses `D5 = D(m5)` and computes δ directly; `D(m·p6^{e6−1})` is not needed). Lean: `ErdosResearch/KawaneCGEPow.lean`.
    **General-k regime, also checked:** the key fact is `D(m) < 2m/p6` for EVERY e6, because `m·p6^∞` must be abundant. Then:
    - the threshold is `δ − s + A < D(m) + 2A`;
    - if `p6 < D(m) + 2A`, the shifts `p6·k` (k a subset sum of proper divisors of m; the gaps are at most gmax) step by at most `p6·gmax ≤ (D+2A)·gmax`;
    - `(gmax+2)(D+2A) ≤ m+1` follows from `(gmax+2)(2m/p+2A) ≤ m`, which is `lhs1 ≤ rhs1`;
    - the k = 1 regime needs `m ≥ 2D + 5A`, which follows from `5A ≤ m(1−4/p)` (that is `lhs2`);
    - `p6·k` and `x` are disjoint divisors (p6 ∤ x).

    It is monotone in m along the rays (A and gmax are fixed by lemma 2). The variant at the Pareto leaf (l.1061–1066) uses `D5` directly and is the same argument.
  - (b) The **inheritance** of the 4-prime core to `m4·p5^e5` (`gmax·p5 ≤ s−2A+1`, `s·p5+1 ≥ D+2A`). Brute-force test with our own re-implementation of their core
    definition (`scripts/kawane_v3_check/inherit_check.py`): in every case the actual subset sums of `m5` cover `[A, s(m5)−A]` and keep every low value outside the inherited holes.
    Results: `inherit_check.py 5000000 normal 3000` gives **8037 cases (351 m4, p5 < 3000, e5 ∈ {1,2}), 0 failures**, and the first run (MAX 5e6, p5 < 400) gave 7183 cases, 0 failures. **Negative control** (`inherit_check.py 2000000 control 3000`, primes that violate `gmax·p5 ≤ s−2A+1`): 14 failures in 338 cases, so the test does detect breakage.
    The bound `p_tree_max = ⌊4·den/D_ub⌋` of `full_kill` is correct, with slack (`(1+x)² ≤ 1 + D/num` for `x ≤ D/(4den−D)`; worked out by hand).
  - (c) The Pareto bound: `min_e_for_A` uses `A(e) = A_∞·(1 − p^{−(e+1)})`, so above `e_hi` every completion that is abundant at ∞ is already abundant (non-primitive).
    This is correct **if** `bestA` really is the minimum over completions.
    **`find_minA_fixed` is checked too.** At first sight its pruning `nxt ≥ 2` at positions < 5 (l.941, 981) discards completions, and with `!sf → return` (l.1109)
    that would be a gap. But slivers/Pareto are only entered with `ub_rat < 2` (l.1188), and `ub` bounds every partial product before p6, so that pruning never fires.
    Also, once any non-pruned completion exists, it has `A < 2(1+1/p6)`, which is ≤ any pruned one.
  - (d) One silent exit: in `certify_concrete_base`, the e6 ≥ 2 loop does `break` without an alert if `p2^e` reaches the 768-bit limit (lines 802 and 852). By my estimate (`p2^e ≲ p2·σ(m)`) it should never trigger, but there is no counter for it.
  - (e) The task invariant `tasks.size() == 51564` is hard-coded, so it is self-consistency, not evidence.
- **Not run.** This sandbox has neither g++ nor `unshare -n`, so I cannot guarantee "no network", as Pablo required. CPU: the node's 2 CPUs belong to owf.
  If it is ever run, it should be in a Job without network: `g++ -O3 -std=c++17` and `--slice 0 5000 --threads 1`, compared against `fixed_omega6_summary.json`.

## Assessment and consequences for us

- The preprint is serious and coherent. The checkable data are exact, and after the second pass the **five lemmas and their code conditions are sound** as far as I can tell.
  I also checked that the inheritance conditions are monotone along the rays: `s(pm0) ≥ p·s(m0)` and `D(pm0) < p·D(m0)`, so checking at `m_lo` is enough, and it holds for every e5.
  **What remains unverified:**
  - (1) that the C++ has no implementation bug beyond what I read: for example the inherited `low_holes` of pc4, or `verify_symbolic_propcore` on rays at slot 5;
  - (2) that it really outputs `UNRES=0 weird=0`: we only have their `fixed_omega6_summary.json`, because nobody has reproduced the run;
    **→ DONE (session 209, 2026-12-15): reproduced in full in the networkless Job, all 51 564 tasks, all 14 counters equal (see Session 209 below).**
  - (3) refereeing.

  Point (2) is the cheapest next check, but it needs a networkless Job with g++, which is Pablo's call.
- **Priority:** if it is correct, "ω ≥ 7 for odd weird" is Kawane's (public since 2026-12-06), and our result can only be an **independent confirmation** by a
  different method, with partial Lean backing. The draft (`paper/omega6-draft.md`) is reframed that way. It is never uploaded without Pablo.
- owf continues as it is: low cost, and it is the independent cross-check. It does not justify more resources. A **discrepancy** (FOUND) would be the important result.
- Next step: reproduce their run (point 2), in a networkless Job with g++. A slice first, then all of it, compared against `fixed_omega6_summary.json`. That is Pablo's call (CPU and sandbox).
  The audit on paper has nothing left that is cheap.

## Session 183 (2026-12-10): Theorem 3, squarefree with 3 ∤ n ⇒ ω ≥ 11, checked independently

- Their archive states only "omega_7_to_8_abundant_count 0, omega_9_weird 0, omega_10_weird 0" (`part1_odd_weird_omega7_and_controls.json`), with no counts and no witnesses.
- Our own exact check `scripts/squarefree_coprime3/check.py` (Fractions and integers only, ≈ 5 s, no code shared with theirs):
  ω ≤ 8 is deficient (`∏_{p=5..29}(1+1/p) < 2`); an odd squarefree n is never perfect (`2^ω ∣ σ(n)`); there are **exactly 1 (ω = 9) + 169 (ω = 10)**
  squarefree primitive abundant numbers with 3 ∤ n, and every one of them has an explicit set of distinct proper divisors summing to σ − 2n, re-checked exactly
  (`notes/data/squarefree-coprime3-omega9-10-witnesses.txt`). Control `control.py`: plain enumeration over prime combinations (no pruning) gives the same 1 + 169 sets.
  The "ω ≤ 8 ⇒ deficient" step is now also proved in Lean (session 184, `ErdosResearch/SquarefreeCoprimeThree.lean`, Extra:
  `deficient_of_squarefree_of_odd_of_not_three_dvd`, `nine_le_card_of_squarefree_abundant`; standard axioms, no sorry). The 1 + 169 enumeration is not in Lean.
  ⇒ **their claim holds.** Its first half (squarefree ⇒ ω ≥ 9, with 101 053 625 squarefree OPAN(7)) is AHMP 2019 and is not re-checked: too heavy for the CPU owf needs.
- Pablo decides on card #329 whether to reproduce their ω = 6 run in a networkless Job, and whether our note stays worth writing.

## Session 185 (2026-12-10): CGE regime k = 1 (e₆ = 1) proved in Lean

- `ErdosResearch/KawaneCGE.lean` (Extra; standard axioms, no sorry):
  - `pseudoperfect_cge_k1`: m deficient (s = s(m) < m, D = m − s ≥ 2), core `[A, s − A]` ⊆ SS(proper divisors of m) (`SymInterval`), q prime with q ∤ m,
    q ≥ D + 2A, m ≥ 2D + 5A, mq abundant and δ(mq) = s(mq) − mq in the central gap `(s − A, m + A)` ⇒ **mq is pseudoperfect**
    (δ − q ∈ [A, s − A]; star-loop certificate with digits δ − q and 1, `StarDigits.pseudoperfect_of_digits`, e = 1).
  - `two_D_add_five_A_le`: `p·D < 2m` (from `D(m) < 2m/p₆`) and their code condition `5A ≤ m(1 − 4/p)` (as `5Ap + 4m ≤ mp`) ⇒ `2D + 5A ≤ m`.
  - `pseudoperfect_cge_general` (**general-k regime**): subset sums of the proper divisors of m with gaps ≤ g on [0, s], core [A, s − A], q ≥ 3 prime, q ∤ m,
    `q g + 2A ≤ s + 1`, mq abundant and δ > s − A ⇒ mq pseudoperfect (k = first subset sum with qk ≥ δ − s + A, `first_shift`). The upper end δ < m + A is NOT needed here.
  - `qg_add_two_A_le`: `q < D + 2A` and their `(gmax + 2)(D + 2A) ≤ m + 1` ⇒ `q g + 2A ≤ s + 1`.
- Not vacuous: `scripts/kawane_v3_check/cge_k1_instances.py 300000` finds 3 k = 1 instances with m < 300 000 (e.g. m = 35595, q = 659, A = 3, δ = 35550)
  and general-regime instances already at m = 315 (q = 11, A = 3, g = 2).
- So **Lemma (4) for e₆ = 1 is now Lean-checked in both regimes** (from the hypotheses as stated; whether their code computes A, gmax and the conditions correctly is not).
- **Still on paper only:** the e₆ ≥ 2 variant (`D(m p₆^{e₆−1})`), lemmas (1)–(3), (5), and of course their C++.

## Session 186 (2026-12-10): CGE for e₆ ≥ 2 proved in Lean

- `ErdosResearch/KawaneCGEPow.lean` (Extra; standard axioms, no sorry; ≈ 38 s):
  - `pseudoperfect_of_shift`: `σ(n) = 2n + x + q z`, `x ∈ SS(divisors m)`, `z ∈ SS(properDivisors m)`, `n = m q^e` (e ≥ 1) ⇒ n pseudoperfect (star-loop digits x, z, 0, …).
  - `mul_D_lt_two_mul`: `m q^e` abundant ⇒ `q·D(m) < 2m` (the "key fact" of the second pass, now proved).
  - `pseudoperfect_cge_k1_pow` (k = 1, e ≥ 2): σ(m) even (some odd exponent), `m q` deficient (forced by e ≥ 2 for primitive n), `q ≥ D + 2A`, `m ≥ 2D + 5A`,
    `m q^e` abundant and δ in the central gap ⇒ pseudoperfect. Detail found while proving it: the lower end `δ − q ≥ A` needs `q ≤ s − 2A + 1`, which for e ≥ 2
    comes from `σ(m) < qD < 2m` with D even (D = 2 is then impossible, D ≥ 4 gives 2q < m). **D even is genuinely used**; their `any_odd` guard supplies it.
  - `pseudoperfect_cge_general_pow` (any e ≥ 1): gaps ≤ g, `q g + 2A ≤ s + 1`, `m ≥ 2D + 5A`, δ in the central gap ⇒ pseudoperfect. Unlike e₆ = 1, the upper end δ < m + A IS used here
    (to keep the first shift below q·s); the leaf code checks it.
  - `leaf_general_cond`: their leaf condition `(gmax + 1)(D + 2A) ≤ s − 2A + 1` with `q < D + 2A` ⇒ `q g + 2A ≤ s + 1`.
- So the Pareto-leaf skip (l.1060–1066: `any_odd`, δ in the gap, `(gmax+1)(D5+2A) ≤ s5−2A+1`, `m5 ≥ 2D5+5A`) is sound for every e₆: if `q ≥ D + 2A` the k = 1 theorem applies
  (e₆ = 1: `KawaneCGE.pseudoperfect_cge_k1`; e₆ ≥ 2: here), otherwise the general one with `leaf_general_cond`.
- Non-vacuity: `scripts/kawane_v3_check/cge_pow_instances.py 100000` finds 20 general-regime instances with e ≥ 2 (e.g. m = 4995, q = 11, e = 2, A = 109, g = 2, δ = 4170).
  **No k = 1 instance with e ≥ 2 found** (`cge_pow_k1_search.py 300000000`: 47 smooth candidates with D² < 2m; the two that pass the q/A tests have δ inside the core, not in the gap).
  That branch may be (almost) vacuous; the theorem is still correct.
- **Lemma (3) / mod-kill, also in Lean** (`ErdosResearch/KawaneModKill.lean`, Extra, ≈ 14 s; standard axioms, no sorry): `sigma_mul_pow_succ` (σ(m q^(k+1)) = σ(m) + q σ(m q^k), i.e.
  δ = σ(m) − q D(m q^k)); for n = m t coprime, odd, abundant: `G ∣ m ∧ G ∣ σ(m)` ⇒ `G ∣ δ` and `G ∣ σ(m) − δ`; `2 ∣ σ(m)` ⇒ δ even; `4 ∣ σ(m)` ⇒ δ ≡ 2 and σ(m) − δ ≡ 2 (mod 4).
  That is exactly what `check_symbolic_mod_kill` needs to discard a low hole h (h odd, h ≢ 2 mod 4, or G ∤ h) on both sides. Their G is a product of gcd(m/·, σ(p^e)) pieces,
  so `G ∣ m` and `G ∣ σ(m)` hold by construction (on odd rays via p + 1 ∣ σ(p^E), E odd — paper check).
- **Still on paper only:** lemmas (1), (2), (5), the hole bookkeeping, and their C++ / its run.

## Session 187 (2026-12-10): Lemmas (1) (chain part) and (2) (infinite-exponent stability) proved in Lean

- `ErdosResearch/KawaneStability.lean` (Extra; standard axioms, no sorry; ≈ 33 s). Definitions: `Dense K A N` (every proper divisor `d ≥ K` has `d + 2A − 1 ≤ ∑_{w ∣ N, w < d} w`),
  `Bridge A p N` (`N + 2A − 1 ≤ ∑_{w ∣ pN, w < N} w`), `HighPow K p N` (every `y ∣ N` with `p y ∤ N` is `≥ K`; true for `N = p^e u` with `K ≤ p^e`: `highPow_of_pow`, no `p ∤ u` needed).
  - `symInterval_of_dense` (Lemma 1, chain part): the small-divisor interval `[A, S_K − A]` plus `Dense` ⇒ `SymInterval N.properDivisors A`, i.e. `[A, s(N) − A]`.
  - `dense_mul`, `bridge_mul`, `highPow_mul`, `dense_pow_mul` (Lemma 2): all three scale from `N` to `p N`, hence to `p^k N` for every k. Key step `sum_filter_mul_ge`
    (divisors of pM below pd ⊇ p·(those of M below d) ∪ {1}) and `scale_arith` (needs **A ≥ 1**; Kawane has A ≥ 3).
  - `filter_lt_pow_mul`: the proper divisors `< K` of `p^k N` are those of `N`, so the small core is checked once.
  - `symInterval_pow_mul'`: core of `p^e u` (small interval + Dense + Bridge, `K ≤ p^e`) ⇒ `[A, s(p^(e+k) u) − A]` covered for all k.
  - Their bridge test `p·∑_{d' ∣ u, d' < u/p} p^e d' ≥ D(m0) + 2A − 1` is equivalent to our `Bridge` (the divisors of `p m0` below `m0` are those of `m0` plus `p^(e+1) d'`, d' < u/p;
    paper check, not in Lean). The bridge also scales (`bridge_mul`), as the paper says ("the inequality bridges m0").
  - Single ray only: the paper's "simultaneously for all E_i ≥ e_i" (several rays) follows by applying the theorem one prime at a time, since `Dense`/`Bridge` for the
    other prime are again needed at the new base — that bookkeeping is on paper. Not formalised: the low holes `H_low`, the upper band `[m + A, σ(m) − A]`, Lemma (5).
- Non-vacuity / sanity: `scripts/kawane_v3_check/stability_instances.py` (K = p^e for the smallest prime p, minimal A ≥ 1): `3000 2` gives 7 instances (e.g. 315 = 3²·35, K = 9, A = 3),
  0 mismatches against brute-force subset sums of p^k N for k ≤ 2. `20000 3` (≈ 8 min): **58 instances, 0 mismatches** (k ≤ 3).
- **Still on paper only:** Lemma (5), the hole bookkeeping, multi-ray combination, and their C++ / its run.


## Session 188 (2026-12-10): Lemma (5) (dual bounds, ceiling/abundance pruning, sixth-prime slivers) in Lean

- `ErdosResearch/KawaneDualBound.lean` (Extra; standard axioms, no sorry; ≈ 34 s), with `I(n) = Nat.abundancyIndex n = σ(n)/n`:
  - `abundancyIndex_mul` (multiplicative on coprime factors), `abundancyIndex_prime_pow_lt` (`I(p^e) < p/(p−1)`),
    `abundancyIndex_le/lt_prod_primeFactors` (`I(b) ≤ ∏_{p∣b} p/(p−1)`, strict if `b ≠ 1`), `abundancyIndex_mul_le/lt_ub` (`I(ab) < I(a)·∏_{p∣b} p/(p−1)`, i.e. `I(n) < I_ub`).
  - `deficient_of_ub_le_two` (ceiling pruning `I_ub ≤ 2` is sound), `not_deficient_of_lo` / `abundant_of_lo` (abundance pruning `I_lo ≥ 2`: every other box element is a proper
    multiple of a non-deficient number, hence abundant and not primitive; `I_lo ≤ I(n)` is Mathlib's `abundancyIndex_le_of_dvd`).
  - Slivers: `abundancyIndex_mul_prime_anti` + `not_deficient_mul_prime_of_le` ("certified `m·P_lo` kills every prime `q ≤ P_lo`"), `deficient_mul_prime_pow_of_ge`
    (`I(m)·Q/(Q−1) ≤ 2`, `q ≥ Q` ⇒ `m q^e` deficient for all `e`).
- **Link to their code (`certify_concrete_base`, l.744–860), new reading this session:** with `σ = σ(m)`, `D = 2m − σ`: l.748 returns when `D·q_min ≥ 2m`
  (`deficient_mul_prime_pow_of_code`); `p_hi = ⌊(σ−1)/D⌋` bounds the e₆ = 1 loop (`not_abundant_mul_prime_of_code`: `σ ≤ qD` ⇒ `m q` not abundant). For e₆ ≥ 2 they try **only one prime**,
  `p2u = ⌈σ/D⌉`. At first sight this looks like a gap (several primes between `σ/D` and `2m/D`?), but it is not: `2m/D − σ/D = 1`, so the window `σ ≤ qD < 2m = σ + D` holds for at most one `q`
  (`eq_of_window`), and that `q` is `p2u` exactly as the code computes it (`eq_ceil_of_window`, including the `D ∣ σ` case). Primes `q ≤ p_hi` with e₆ ≥ 2 are multiples of the abundant `m q`.
- Sanity / non-vacuity: `scripts/kawane_v3_check/dual_bound_instances.py 20000 400` (≈ 4.6 min with owf running): ≈ 750 k instances of (a)/(b), 537 window cases (`m q` not abundant but `m q^e`
  abundant for some e ≤ 6), **0 mismatches**.
- **Bridge test (Lemma 2) = our `Bridge`, now in Lean:** `bridge_filter_eq` (the proper divisors of `p m0` below `m0 = p^e u` are those of `m0` plus `p^(e+1) d'`, `d' ∣ u`, `p d' < u`;
  disjoint when `p ∤ u`) and `bridge_iff_code` (`Bridge A p (p^e u)` ⇔ `m0 + 2A ≤ s(m0) + p·∑ p^e d' + 1`, i.e. their `p·∑_{d'<u/p} p^e d' ≥ D(m0) + 2A − 1`). This replaces the session 187 paper check.
- **Not formalised:** the Pareto/Dickson leaf enumeration inside a sliver (`find_minA_fixed`; audited on paper in session 182), the hole bookkeeping, multi-ray combination, their C++ run.
  With this, **all five Kawane lemmas (and the bridge test) have their mathematical content checked in Lean from their stated hypotheses**; what is left is bookkeeping and the implementation/run.

## Session 206 (2026-12-14): networkless Job for their C++ verifier, prepared (not run)

- Pablo's task of 2026-12-10, point 2, says: "ejecuta su verificador C++ completo en un Job (sin red)". That answered card #329 (now closed). Sessions have no kubectl, and the cluster tools are read-only,
  so **only Pablo can build and apply the Job**: card **#395**.
- `deploy/kawane/Dockerfile`: the build stage reassembles the zip from `notes/data/kawane-v3/*.part0{0,1,2}`, checks the SHA-256 printed in the PDF (c636…88a), extracts only
  `scripts/verify_part1_opan6_full.cpp` + `fixed_omega6_summary.json` and **compiles** with `g++ -O3 -std=c++17 -fopenmp` (their README command). Nothing of theirs runs at build time, when there is network.
  The runtime image (debian slim + libgomp1) carries the binary, the sha256 of source and binary, and the summary. Portability: `unsigned __int128` and `__builtin_clzll/ctzll`, both fine on aarch64 GCC.
  It was not compiled here: this sandbox has gcc but no `cc1plus`, so no C++.
- `deploy/kawane/job.yaml`: an Indexed Job in `pgal`, with 11 slices of 5000 depth-4 tasks (`--slice i·5000 5000`; the last one has 1 564 tasks), `parallelism 1`, `--threads 1`.
  The network is closed by the namespace's `default-deny`: the only egress allowed is `allow-dns` to kube-dns. On top of that it has `dnsPolicy: None` (nameserver 127.0.0.1),
  no service-account token, no service links, no volumes, a read-only root filesystem and no capabilities.
  It uses `podFailurePolicy` FailIndex on exit codes 1/2/3: these are deterministic results (weird/UNRES/invariant, usage, overflow), so a retry would only repeat them. A crash gets one retry.
  There is no TTL, so the pod logs stay readable.
  CPU: the request is 250m against owf's 2 × 500m ⇒ while owf runs, the Job slows it by about 20 %. Pablo chooses between now and after CLOSED (then `KV_THREADS=2`).
- `scripts/kawane_v3_check/sum_slices.py LOG…`: parses each slice log as data (Built-line invariants; the last `[progress]` line, which has every counter, cross-checked against `FINAL`; `EXIT=0`).
  It checks exact cover of [0, 51 564) without overlap, sums the counters and compares them with `fixed_omega6_summary.json`, read from the zip after the SHA-256 check.
  It covers 14 counters: d4_total/full, d5_total, d5_mod, d5_cwin, slivers, Pareto, concrete checks, UNRES, weird and the d4-loop audits.
  Exit codes: 0 = reproduced, 1 = incomplete, 2 = problem. Tested on synthetic logs: full cover gives 0; a missing slice gives 1; weird = 1, a counter mismatch, an overlap and EXIT=3 each give 2.
  The counters are additive over tasks: each task runs `process_depth4_sub` on its own, so the sum over the slices equals the full run.
- **When the Job exists:** copy each pod log (`mcp__cluster__logs`, pod `kawane-verify-<i>-*`, ~7 lines) to `notes/data/kawane-v3/run/slice-NN.log` and run `sum_slices.py`.
  Exit 0 ⇒ their run is reproduced (point (2) of "What remains unverified" above) ⇒ update draft §5/§6 and the status block. Exit 2 ⇒ look at it before anything else and tell Pablo.

## Session 208 (2026-12-15): their C++ run in the networkless Job — slices 0–7 reproduced, 8–10 running

- Pablo built and applied the Job (card #395): `kawane-verify` in `pgal`, created 2026-12-15 01:07 UTC, image `erdos-kawane-verify:e4bf9eb26680` (= our `deploy/kawane/` at main e4bf9eb).
  `mcp__cluster__ver jobs kawane-verify` shows our manifest unchanged (Indexed, 11 completions, parallelism 1, `dnsPolicy None`, no token, read-only root, FailIndex on 1/2/3).
- Every pod log starts with the build-time `sha256sum`: source `e20ba5ba…a50be scripts/verify_part1_opan6_full.cpp` and binary `44d60919…0bb730`. I recomputed the source hash here from the zip
  parts (zip SHA-256 c636…88a = the one in the PDF): **identical**, so the binary was compiled from exactly the published verifier. `sum_slices.py` now enforces this (source hash = published,
  all slices the same binary hash; negative tests: a changed source hash, two different binary hashes, a missing binary line ⇒ PROBLEM, exit 2).
- **Slices 0–7 (tasks [0, 40 000)) finished, each `EXIT=0`, `weird=0`, `UNRES=0`**, `Built 51564 depth-4 tasks` with the expected invariants. Logs copied verbatim to
  `notes/data/kawane-v3/run/slice-00.log … slice-07.log`. `sum_slices.py` ⇒ exit 1 ("incomplete, no problem so far"): d4_full 33 607 / 42 430, d5_total 2 901 423 / 4 225 650,
  Pareto 4 932 433 / 11 711 133, concrete checks 32 231 / 455 252, and the audit counter `max_fin_e_d4_loop` = 3 already equals the published 3 (it came from slice 5).
  Times (1 thread, sharing the node with owf-1 and a PGAL session): 54, 6, 1.5, 8, 74, 14, 600, 128 s.
- This matches what the 2026-12-09 Claude review saw (0 weird / 0 UNRES in the first 40 000 tasks, run not finished). **The open part is [40 000, 51 564)**: it holds most of the
  remaining Pareto leaves (≈ 6.8 M) and almost all concrete subset-sum checks (≈ 423 k of 455 k). Slice 8 started at 01:22 UTC and had printed nothing by 01:45
  (the verifier prints `[progress]` only at the end of a slice, l. 1725 of the .cpp), so expect hours, not minutes.
- **Next:** when pods `kawane-verify-8/9/10-*` are `Succeeded`, copy their logs to `slice-08/09/10.log` and run `sum_slices.py` (exit 0 ⇒ reproduced: update draft §5/§6 + status block,
  close #395 with the result; exit 2 ⇒ look first, tell Pablo). If a pod is `Failed` (FailIndex on exit 1/2/3) its log is the result: read it before anything else.
- **Lean (session 208): the exponent bound of their Pareto step is now formalised**, `ErdosResearch/KawanePareto.lean` (Extra; standard axioms, no sorry). It covers `min_e_for_A` (cpp l. 895–915) and its use in
  `find_minA_fixed` (l. 962–983). `abundancyIndex_prime_pow_mul_eq`: `I(p^e u) = A_∞ (1 − p^−(e+1))` with `A_∞ = I(u)·p/(p−1)` (p ∤ u). `code_test_iff`: their integer test `(N − 2D)·p^(e+1) > N` (ℕ subtraction) is
  `A < (A − 2)·p^(e+1)` for `A = N/D`. `two_lt_abundancyIndex_of_code(_of_le)`: `A ≤ A_∞` plus the test at `e` ⇒ `I(p^e' u) > 2` for every `e' ≥ e`. `not_primitive_of_min_e_for_A`: for `e' > e`, `p^e' u` is abundant
  and has the non-deficient proper divisor `p^e u`, so stopping at `e_hi` loses no primitive candidate. Not formalised: that their `sb` really is the minimum over the completions (the recursion; paper audit s182, point (c)).
  With this, the closure steps of theirs that are formalised are: Lemmas 1–5 (s185–188) + the Pareto exponent bound; still on paper only: the Dickson/Pareto enumeration itself, the hole bookkeeping, multi-ray combination.

## Session 209 (2026-12-15): their C++ run REPRODUCED in full (point (2) done)

- Job `kawane-verify` is `Complete` (11/11 succeeded, `failedIndexes` empty; start 01:07:13, completion 02:58:13 UTC). Logs of slices 8–10 copied verbatim from the pods
  (`mcp__cluster__logs`) to `notes/data/kawane-v3/run/slice-08/09/10.log`; same source hash `e20ba5ba…` (= published .cpp) and same binary hash `44d60919…` as slices 0–7.
- Slice times (1 thread): 8 = [40 000, 45 000) 4 392 s (the heavy tail: 4 148 157 Pareto leaves, 310 084 concrete checks); 9 = 1 161 s; 10 = [50 000, 51 564) 180 s. Each `EXIT=0`, `weird=0`, `UNRES=0`.
- `python3 -I scripts/kawane_v3_check/sum_slices.py notes/data/kawane-v3/run/slice-*.log` ⇒ **exit 0, "their run is reproduced"**: 51 564 / 51 564 tasks in 11 disjoint slices, and all 14 summed
  counters equal `fixed_omega6_summary.json`: d4_full 42 430, d5_total 4 225 650, d5_mod 2 611 855, d5_cwin 1 515 073, sliver_empty 5 860 801, sliver_unrolled 4 313 605,
  Pareto leaves 11 711 133, concrete checks 455 252, UNRES 0, weird 0, audit 0 / 0 / 3.
- **What this does and does not show.** Their published program, run as published (compiled from the hashed source, no network, no input but the slice bounds), reproduces their
  published result exactly. It does not show that the program correctly implements their lemmas (point (1) above): that rests on the hand audit (sessions 182, 185–188),
  the Lean files on their lemmas (all five + the Pareto exponent bound, Extra) and, independently, on our own exact search (owf, still running, roots 3^1…3^43 done).
- Remaining for Kawane: (1) implementation bugs outside what was read (no cheap check left; our search is the independent check), (3) refereeing (not ours).
- Card #395 closed with this result. The pods are left as they are (Pablo can delete the Job; nothing of ours depends on them any more, the logs are in the repo).


### Session 209, second part: `find_minA_fixed` re-checked (no gap) + differential test of the Pareto enumerator

- **Re-check of the s182 point (c) argument** (cpp l. 921–991, 996–1145, 1188, 1254, 1597, the `process_depth4_sub` / `process_depth5` products).
  The worry: in the `p^∞` sub-call, the branches cut at "partial product ≥ 2" (l. 941, 981) record no leaf, and `if (!sf) return;` (l. 1109) would then skip
  **every** exponent of the ray, finite ones included. That would be a real gap if it could fire. It cannot: Pareto is only entered with `ub_rat < 2` (l. 1188), and `ub_rat` is built everywhere
  as the product over the five primes of `σ(p^e)/p^e` (fixed) or `p/(p−1)` (ray). The bisection keeps that invariant: l. 1254 replaces `p/(p−1)` by `σ(p^e)/p^e`, and branch B keeps the ray.
  So every partial product before p6, with rays at ∞, is `≤ ub_rat < 2`, the cut never fires, and `sf = false` happens only when `cur·suf_inf ≤ 2`, i.e. no completion is abundant at any exponent.
  Given that, "`sb` ≤ the value of every abundant completion" follows by induction over the rays. Take a completion with a ray `r` above its nested `e_hi_r`, and lower `r` to `e_hi_r`. It is
  still abundant (the nested claim + `KawanePareto.two_lt_abundancyIndex_of_code`), and lowering the p6 exponent to the minimal one only decreases the value. The value never increases,
  and the result is a recorded leaf, hence `≥ sb`. Not formalised in Lean (too long for the time left): an abstract model of the recursion would be needed.
- **Differential test** `scripts/kawane_v3_check/pareto_port_check.py` (new). It is a line-by-line exact-rational port of `min_e_for_A`, `find_minA_fixed` and `enum_pareto`, without
  the leaf pseudoperfection test (a separate lemma) and without the 768-bit guards. On random sliver families (5 odd primes, 1–3 rays, `ub < 2`, p6 in the sliver), it checks by brute force that **every abundant member
  of the family** (rays up to `e_min + 24`, `e6 ≤ 24`) is a multiple, inside the family, of an enumerated leaf, that every leaf is abundant, and that the port does not give up.
  Two negative controls: (1) `enum_pareto`'s `e_hi` one step lower at each ray; (2) `find_minA_fixed` keeps the **max** instead of the min, so `sb` is too big. Every mutant that changes the leaves must
  be caught. `rich` mode (2–3 rays, `ub > 1.995`, the largest p6) is needed for control (2) to bite: otherwise each sub-call records only one leaf.
  Results: see the next bullet.
- **Results (exit 0 each):** mixed, 300 families (seed 209): 300/300 pass, 5 820 419 abundant members covered, 382 leaves (max 9 per family, ray exponents up to 18); control 1 caught 11/11, control 2 caught 7/7.
  Rich, 200 families (seed 2093): 200/200 pass, 3 650 219 members covered, 312 leaves (58 families with ≥ 2 leaves); control 1 caught 21/21, control 2 caught 11/11.
  So on these families the enumerator is sound (every abundant member is a multiple of a leaf), and the test is sharp enough to see an `e_hi` one step too low or an `sb` that is not the minimum.
  Limits: small supports (first 60 odd primes), brute-force caps (rays ≤ e_min + 24, e6 ≤ 24), and it tests our port, not their binary (whose run is reproduced, §Session 209).

## Session 210 (2026-12-15): the Pareto recursion (`find_minA_fixed` / `enum_pareto`) in Lean, as an abstract model

- New `ErdosResearch/KawaneParetoRec.lean` (Extra; standard axioms `propext, Classical.choice, Quot.sound`, no sorry). This closes the piece listed as "not formalised" in sessions 188 and 208–209
  (that `sb` really is the minimum, and that the `e_hi` bounds lose no abundant member).
- **Model.** A family is a list of positions, each fixed (`e = e0`) or a ray (`e = emin + step·k`). Each has a factor `f e` (= `I(p^e)`) and a limit `L` (= `p/(p−1)`). The sixth prime is the last position, a ray `1 + k`.
  `F ps cur` is `find_minA_fixed`. At a ray it makes the call at infinity (`cur·L`), which gives `sub`. Then it takes the min over `k ≤ khi` of the calls at `cur·f(emin + step·k)`, where `khi` is the first `k` with `sub/L · f(e_k) > 2`.
  That test is `min_e_for_A`'s, by `KawanePareto.code_test_iff` + `abundancyIndex_prime_pow_mul_eq`. `E ps cur` is `enum_pareto`, with the same bounds. At the last position the generic ray rule records exactly one leaf,
  the least `e6` with value > 2: that is the code's `idx == 5`.
- **Theorems.** `F_spec`: if `F = some v`, then `v` is the value of an abundant member. Every abundant member has value ≥ `v`, and `F` is `some` as soon as one exists (exact minimum).
  `E_mem`: every leaf is an abundant member. `E_complete`: every abundant member is componentwise ≥ a leaf. `F_eq_none_of_ub` / `E_eq_nil_of_ub`: the pruning `cur·suf_inf ≤ 2 → return` changes nothing.
  `primePos_good`: real positions satisfy the hypotheses (`0 < f ≤ L`, `f` monotone, `f → L` along each ray with step ≥ 1, via `I(p^e) = L(1 − p^−(e+1))`). `pareto_sound`: in numbers. Over distinct primes, every
  abundant member `N` has an abundant leaf `l` with `num l ∣ N` (so a pseudoperfect leaf covers `N`).
- The proof is the s209 induction, now checked. In the case `e > e_hi`, the minimiser `R*` at infinity has `val R* ≤ val R` (minimality). So `(e_hi, R*)` is abundant (`khi_spec`), and `(e_hi, R)` is abundant and below `(e, R)`.
- **The early cuts are in Lean too (same session).** `Fc` / `Ec` are `F` / `E` with the code's cuts put back: `cur·suf_inf ≤ 2 → return`, `nxt ≥ 2 → return` at a fixed position before p6 (l. 941), the ray loop exit at
  `nxt ≥ 2` (l. 981 / `break` in `enum_pareto`), and the prefix test at p6 (l. 1039). `Fc` is also used for `khi` inside `Ec`, as the code calls `find_minA_fixed`. `cut_invariant`: if `cur·ub(positions before p6) < 2`, every product compared with 2 is `< 2`,
  and the invariant passes to the recursive calls. `Fc_eq` / `Ec_eq`: under that entry condition (`ub_rat < 2`, l. 1188), `Fc = F` and `Ec = E`. This settles in Lean the s209 worry (a cut inside the call at infinity,
  then `!sf → return`, l. 1109). `pareto_sound_code`: `pareto_sound` for the leaves of `Ec`.
- **Still not modelled:** the ray branch `c_inf ≥ 2` (never taken under the entry condition: `cut_invariant` gives `cur·L < 2`), the 160/200/250 caps and the 500 000 budget (they only cause `UNRES`/`ok_all = false`, and the run had none),
  and the 768-bit arithmetic (overflow ⇒ FATAL, none in the run). Hole bookkeeping and multi-ray combination also stay outside Lean. The model is of the algorithm, written from the code (and from our line-by-line port), not of their binary,
  whose run is reproduced (s209).
- Module: 886 lines, 49 s in `lake build ErdosResearchExtra`, no warnings. `#print axioms` (on a copy of the module): `F_spec, E_mem, E_complete, F/E_eq_*_of_ub, cut_invariant, Fc_eq, Ec_eq, primePos_good, pareto_sound,
  pareto_sound_code` all depend only on `propext, Classical.choice, Quot.sound`.
- **Hole bookkeeping, same session:** new `ErdosResearch/KawaneHoles.lean` (Extra, 14 s, standard axioms). `pseudoperfect_of_band`: for `n = m q^e` (`q` prime, `q ∤ m`, `e ≥ 1`) with the interval core `[A, s(m) − A]` of `m`,
  if `δ = σ(n) − 2n` lies in one of the four bands that `certify_concrete_base` skips (cpp l. 755–830), then `n` is pseudoperfect. The bands are: (1) `[A, s − A]`; (2) `[m + A, σ(m) − A]`; (3) `δ < A`, not a low hole; (4) `σ(m) − A < δ < σ(m)`, with `σ(m) − δ` not a low hole.
  Each band makes `δ` a subset sum of the divisors of `m`, and then `KawaneCGEPow.pseudoperfect_of_shift` applies with `z = 0`. `subsetSum_properDivisors_mono`: holes inherited from a divisor (`pc.low_holes = pc4.low_holes`, l. 1335) are a superset
  of the true ones, so reusing them is conservative. Not checked: the code's bitset DP itself (l. 466–527), which is plain subset-sum DP over a prefix of the sorted proper divisors.
  The Pareto leaf (l. 1050–1058) uses the same four bands, with the symbolic core `pc_sym` and `n = m5·p6^e6`. So `pseudoperfect_of_band` covers that path too: the core at `m5` comes from `KawaneMultiRay.symInterval_rays`, and its holes from
  `subsetSum_properDivisors_mono`. Its `any_odd` branch is CGE (`KawaneCGEPow`), and its `sig5 ≥ 2·m5 → return` is non-primitivity. (The cited line numbers were re-checked against the hashed .cpp this session.)
  Sanity check `scripts/kawane_v3_check/holes_band_check.py 10000 200`: all `m ≤ 10^4` (even ones too, because odd `m` cannot fail at this size) and primes `q ≤ 200`, `e ∈ {1, 2}`: 1 047 band hits (332 / 642 / 66 / 7), 0 mismatches against brute-force pseudoperfection.
  Both mutants are caught (`nohole`: bands 3–4 without the hole test; `widen`: `A − 1`), on 70 = 35·2 (weird).
- **Multi-ray combination, same session:** new `ErdosResearch/KawaneMultiRay.lean` (Extra, 17 s, standard axioms). `bridge_mul_any` / `highPow_mul_any`: the bridge and `HighPow` of a ray prime `q` persist when ANY prime `r` is multiplied in.
  The case `r = q` was s187's `bridge_mul` / `highPow_mul`; the s187 gap was the case `r ≠ q`. `inv_mul`: the invariant (small core, `Dense`, and `Bridge` + `HighPow` for every ray prime) passes from `X` to `r X`. `symInterval_rays`: from a verified core at the base,
  `[A, s − A]` holds for `R·X` for every product `R` of ray primes, i.e. all rays at once and any exponents (Kawane's "simultaneously for all `E_i ≥ e_i`").
  Sanity check `scripts/kawane_v3_check/multiray_instances.py`: with `20000 3 odd`, 8 odd two-ray instances (A ≥ 3, e.g. 1575 = 3²·5²·7 with rays 3, 5, K = 9, A = 3), checked for all `a, b ≤ 3`; with `20000 2` (all N), 911 instances; 0 mismatches against brute force.
- With this, **every mathematical step of Kawane's closure that we identified is Lean-checked from its stated hypotheses**: Lemmas 1–5 (s185–188), the Pareto exponent bound (s208), the Pareto recursion with its cuts,
  the hole bookkeeping and the multi-ray combination (s210). Not in Lean: the code itself (bitset DP, 768-bit arithmetic, caps, the wiring between steps), but its run is reproduced (s209), plus implementation bugs outside what was read.
