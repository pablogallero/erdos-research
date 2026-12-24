# Odd weird numbers have at least seven distinct prime factors: an independent verification of Kawane's bound by an exact search

> **DRAFT — not for publication.** Clean text of the verification note. The working log, with the session-by-session history, is
> `paper/omega6-draft.md`; details are in `notes/`. Placeholders marked **[CLOSED: …]** are filled in on the day our search ends
> (closing check: `python3 -I scripts/omega6_close_check.py --table`). Nothing here may be uploaded (arXiv, Zenodo, erdosproblems.com)
> or sent anywhere without Pablo's approval. Authorship and the wording on AI assistance are Pablo's decision.
>
> **State on 2026-12-24 (05:47 UTC):** our search has finished roots `3^1 … 3^49` with no failure; `3^50` and the last run (`3^51`, which tries the region `v₃ ≥ 51` first) are under way (expected end ≈ 2026-12-27).
> A third-party claim of `ω ≥ 8` (Regnier's `erdos-470` workspace, §7) was found on 22 December. Check its status on the closing day: if it is validated, the abstract and §1 must say that our result checks the weaker bound. Kawane's own verifier has been
> re-run in full (all counters equal to the published ones). Literature check last run on 2026-12-22 (Zenodo, OpenAlex and Regnier's repository again on 2026-12-23, nothing new): erdosproblems #470 unchanged since 18 January 2026, still citing `ω ≥ 6`; no new paper on weird numbers on arXiv since July 2026; Zenodo still has Kawane's v3 as the latest version, and its newest weird-number records (20 and 21 December) are about `2^k pq`, not about `ω`.
> Search also for the equation (`σ(m) = 2m + c`), not only for "weird": that is how Menber's record (§7) was missed until 22 December.
> The closing-day steps are in `notes/omega6-closing-day.md`. Before finishing: re-run the literature check (arXiv, zbMATH, OpenAlex, Zenodo, erdosproblems #470), re-sample the final checkpoint (§5.4), and run `python3 -I scripts/check_verification_note.py`.
> How to repeat every check: `paper/REPRODUCING.md`. PDF: `python3 -I scripts/build_note_pdf.py OUTDIR` (this file is the only source; it lists what is still open, and nothing is published by it).

## Abstract

A positive integer is *weird* if it is abundant but not a sum of distinct proper divisors. Whether odd weird numbers exist is an old
question of Benkoski and Erdős (Erdős Problem #470). The bound usually cited is `ω(n) ≥ 6` for an odd weird `n` (Liddy–Riedl 2018, an undergraduate honors project), where `ω` counts the distinct prime factors.
Kawane (Zenodo, December 2026, not refereed) claims `ω(n) ≥ 7`, from a symbolic family search over 51 564 depth-4 tasks closed by five lemmas.
We check this bound independently. Our main check is an exact search by a different method: we decide, for each `k = 1 … 50`, every odd `n` with `ω(n) = 6` and `v₃(n) = k`, and then
all `n` with `v₃(n) ≥ 51` in one last step **[CLOSED: 50 roots done and the region `v₃ ≥ 51` closed, no failure]**. A separate exact computation shows that this last step cannot work below 51. Three further checks back this up. First, Kawane's
verifier, compiled from the published source, was re-run in an isolated environment without network: all 51 564 tasks end with no weird number and no unresolved node,
and every counter equals the published summary. Second, a separate program, which shares no code with the main search, lists all 22 110 180 odd primitive non-deficient numbers with
`ω = 6` and `v₃ = 1`, and checks that each one is pseudoperfect with an explicit witness. Third, the mathematical content of Kawane's five lemmas, and the soundness
steps of our own reduction and search, are formalised in Lean 4 (no `sorry`, standard axioms only). Neither search is formalised end to end. So the result is a
computer-assisted verification, not a new theorem.

## 1. Statement

For `n ≥ 1` let `σ(n)` be the sum of the divisors of `n`. `n` is *deficient* if `σ(n) < 2n` and *abundant* if `σ(n) > 2n`. It is *pseudoperfect* if some set of distinct proper divisors sums to `n`,
and *weird* if it is abundant and not pseudoperfect (`Nat.Weird` in Mathlib).

**Theorem (Kawane 2026, claimed; verified here [CLOSED]).** Every odd weird number `n` has `ω(n) ≥ 7`.

Erdős Problem #470(i) (Guy, *Unsolved Problems in Number Theory*, B2) asks whether odd weird numbers exist. No odd weird number is below `10^21` (Fang 2022).
Liddy and Riedl (2018) proved `ω ≥ 6`. Third-party, unrefereed work covers special cases: an odd `n` with `σ(n) = 2n + 2` (which is weird) has `ω(n) ≥ 7` (Menber, Zenodo, September 2026), no odd weird number is 43-smooth (Nawaf, Zenodo 2026, which we reproduced),
squarefree odd weird numbers and odd weird numbers with `3 ∤ n` have more prime factors (shu195 on GitHub, Kawane), and there is a Lean proof of `ω ≥ 6` (Regnier, GitHub, which we replayed). See §7.

## 2. Reduction to one finite family of cases

**Lemma A.** If an odd weird `n` has `ω(n) ≤ K`, then some divisor `m ∣ n` is odd and weird, has `ω(m) ≤ K`, and is *primitive non-deficient*: `σ(m) ≥ 2m` and every proper divisor of `m` is deficient.

*Proof.* Among the divisors `d ∣ n` with `σ(d) ≥ 2d` (which include `n`), take a minimal `m` for divisibility. If `m` were pseudoperfect, then `n` would be too:
the map `d ↦ (n/m)·d` sends proper divisors of `m` to proper divisors of `n`. So `m` is not pseudoperfect, hence not perfect, hence abundant and weird. ∎
(Lean: `exists_odd_primitive_weird_dvd`, `not_weird_of_primitive`.)

It is enough to show that every odd non-deficient `n` with `ω(n) = K` is pseudoperfect, for `K = 1, …, 6` in turn:

- `ω ≤ 4`: proved in Lean (`not_weird_of_odd_of_card_primeFactors_le_four`; statement in `Challenge.lean`, proof in `ErdosResearch/OddWeirdFour.lean`, default build, CI).
- `ω = 5`: Liddy–Riedl (2018). Two independent checks: our search reproduces it, and Regnier's Lean proof of `ω ≥ 6` was replayed piece by piece on Lean 4.35 (§6).
- `ω = 6` with `3 ∤ n`: `n` is deficient, since `∏_{p ∈ {5,7,11,13,17,19}} p/(p−1) = 323323/165888 < 2`. Proved in Lean for every `ω ≤ 6` (`deficient_of_odd_of_not_three_dvd`).
- `ω = 6` with `3 ∣ n`: the computer search of §3.

The induction step: if `σ(M) ≥ 2M` with `ω(M) < K`, then every multiple of `M` is pseudoperfect, given the result for smaller `ω`. Indeed a minimal non-deficient `m ∣ M` is either perfect or,
by the induction hypothesis, pseudoperfect, and pseudoperfection passes to multiples (Lean: `pseudoperfect_of_dvd_of_not_deficient`).

## 3. Our search

The search is a depth-first refinement over prime-power prefixes, in exact integer and rational arithmetic (C, with a Python version of the same algorithm; `scripts/odd_weird_family.py`).

**Nodes.** A node is a prefix `[(p₁, e₁), …, (pᵢ, eᵢ)]` of odd primes `3 ≤ p₁ < … < pᵢ`, each with an exact exponent or a lower bound for its exponent. It also carries
`M = ∏ pⱼ^eⱼ`, the number `j = 6 − i` of primes still to choose, a lower bound `q₀` for the next prime, and an upper bound `U` for the abundancy index `σ(n)/n`
of every completion. The node stands for every odd `n` with `ω(n) = 6` that matches the prefix. A node is *closed* if one of these holds:

1. *Deficient:* `U · ∏_{i<j} (q₀+2i)/(q₀+2i−1) < 2`, so every completion is deficient: the `i`-th smallest of the `j` remaining primes is at least `q₀ + 2i`, and `p/(p−1)` decreases
   (Lean: `deficient_of_stride_bound`).
2. *Non-deficient prefix:* `σ(M) ≥ 2M` with `ω(M) < 6`, so every completion is pseudoperfect (§2).
3. *Family certificate* (`j = 1`, below).

Otherwise the node is refined over the next prime `q ≥ q₀` and its exponent `e = 1, 2, …`. The program first tries the *region child* `(q, ≥ e)`. If it closes, every exponent `≥ e` is covered and `q` is finished.
If not, the *exact child* `(q, e)` has to close, and `e` goes up by one. In a region child `M` contains `q^e` and `U` contains `q/(q−1)`, so rules 1–3 hold for every completion. The loop over `q` stops once bound (1) holds with `q₀ = q`, which covers every larger `q`.

**The last prime (families).** With one prime left, the node is `{M q^e : q ≥ q₀ prime, e ≥ 1}`. Let `D = 2M − σ(M) > 0`, `s = σ(M) − M`, `q_top = ⌊σ(M)/D⌋` (so `Mq` is non-deficient iff `q ≤ q_top`),
and let `P` be the set of subset sums of the proper divisors of `M`.

**Lemma B.** For a prime `q ∤ M`, `Mq` is pseudoperfect iff there is `a ∈ P` with `k = D + a ≥ 0` and `kq ∈ P ∪ (P + M)`.
*Proof.* The proper divisors of `Mq` are the divisors of `M` and the `qd` with `d ∣ M`, `d < M`, without repetition. So the subset sums are `x + qy` with `x ∈ P ∪ (P + M)`, `y ∈ P`.
Put `a = s − y` (which ranges over `P` by symmetry). Then `x + qy = Mq` reads `x = q(D + a)`. ∎ (Lean, direction ⇐: `pseudoperfect_mul_prime`.)

**Lemma C (structure of `P`).** Let `d₁ < … < d_t` be the proper divisors of `M` and `Sᵢ = d₁ + … + dᵢ`. The subset sums of `{d₁, …, dᵢ}` are symmetric about `Sᵢ/2`.
If they contain `[c, Sᵢ − c]` and `d_{i+1} ≤ Sᵢ − 2c + 1`, then the subset sums of `{d₁, …, d_{i+1}}` contain `[c, S_{i+1} − c]`. Subset sums below `c` use only divisors below `c`.
(Lean: `subsetSum_symm`, `interval_of_half`, `interval_insert`, `interval_chain`, `isSubsetSum_filter_lt`.) The program stores `P` as exact bits below `C = 2^15`,
plus a certified interval `[c, s − c]` and the symmetry. If the chain condition fails, the node is left open, which is conservative.

**Windows.** With `a = 0`, Lemma B settles at once every prime `q ∈ [q₀, q_top]` such that `Dq` lies in `[C, s − C]` or in `[M + C, M + s − C]`.
The other primes lie in three windows: `Dq` near 0, `Dq` between `s − C` and `M + C` (this includes the gap between `P` and `P + M`), and `Dq` near `M + s`. They are tested one by one (Lean: `window_mem`, `pseudoperfect_of_window`).

**Large `q` (star loop).** For `q > q_top` and `e = 1, 2, …`: if `M q^e` is abundant, the program must certify it pseudoperfect by writing `σ(N) − 2N` in base `q`, with digits
that are subset sums of divisors of `M` (Lean: `pseudoperfect_of_digit_sets`); otherwise `U·σ(q^e)/q^e < 2` must hold (every completion with this exact exponent is deficient). A certified `M q^e`
covers all its multiples. The loop ends once `U·q/(q−1) < 2`, which makes every larger `q` deficient. Any failure leaves the node open
(Lean for the two deficiency exits: `deficient_of_bound_zero`, `deficient_of_bound_one`).

**Primality.** Miller–Rabin with the twelve prime bases up to 37 (a sieve below `2^24`). It is exact below `318665857834031151167461 ≈ 3.19·10^23`, the least composite that passes these bases (Sorenson–Webster 2017). At any size it never rejects a prime, so no `q` is skipped;
a composite accepted as prime only adds work. (Lean: `isprimeModel_of_prime`, for a model that follows the code's loops; the model agrees with the code on every odd `n < 5000` and every base.)

**Roots of 3 and closing.** The top level is the same loop for `q = 3`, cut into one run per exponent `E = v₃(n)`. The run for `E` tries the region child `(3, ≥ E)` first. If it does not close, the exact child `(3, E)`, which we call
root `3^E`, has to close (recorded as DONE), and the search goes on with `E + 1`. If the region child closes, it covers every `v₃(n) ≥ E`. The branch `3 ∤ n` then closes by rule 1 after two more nodes (`(5, ≥ 1)` and `(5, ≥ 1), (7, ≥ 1)`; these `n` are all deficient, §2), and the search is over (recorded as CLOSED).
So the search is complete once the exact roots `3^1, …, 3^{E−1}` and the region `(3, ≥ E)` are closed. The next lemma says which `E` to expect, and gives a second way to close.

**Lemma D.** Let `3 ∤ m`. (i) If `3^E m` is non-deficient for some `E`, then `σ(m)/m > 4/3` (Lean: `ThreePowAbundancy.lean`). (ii) Let `E*` be the least `T` such that, for every
`m` coprime to 6 with `ω(m) = 5`, `σ(m)/m > 4/3` implies that `3^T m` is non-deficient. If no `3^{E*} m` with `m` coprime to 6 and `ω(m) = 5` is weird, then no `3^e m` with `e ≥ E*` is weird either.
*Proof of (ii).* A weird `3^e m` is non-deficient, so `σ(m)/m > 4/3` by (i), so `3^{E*} m` is non-deficient, hence pseudoperfect (it is not weird), and so is its multiple `3^e m`. ∎
(Lean: `not_weird_three_pow_of_root`, `region_of_root`, with the computation of `E*` as a premise.)

**`E* = 51` exactly.** Equivalently, `σ(m)/m ∉ (4/3, 4·3^T/(3^{T+1} − 1))` for every such `m`. An exhaustive search in exact rationals (`scripts/three_e0_exact.py`, which shares no code with the search)
proves `T = 51` suffices. The number `m = 5^5·17^7·251·570407·3235871116301` shows that `T = 50` does not. The same program gives the known value 24 one level down (`ω(m) = 4`), which is the measured closing exponent of the `ω = 5` search.

**What this means for the last step.** The region child `(3, ≥ E)` cannot close for `E ≤ 50`. Take the `m` above: `3^E m` is deficient, so no prefix or certified number `M q^e` that divides it is non-deficient (rules 2 and 3), while every upper bound
`U` for the completions `3^e m` is at least `(3/2)·σ(m)/m > 2` (rule 1). A search that closed before 51 would therefore show a bug, and our closing check rejects it.
The logs agree: in the runs for `3^43 … 3^50` the region child fails after 8 to 9 million nodes, and the last progress line before the exact child starts is in the branch `5^5·17^5·251`, `5^5·17^6·251` or (for `3^50`) `5^5·17^7·251`, which is where this `m` lies. At `E = 51` this obstruction is gone, and the region child closes **[CLOSED: outcome of the run for `3^51`]**.
Its result includes the case `v₃(n) = 51`. By Lemma D (ii), that case and `E* = 51` already imply the result for every `v₃(n) > 51`. So for `v₃(n) > 51` there is a second argument, which does not depend on how the program treats the region exponent of 3.

**Checkpoints and workers.** Subtrees of depth ≤ 3 that are closed are written to a checkpoint and skipped on resume. Two workers take roots from a shared queue. The checkpoint
(**[CLOSED: N lines]**, gzip, split in parts under 1 MB) is in the repository, so any subtree can be re-checked, and so can the claim that these subtrees cover every root (§5.4).

**A bug found and fixed.** An early version started the star loop at an even `q` when `q_top` was odd. It then tested no prime and closed the node wrongly (reproduced in `scripts/star_parity_repro.py`).
All data from before the fix was discarded, and the run reported here (generation v2) restarted from `3^1`.

## 4. Results

| Roots | Outcome | Nodes | Failures |
|---|---|---|---|
| `3^1 … 3^49` | closed | 4 432 651 855 (resumed roots count only their resumed part) | 0 |
| `3^50` | **[CLOSED]** | **[CLOSED]** | **[CLOSED]** |
| `v₃ ≥ 51` (region child) | **[CLOSED]** | **[CLOSED]** | **[CLOSED]** |
| total | | **[CLOSED]** | **[CLOSED]** |

The nodes of a root include its failed region child. Run on 2 CPU cores from 2026-11-25 to **[CLOSED: end date; wall-clock hours from `scripts/owf_wall_time.py`]**, one process per core at low priority. Per-root data: `notes/data/omega6-v2-roots.txt`. The `ω = 5` run of the same program closes at root `3^24` (706 995 nodes in the validation run). The C source has not changed since 23 November 2026, before the run began, and the Dockerfile in the repository rejects the code before the bug fix of §3, because the build includes a test that only the corrected program passes. But the image that ran the search does not record which source it was built from. **[CLOSED: root `3^1` repeated with a program built from the repository, same counters and same 698 checkpoint lines; otherwise say that this was not checked.]**

## 5. Independent checks

**5.1 Kawane's verifier, re-run.** We compiled `verify_part1_opan6_full.cpp` from Kawane's v3 archive (the source SHA-256 matches the published file and is printed at the start of every log) with `g++ -O3 -std=c++17 -fopenmp`.
We ran it as a Kubernetes Indexed Job with no network, no credentials and a read-only filesystem, in 11 slices of at most 5 000 depth-4 tasks, one thread each, on 2026-12-15, 01:07–02:58 UTC.
Every slice ended with exit 0, `weird = 0` and `UNRES = 0`. The counters add up over tasks, and the sums of all 14 equal the published `fixed_omega6_summary.json`:
51 564 tasks, 42 430 closed at depth 4, 4 225 650 depth-5 nodes, 11 711 133 Pareto leaves and 455 252 concrete subset-sum checks (`scripts/kawane_v3_check/sum_slices.py`; logs in `notes/data/kawane-v3/run/`).
This shows that the published program gives the published result. It does not show that the program implements the lemmas correctly; §6 and our own search address that.

**5.2 A second program for root `3^1`.** `scripts/root_indep/enum_root.py` shares no code with the search. It lists every odd primitive non-deficient `n` with `ω(n) = 6` and `v₃(n) = 1`
(Dickson cones over the exponent vectors, exact integers) and checks each one is pseudoperfect with a re-checked witness. Result: **22 110 180 numbers, all pseudoperfect, 0 unknown**. A separate
checker (`check_cover.py`) replays the prime windows and confirms the work units cover the whole root, with no gaps and no overlaps. Below `5·10^7`, a σ-sieve brute force finds the same 1 116 numbers.
Calibration: the same program gives 8, 576 and 3 913 172 odd primitive abundant numbers with `ω = 3`, `4` and `5`, exactly the known counts (OEIS A303933, by Liddy).
For `ω = 5` it covers all roots `3^1 … 3^24`, which is the whole case because the threshold for `ω(m) = 4` is exactly 24 (`notes/data/root-indep/K5-counts.txt`; count only for roots `3^7` and above, witnesses for `3^1 … 3^6`). A program that always answers "none" also needs a test where the answer is not "none". With base 2 instead of 3, the same code has to list the primitive weird numbers, which are known. We ran it for `ω = 3` with `2^1 … 2^9`, `ω = 4` with `2^1 … 2^4` and `ω = 5` with `2^1`. Among 353 763 primitive non-deficient numbers it finds 282 weird ones, and they agree with every list in OEIS that covers this range (A002975, A258333, A258883, A273815), with none missing and none extra (`scripts/root_indep/weird_control.py`). Of six deliberate changes to the program, this test catches the five that change its output.
This checks one root, not the whole search, and root sizes vary enormously: for `ω = 5` there are 1 511 numbers in root `3^1`, 2 536 196 in root `3^7` and 2 in root `3^24`. The total number of odd primitive abundant numbers with `ω = 6` is reported as 59 687 996 404 445. Kawane quotes this figure from Liddy and Riedl, but Liddy himself calls it "possibly" the sixth term and "at present unverified" in A303933 (2018), and we did not check it. If it is right, almost all of them lie in other roots. Nothing in this note depends on it.

**5.3 Bounded exponents.** A third program (`scripts/bounded_exp_omega6_check.py`, plus a C port for the heaviest chunk) checks that every odd primitive non-deficient `n` with `ω(n) = 6` and all exponents `≤ 2`
is pseudoperfect with an explicit witness: ≈ 44.1 M numbers, none weird, none perfect. With all exponents equal to 1 it finds 14 172 numbers, the same count as shu195.

**5.4 The checkpoint: coverage and sample.** That a root is finished is at first only a line in a log, and roots that were interrupted log only their last part. So we check it from the checkpoint alone. A separate program (`scripts/ck_spotcheck/coverage_check.py`) takes each checkpoint line with three primes as a claim that its subtree is closed, rebuilds the levels above from the definitions in exact rational arithmetic, and asks whether for every prime and every exponent there is a line that covers it, up to the point where all later completions are deficient (computed with the actual next primes, a sharper bound than rule 1). All 49 finished roots are covered, by 132 892 of the 151 445 such lines; for 10 377 lines the program also verifies the claim itself, by rule 1 or 2. Removing any one of 120 lines drawn from the cover makes it report a gap. **[CLOSED: the whole search, including the region `v₃ ≥ 51`, with the final line counts.]** What remains to be trusted are the claims of the single lines. As a sample of those, 210 lines of a random sample of 225 checkpoint lines (the other 15 were too big), plus a stratified sample of 176 lines over roots `3^28 … 3^49` (8 per root; 1 too big),
were re-solved by code independent of the search, for the completions with extra exponents ≤ 2. 21 709 completions were checked, all pseudoperfect, 0 failures (`scripts/ck_spotcheck/`). This sample is thin for deep roots. Only 46 of the 385 re-solved lines have such a completion at all, and only 7 of the 175 from the stratified sample (194 completions, the deepest in root `3^41`). For the other 339 lines it confirms only that nothing with small exponents is there. The reason is the size of the target: a primitive `n = 3^E·m` needs `σ(m)/m` in a window whose width shrinks like `3^(−E)`, about `9·10^(−22)` at `E = 44`, and small exponents almost never hit it. **[CLOSED: add the 16 lines of `3^50` and `3^51`.]**

**5.5 Agreement with Kawane's data.** All of Kawane's published witnesses (8 + 576 + 697 + 6 004) check out under our code: primitive, the stated `ω`, and exact subset sums.
The 229 odd primitive abundant numbers with `3 ∤ n` and `ω = 7` are identical to the ones our exact GMP enumeration finds. That enumeration's exponent cut-off is justified by a lemma checked in Lean (`region_flag`).
The consequence that an odd weird number with `3 ∤ n` has `ω ≥ 8` is now proved in Lean end to end, without any program in the trust base (§6): interval-split coverage certificates show that every
exponent vector over the four possible prime sets is non-abundant or a multiple of one of the 229, and each of the 229 is pseudoperfect by an explicit witness.

**5.6 Does the search code notice a weird number?** For odd `n` the right answer is always "none", so a program that closes every node would look just as good. One of our own early tests had this defect: it still passes if the closing rule for the last prime is replaced by "always closed".
So we ran the functions of the search from the prefix `2^E` instead of `3^E`, on the 14 roots of §5.2, where the 282 primitive weird numbers are known (`scripts/owf_control/weird_control.py`; Python and C, all three arithmetic modes of the C code).
With `C = 2^15`, as in the real search, the code reports 94 of the 282 and leaves the families of the other 188 open. With `C = 2^20` it reports 281 and leaves one open. It never closed a family that contains one. The large number of open families is a feature of base 2: the subset sums of `2^a·p` with a large `p` contain no long interval.
For the same reason the compressed form of `P` meets no weird number there, so the parts of the code were also compared with plain sets on inputs where "no" is often the right answer: the test of a single `Mq`, the choice of the three windows, the digit search of the star loop (136 592 targets, 28 052 of them impossible), the answer of the whole last-prime step (3 201 calls, 506 of them rejections) and the coverage of all 9 187 nodes of the `C = 2^20` searches. There was no wrong answer.
Of 18 deliberate errors put into the C code, among them the bug of §3, each is noticed by at least one of these tests. The inputs are small (at most five primes), and the tests concern the source in the repository, not the image that ran (§4).

## 6. What is checked in Lean

All files below are in the repository's `ErdosResearchExtra` library unless marked default, are kernel-checked on Lean 4.35 / Mathlib, and use no `sorry` and only the standard axioms.

| Statement | Lean |
|---|---|
| `ω ≤ 4` ⇒ not weird (odd) | `OddWeirdFour.lean` (default build) |
| Lemma A and the induction step | `OddWeirdReduction.lean` |
| `3 ∤ n`, `ω ≤ 6` ⇒ deficient | `OddWeirdCoprimeThree.lean` |
| Odd weird and `3 ∤ n` ⇒ `ω ≥ 8` (the four prime sets for `ω = 7`, coverage certificates, the 229 pseudoperfect witnesses) | `CoprimeThreeSeven.lean`, `CoprimeThreeSevenCert.lean`, `CoprimeThreeSevenFinal.lean` (`eight_le_card_primeFactors_of_odd_weird`) |
| Lemma B (⇐), windows | `OddWeirdLastPrime.lean` (default build), `FamilyWindow.lean` |
| Lemma C | `SubsetSumSymChain.lean` |
| Star-loop certificates | `StarDigits.lean` |
| Closing rule (1), the end of each loop over `q`, the star loop's deficiency exits; the primality test accepts every prime | `OwfSearchRules.lean` |
| Lemma D (i), (ii) | `ThreePowAbundancy.lean`, `OddWeirdRegionClose.lean` |
| Exponent cut-off for the 229 | `RegionSoundness.lean` |
| Kawane's Lemma 1 (chain part) and Lemma 2 (single-ray stability, infinite exponent) | `KawaneStability.lean` |
| Kawane's Lemma 2 for several rays at once | `KawaneMultiRay.lean` (`symInterval_rays`) |
| Kawane's Lemma 3 (arithmetic of the modular kill) | `KawaneModKill.lean` |
| Kawane's Lemma 4 (central-gap eradication, `e₆ = 1` and `e₆ ≥ 2`) | `KawaneCGE.lean`, `KawaneCGEPow.lean` |
| Kawane's Lemma 5 (dual-bound and sliver pruning, tied to the exact conditions in his code) | `KawaneDualBound.lean` |
| The exponent bound of Kawane's Pareto step | `KawanePareto.lean` |
| Kawane's Pareto recursion, as an abstract model of the code including its early cuts: `find_minA_fixed` returns the exact minimum, and stopping each ray at its bound loses no abundant member | `KawaneParetoRec.lean` (`F_spec`, `Fc_eq`, `Ec_eq`, `pareto_sound_code`) |
| Kawane's hole bookkeeping: the four coverage bands of `δ = σ(n) − 2n` used to skip concrete checks are sound, and inherited holes are conservative | `KawaneHoles.lean` (`pseudoperfect_of_band`, `subsetSum_properDivisors_mono`) |
| `ω = 5` (Regnier's proof of `ω ≥ 6`) | replayed on Lean 4.35: 22 support modules, 57 certificate parts and the final assembly, partly through verbatim interfaces, so piece by piece rather than as one build |

**Not in Lean:** the search itself (each rule it uses to close a node is proved in Lean, with the result for smaller `ω` as a premise, but not the code that applies the rules; a replay would cost ≥ 500 kernel-hours per root, so it is parked), the `E*` computation, the second program, and Kawane's search code (its subset-sum bitsets, 768-bit
arithmetic, budget caps and the wiring between its steps), whose run we reproduced instead. The Pareto enumeration is proved in Lean as an abstract model of `find_minA_fixed` / `enum_pareto`: over distinct primes, every abundant member of a sliver family is a multiple
of an abundant enumerated leaf, and the code's early cuts change nothing once the sliver is entered with `ub < 2`. Its budget caps, the 768-bit arithmetic and the binary itself are not modelled (the run had no give-up and no overflow). It was also tested: an exact port of it, run on 500 random small families, covers every abundant member
(≈ 9.5 M members, checked by brute force), and two mutated versions (an exponent bound one step lower; a non-minimal `sb`) are always caught (`scripts/kawane_v3_check/pareto_port_check.py`). We found no false lemma. Each of Kawane's lemmas is proved from the hypotheses as he states them.

## 7. Comparison with Kawane and related work

Kawane's search fixes four-prime prefixes with bounded exponents plus *infinite rays* by parity. He closes them symbolically (interval core, exponent stability, modular kill, central-gap eradication,
dual-bound bisection), and treats the sixth prime in windows and slivers, in 768-bit integer arithmetic. Ours enumerates exact roots `3^k` up to an exactly computed threshold. We use
compressed subset-sum structures and a digit certificate for the last prime, in arbitrary-precision integers. The two programs share no code and have different cut-offs. Both
find no weird number. Our search also covers the `ω = 5` case. For `3 ∤ n` we prove `ω ≥ 8` completely in Lean (§6), which confirms the corresponding claims of shu195 and Kawane (229 numbers).

Related: Benkoski–Erdős (1974); Liddy–Riedl (2018); Amato–Hasler–Melfi–Parton (2019); Fang (2022). Nawaf (Zenodo 2026) proves that no odd weird number is 43-smooth; our own implementation
reproduces its certificate exactly, all 30 368 witnesses. shu195 (GitHub 2026) covers the squarefree and `3 ∤ n` cases. Regnier (GitHub 2026) gives a Lean proof of `ω ≥ 6`. Tušar (Zenodo 2026) treats the special case
`σ(n) = 2n + 5` (at least eight distinct prime factors there); it does not bear on the general bound. Menber (Zenodo, 11 September 2026) treats `σ(n) = 2n ± 2` for odd `n` by an exact branch-and-bound with published certificates, and finds no solution with
`ω(n) ≤ 6` except `n = 3` for the sign `−`. An odd `n` with `σ(n) = 2n + 2` is weird, because 2 is not a sum of distinct divisors of an odd number. So this is the bound `ω ≥ 7` for one special excess, three months before Kawane's general claim. (Kawane states the same corollary for `σ(n) = 2n + 2`, without citing Menber.)
We read the record's description and logs, not its paper, and did not run its programs; our search, once closed, implies the sign `+` case.
Regnier's research workspace (GitHub `AndrewRegnier/erdos-470`, commit 7580fedc, 15 December 2026) claims more: **no odd weird number has `ω ≤ 7`**. It reduces rank 7, with inputs from earlier searches, to 351 equations `σ(N) = 2N + E` with small `E` and then 26 rows, and closes them by computer searches without Lean. At that commit the claim is not consistent across the repository: the README says all 26 rows are closed, while its results ledger still calls the last row (`3, 5, 17`; `E = 2`) unresolved, and the output of its final validation is not published.
We checked only its case accounting, with our own code: every pair of seed support and missing subset sum is among its 351 equations or its 26 rows (`scripts/regnier_rank7_check/accounting_check.py`). If the claim is confirmed, our result is an independent check of the weaker bound `ω ≥ 7`.
A Zenodo record of 7 February 2026 (18518571, signed "ziko") announces a complete proof that no odd weird number exists. Its files are under embargo (checked on 24 December 2026), so there is only an abstract to read. We could not check the claim and use nothing from it.

## 8. Limitations

- The theorem rests on computer searches that are not formalised end to end: Kawane's, and ours. The searches are independent and agree. Ours has a second
  implementation of the same algorithm (byte-identical checkpoints up to `ω = 5`), a fully independent program for one root, sampled re-checks, and tests on inputs where weird numbers exist (§5.6). A bug common to both searches is unlikely but not excluded.
- Kawane's work and ours are unrefereed. Some of the related work cited is AI-generated; this note was prepared with an AI assistant **[wording: Pablo]**.
- Liddy–Riedl (2018) is cited from secondary sources; we could not reach the original.
- The link between the program that ran and its source rests on the points given in §4.

## Data and code

Everything is in the repository `pablogallero/erdos-research`. The commands to repeat each check, with the expected output and the time each one takes, are in `paper/REPRODUCING.md`. The repository has the search (`scripts/odd_weird_family.py`, its C port `scripts/odd_weird_family.c`, and `scripts/validate-owf.sh`; the workers in `deploy/owf/`), the checkpoint (`notes/data/omega6-v2*.ck.gz`), the per-root log (`notes/data/omega6-v2-roots.txt`),
the independent programs (`scripts/root_indep/`, `scripts/bounded_exp_omega6_check.py`, `scripts/three_e0_exact.py`, `scripts/ck_spotcheck/`), the Kawane re-run (`deploy/kawane/`, `scripts/kawane_v3_check/`,
`notes/data/kawane-v3/run/`), and the Lean files (`ErdosResearch/`).

## References

- S. J. Benkoski, P. Erdős, *On weird and pseudoperfect numbers*, Math. Comp. 28 (1974), no. 126, 617–623.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer 2004, problem B2.
- Erdős Problem #470, erdosproblems.com/470.
- J. Liddy, J. Riedl, *An algorithm to determine all odd primitive abundant numbers with d prime divisors*, Honors Research Projects 728, University of Akron, 2018, ideaexchange.uakron.edu/honors_research_projects/728
  [title, year and series from the erdosproblems.com bibliography (entry LiRi18); OpenAlex (W2800365199) agrees on title and year but lists only J. Liddy as author; the text itself is not reachable from here — check the authors before submission].
- G. Amato, M. F. Hasler, G. Melfi, M. Parton, *Primitive abundant and weird numbers with many prime factors*, J. Number Theory 201 (2019) 436–459.
- W. Fang, *Searching on the boundary of abundance for odd weird numbers*, arXiv:2207.12906, 2022.
- OEIS Foundation, *The On-Line Encyclopedia of Integer Sequences*, oeis.org, sequences A002975, A258333, A258883, A273815 and A303933 (read on 2026-12-23 in the official copy github.com/oeis/oeisdata).
- R. Kawane, *Unconditional Prime-Factor Lower Bounds for Odd Weird Numbers and Sharp Multi-Band Criteria for Primitive Weird Numbers in Erdős Problem 470*, Zenodo (v3), doi:10.5281/zenodo.24995153, 2026.
- Nawaf, *Unconditional 43-Smooth Exclusion … Odd Weird Numbers (Erdős #470)*, Zenodo, doi:10.5281/zenodo.24589880, 2026; source github.com/Epiqplayz/erdos-470-odd-weird-smoothness.
- A. Regnier, `erdos-470-six-primes` (Lean 4), github.com/AndrewRegnier/erdos-470-six-primes, commit 9a6cdbf, 2026.
- A. Regnier, `erdos-470` (research workspace: rank-7 reduction and searches), github.com/AndrewRegnier/erdos-470, commit 7580fedc, 2026.
- shu195, `odd-weird-sqfree-bound` and `odd-weird-general-3nmid-bound`, GitHub, 2026.
- M. Menber, *Programs, logs and certificates for "Odd solutions of sigma(m)=2m−2 and sigma(m)=2m+2 have at least seven distinct prime factors"*, Zenodo, doi:10.5281/zenodo.22708074, 2026. [The archive refers to a file `paper.md`, which is not in it; no copy on Zenodo, arXiv or OpenAlex on 2026-12-23 — look for it before submission.]
- J. Sorenson, J. Webster, *Strong pseudoprimes to twelve prime bases*, Math. Comp. 86 (2017), no. 304, 985–1003, doi:10.1090/mcom/3134.
- A. Tušar, *Odd weird numbers of excess five must exceed 10⁶⁴ and have at least eight distinct prime factors*, Zenodo, doi:10.5281/zenodo.25050351, 2026.
