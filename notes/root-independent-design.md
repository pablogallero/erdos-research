# Option H: an independent re-check of one exact ω = 6 root (design note, session 198, 2026-12-13)

Status (updated in session 253): **done for root 3^1 (session 208: 22 110 180 numbers, all pseudoperfect, cover complete and disjoint); stopped for the high roots (Pablo, 2026-12-16; last section).**
The text below is the original design. When it was written, this was the next line recommended in `notes/erdos-470.md` (session 198, options table).

## Why

`paper/omega6-draft.md` §5 lists "an independent check of the exact roots" as the main open trust gap. The Lean replay is parked (≥ 500 kernel-hours per root),
`validate-owf.sh` only ties the C port to the Python of the **same** algorithm, and the spot-checks (`notes/ck-spotcheck.md`) only cover the bounded slice
(extra exponents ≤ 2) of sampled checkpoint lines. A second program that decides a whole small root, sharing no code with owf, would close that gap for that root
and would test owf's case split (which subtrees are pruned as deficient or non-primitive), not just its certificates.

## Statement to check for root 3^E

Every odd `n = 3^E·m` with `3 ∤ m`, `ω(m) = 5`, `n` primitive non-deficient, is pseudoperfect (no odd weird numbers in the root).
Equivalently: for every minimal non-deficient exponent/prime configuration (multiples of pseudoperfect numbers are pseudoperfect, so only the minimal ones matter).

## Proposed method (different organisation from owf, same mathematics where unavoidable)

1. Primes `5 ≤ p2 < … < p5` by depth-first search with the exact (Fraction/GMP) bound `ρ(prefix)·Π p/(p−1) > 2` over the remaining slots (as in `scripts/three_e0_exact.py`, own code).
2. Exponents of a fixed prime set: the **cone partition** of `scripts/smooth43_check/cone_check.py` (Lemma 2.1 multi-jump + single jump, witnesses shared by upward closure).
   That code is already independent of owf and checked (P ≤ 43 identical to a third party). Reuse its functions, not owf's.
3. The last prime `q = p6` is free: for a deficient prefix `M` (all five other prime powers fixed by the cone leaf), `M q^e` is non-deficient only for `q` in a window
   `q < σ(M)/(2M − σ(M))`-type bound (exact integer bisection, as in `scripts/ck_spotcheck/spotcheck.py`'s q-window). Inside the window:
   - small windows: test every prime `q` directly (subset-sum witness for `σ(N) − 2N`, re-checked);
   - large windows: Lemma B (`kq ∈ P ∪ (P + M)`), proved in Lean (`OddWeirdLastPrime.lean`), with a **plain bitset** of subset sums of the divisors of `M` (no `Pstruct` compression) when
     `σ(M)` is small enough, else the interval lemma (Lean `SubsetSumSymChain.lean`) re-implemented from the statement.
   - unbounded `e` for `q`: stop when `ρ(M)·q/(q−1) ≤ 2`-type bounds close the cone (Lean `RegionSoundness.lean`).
4. Output: a ledger of (prime set, cone leaf, outcome, witness hash), and a count of minimal non-deficient numbers per root.

## Calibration before any ω = 6 run

- ω = 5 roots (K = 5: closing exponent 24, Liddy–Riedl; Regnier's Lean, replayed in sessions 166–168): the new program must report no weird number for roots 3^1…3^24 of K = 5,
  and its count of minimal non-deficient numbers must match a brute force below some bound.
- Negative control: allowing the prime 2 must find 70 (as in `cone_check.py 7 --with2`).

## Cost and risks

- owf's root 3^1 had 2.3 M nodes (most roots ≈ 1.3·10^8). Only the shallow roots are within reach of Python on a node whose 2 CPUs belong to owf: start with 3^1, chunked by `(p2, p3)`,
  with checkpoints in `notes/data/` (< 1 MB parts) and `nice`, ≤ 25 min per session run.
- Risk: the window for `q` can reach ~10^9 and more (prefixes with `ρ(M)` very close to 2); there, only Lemma B with an interval description is feasible, so the bitset route
  will not always apply. Estimate the window sizes for root 3^1 first (cheap, read-only), then decide.
- Not a proof: it is a second program. It counts as evidence of the same kind as owf, but independent.

## First measurement (session 198): q-window sizes for root 3^1 (`scripts/root_indep/window_est.c`, long double, estimate only)

Prefix exponents ≤ CAP, q-exponent b ≤ BMAX; "PRIM=1" adds the primitivity bound `ρ(n/p_i) < 2` (raises the lower end of the window). ~6 min CPU at CAP 6 (nice 10).

| CAP, BMAX | prefixes | max upper end U | windows by log10(width), PRIM=1 |
|---|---|---|---|
| 3, 2 | 12 349 | 4.6·10^6 | 0: 20 694, 1: 2 212, 2: 1 293, 3: 412, 4: 73, 5: 11, 6: 3 |
| 6, 3 | 334 787 | 1.2·10^8 | 0: 979 855, 1: 14 573, 2: 7 142, 3: 2 176, 4: 490, 5: 100, 6: 15, 7: 2 |

(PRIM=0 at CAP 6: widths up to 10^8.) The prefix count grows ×2–3 per unit of CAP, so the cone partition of step 2 (not a fixed cap) is essential; owf's own
root 3^1 needed only 2.3 M nodes. ≈ 98 % of the windows are narrower than 10 (direct per-prime witnesses are cheap there), but a few hundred are 10^4–10^7 wide:
for those, Lemma B with an interval description of the subset sums is needed (testing every prime would be 10^5–10^6 witnesses each). **Next step for H:** implement step 1–2
(prime DFS + cone leaves, reusing `cone_check.py` functions) for K = 5 first, with direct witnesses only, and calibrate on the K = 5 roots before touching K = 6.

## Session 199 (2026-12-14 00:00–01:40 UTC): steps 1–2 implemented as a plain Dickson enumeration, calibrated on K = 3, 4, 5

**Program:** `scripts/root_indep/enum_root.py K E [--base=3] [--chunk=p2[,p3]] [--list]` (exact integers, no owf code; the only shared code is the witness search of
`scripts/smooth43_check/cone_check.py`, itself checked against a third party in sessions 192–197). It does not use the planned q-window/Lemma B machinery: every free prime starts with an
"unbounded" exponent (bounded by its supremum p/(p−1)); primes are bounded by `ρ_lim(prefix)·(p/(p−1))^r > 2`; a prefix or full cone with `ρ_lim > 2` is split by Dickson's argument
(minimal N with all unbounded exponents := N non-deficient ⇒ either n is exactly that point, or the FIRST unbounded coordinate below N takes a value in [L, N−1] and the earlier ones get the lower bound N:
a disjoint cover, checked by a `dup` counter = 0). Each primitive non-deficient number found is checked directly (n/p deficient for all p) and given a re-checked subset-sum witness.
Soundness argument is in the module docstring. v1 (Fractions + overlapping branches) was 11× slower; v2 gives identical outputs.

**Calibration (all passed):**
- Negative control `--base=2`, K = 3: finds 70 WEIRD (plus 550, 650 pp).
- K = 3, roots 3^1…3^8: 0+2+3+2+1 = **8** = Liddy–Riedl's count of odd primitive abundant numbers with ω = 3 (945, 1575, 2205, 7425, 78975, 131625, 342225, 570375).
- K = 4, roots 3^1…3^16: 13+89+136+126+78+56+41+18+13+5+1 = **576** = Liddy–Riedl / our session 8 count; 0 from 3^12 on.
- Brute force `scripts/root_indep/brute_pnd.c` (σ sieve, all odd n ≤ 5·10^7; 27 s): ω = 3: 8, ω = 4: 291, ω = 5: 3 043. `scripts/root_indep/compare_brute.py` ⇒ 0 mismatches for every K = 4 root and for the K = 5 roots listed below.
- No weird and no UNKNOWN in any K = 3/4/5 root run.
- K = 5 roots 3^1…3^6 (ledger `notes/data/root-indep/K5-roots.txt`): 1 511 / 45 822 / 93 110 / 57 853 / 113 854 / 310 856, all pseudoperfect. Run times 2 / 31 / 100 / 40 / 177 / 504 s (owf on both CPUs).
  Total OPAN(5) = 3 913 172 (A303933) is the end check once all K = 5 roots with non-zero count are done (`run_roots.sh 5 7 30 1500`). **DONE in session 248: exactly 3 913 172** (`notes/data/root-indep/K5-counts.txt`, `--count-only --upper --refine`).

**K = 6, root 3^1 (owf: DONE, nfail 0)**, by chunks (ledger `notes/data/root-indep/K6-E1-chunks.txt`). p2 ∈ {5, 7, 11} (4/3·(p/(p−1))^5 > 2); for p2 = 5, p3 ∈ {7, 11, 13, 17}; for (5, 7), p4 ≤ 103.
Done: 11 (0), 7 (121), (5,17) (35), (5,13) (4 578), (5,11) (239 636, 445 s): 0 weird, 0 unknown; the 296 brute-force numbers ≤ 5·10^7 of the (5, 11/13/17) chunks are matched exactly.
Chunk (5,7) timed out at 1200 s; split by p4: p4 = 67…103 done (26 770 numbers, 0 weird, ≤ 43 s each); p4 = 61 timed out at 90 s. **Open: (5,7,p4) for p4 ∈ {11,…,61}** (14 chunks, timeout ≤ 1500 each; split by p5 if needed).
What this checks: the full list of primitive non-deficient numbers of the root, each with its own witness. That is a stronger, different decomposition than owf's (owf prunes whole subtrees with Lemma B / region tests
instead of listing every number). Agreement on "0 weird" for a root = independent confirmation of that root.

## Session 200 (2026-12-14 02:22–~03:55 UTC): K = 6 root 3^1, chunk (5,7) mostly done

Ledger `notes/data/root-indep/K6-E1-chunks.txt` (new helper `scripts/root_indep/run_chunk.sh K E CHUNK TIMEOUT` prints one ledger line; lists stay in /tmp/ri).
- (5,7,61): 151 642 numbers, 353 s; (5,7,59): 347 789, 714 s. 0 weird, 0 unknown.
- (5,7,53) split by p5 (prime DFS bound ρ_lim(3,5,7,53)·(p/(p−1))^2 > 2 ⇒ 59 ≤ p5 ≤ 211, 31 chunks): all done, 276 973 numbers in total, 0 weird, 0 unknown.
  Cost is very uneven: (5,7,53,109) alone took 593 s (202 568 numbers); every other p5 took ≤ 41 s.
- (5,7,47) split by p5 (53 ≤ p5 ≤ 293, 47 chunks): **46 of 47 done** (107 530 numbers, 0 weird, 0 unknown; the slowest was 151 at 221 s). (5,7,47,149) ran ≈ 20 min and was killed by the background-job limit. A p6 split has 9 557 values (151 ≤ p6 ≲ 10^5) ⇒ add a range option (`--last-range=LO,HI` on the next prime) to `enum_root.py` and split it into a few p6 ranges, or profile first.
- Ledger total so far for root 3^1: 1 155 074 primitive non-deficient numbers in 93 chunks, **0 weird, 0 unknown**.
**Open for root 3^1:** (5,7,47,149) (split by p6), plus (5,7,p4) for p4 ∈ {11,…,43} (11 chunks, heavier as p4 gets smaller: split by p5 from the start, largest p5 first,
`for p in …; do sh scripts/root_indep/run_chunk.sh 6 1 5,7,P4,$p 1500 >> notes/data/root-indep/K6-E1-chunks.txt; done`, p5 bound from ρ_lim(3,5,7,p4)·(p/(p−1))^2 > 2 with exact Fractions).
Background jobs are killed after 30 min unless given a longer `timeout`; set it explicitly. Root 3^1 may need 2–4 more sessions on the shared CPUs.
After that: brute-force comparison (`brute_pnd 50000000 6 1` + `compare_brute.py`) on the /tmp lists (regenerate them; they are not in the repo).

## Session 201 (2026-12-14 04:41–~06:15 UTC): K = 6 root 3^1, p4 = 43 and 41 done (except 2), p4 = 37 started

- New option `enum_root.py --last-range=LO,HI`: the free prime right after the chunk is restricted to [LO, HI) (one more condition in the prime DFS; default unchanged).
  `run_chunk.sh` takes it as an optional 5th argument (ledger line gets `range=LO,HI`). **Validated:** (5,7,47,67) split into p6 ranges 68–200 / 200–1000 / 1000–10^8
  gives 36 + 141 + 2 548 = 2 725 numbers and the union's sha = 7905bd7b61462cfd = the unsplit ledger line.
- p5 bounds checked with exact Fractions (= the float ones): p4 = 47: 53…293; 43: 47…431 (69); 41: 43…571 (92); 37: 41…2591 (365).
- (5,7,43): **all 69 p5 chunks done**, 620 655 numbers, 0 weird, 0 unknown (slowest: p5 = 193, 332 s; 181, 248 s).
- (5,7,41): 90 of 92 done (384 215 numbers, 0 weird); **(5,7,41,283) and (5,7,41,281) TIMED OUT at 600 s** ⇒ split by p6 with `--last-range`.
- (5,7,37): p5 = 2591 down to 1429 done (152 chunks, 118 046 numbers, 0 weird); **open: p5 ∈ [41, 1427]** (213 primes; cost grows as p5 drops).
- Ledger total for root 3^1: **2 006 850 primitive non-deficient numbers in 390 chunk lines, 0 weird, 0 unknown.**
**Open for root 3^1:** (5,7,47,149), (5,7,41,283), (5,7,41,281) [p6 splits, e.g. `run_chunk.sh 6 1 5,7,47,149 600 151,200`, then 200,400 / 400,1000 / 1000,10^9; check the
p6 bound in the code: the union of ranges must cover [p5+2, ∞)]; (5,7,37,p5) for p5 ≤ 1427; (5,7,p4) for p4 ∈ {11,…,31}. Then the brute-force comparison.
Loop helper used (not in the repo, trivial): for each p5 (largest first) `run_chunk.sh 6 1 5,7,P4,P5 600`, append exit=0 lines to the ledger, log TIMEOUT lines; stop starting new ones 35 min before the session ends.

## Session 202 (2026-12-14 07:05–~08:40 UTC): K = 6 root 3^1, (5,7,37) continued

- Loop over (5,7,37,p5), largest first, timeout 600: p5 = 1427 … 1319 done (11 chunks, 89 383 numbers, 0 weird). Cost rises sharply below p5 ≈ 1330
  (1361: 105 s; 1327: 253 s; 1319: 363 s) and **(5,7,37,1307) TIMED OUT at 600 s** ⇒ loop stopped (each further p5 would time out too).
- (5,7,37,1307) split by p6 with `--last-range`: 1309–2000 (194, 2 s), 2000–5000 (536, 7 s), 5000–20000 (3 581, 44 s), 20000–100000 (18 025, 323 s); all 0 weird.
  Range 100000–10^12 (the tail; the DFS loop is bounded by the abundancy condition, so HI = 10^12 covers it): see the s202 entry in `notes/erdos-470.md` / progreso.
- Lesson: for p4 = 37 and p5 ≤ 1307, run each p5 split into p6 ranges from the start (most of the cost is p6 ≥ 2·10^4).
- Tail (5,7,37,1307) range 100000–10^12: 17 062 numbers, 464 s, 0 weird ⇒ **(5,7,37,1307) complete: 39 398 numbers.**
- (5,7,37,1303): ranges 1305–20000 (4 427, 52 s) and 20000–100000 (17 210, 318 s) done; **range 100000–10^12 TIMED OUT at 600 s** ⇒ open (split further, e.g. 10^5–3·10^5 / 3·10^5–10^12, timeout 900).
- Ledger total for root 3^1 at the end of s202: **2 157 268 primitive non-deficient numbers in 408 lines, 0 weird, 0 unknown.**
**Open for root 3^1:** (5,7,47,149), (5,7,41,283), (5,7,41,281) [p6 splits]; (5,7,37,1303) range ≥ 10^5; (5,7,37,p5) for p5 ≤ 1301 (≈ 200 primes, each with p6 splits:
1..2·10^4 / 2·10^4..10^5 / 10^5..3·10^5 / 3·10^5..10^12, timeout 900; ≈ 15–25 min per p5 and growing ⇒ ≥ 50 CPU-h for p4 = 37 alone); (5,7,p4) for p4 ∈ {11,…,31}.
**Cost reassessment:** at this rate root 3^1 alone needs on the order of 10^2 CPU-h (p4 < 37 will be even denser). That is too much for a session's spare CPU (owf has the 2 CPUs).
Next session should first profile `enum_root.py` on (5,7,37,1303, ≥10^5) (where the time goes: the witness search vs the prime DFS) or port the hot loop to C,
before spending more sessions on chunks, and write that decision down.

## Session 203 (2026-12-14 10:10–~11:50 UTC): profiled, v3 is 6–10× faster (same outputs); decision: keep option H, in Python

**Profile (cProfile, 240 s of (5,7,37,1303) p6 ≥ 10^5 with v2):** the time was all in the cone enumeration, not in the prime window or the witness search: 3 897 cones ⇒ 2.35 M points
tested ⇒ 11 171 numbers found; `rho_nd` (big-int `p**(a+1)` recomputed every call) was 45 % of it. Cause: the threshold point put EVERY unbounded coordinate at the same N ≥ max(lower bounds), so
each level branched on N − L values for every coordinate. Once that was fixed, the witness search (`cone_check.witness`: builds and sorts all ≈ 3 200 divisors ≤ E per number) was 70 % of the run.
**v3 changes (`scripts/root_indep/enum_root.py`; soundness argument in the docstring):**
1. Threshold point = each unbounded coordinate set to max(L_i, N) (N minimal, found by doubling + bisection). The argument is unchanged: a cone point with every unbounded coordinate ≥ max(L_i, N) is a multiple of that
   point, which is non-deficient. The `split_below` cover stays disjoint (the first coordinate with value in [L_i, N−1]; earlier ones get the lower bound max(L_j, N)). New N ≤ old N ⇒ never more branches. Points tested: 598 182 → 50 880 on (5,7,37,1307) 5000–20000.
2. Cached per-coordinate factors; incremental primitivity test (ρ(n/p) changes one factor; no full recomputation).
3. `witness_fast`: `cone_check.mitm_greedy` (the same plain greedy as `witness()`'s fast path, by bisection over two half-prime divisor lists; **identical witness lists on 8 159 test numbers**, 0 differences),
   then the hybrid greedy (exact DFS once ≤ 300 divisors remain), then `witness()` itself. Every witness is re-checked by an assert; a weird or UNKNOWN verdict can only come from `witness()`.
**Validation:** v3's sorted outputs have the same sha as the v2 ledger lines for K = 5 E = 1, 2; chunks (5,13), (5,7,83), (5,7,37,1307) ranges 5000–20000 and 20000–100000; the negative control base 2 still finds 70 weird.
**Speed:** (5,7,37,1307) 5000–20000: 43 s → 7 s; 20000–100000: 323 s → 35 s (9×). (5,7,37,1303) p6 ≥ 10^5, which TIMED OUT at 600 s with v2, took 106 s (40 368 numbers, 0 weird).
**Ledger total correction:** session 201's total left out the first groups (chunks 11, 7, (5,17), (5,13), (5,11) and (5,7,p4) for p4 = 67…103: 271 140 numbers). Summing the group totals
(each one matches its session's note) gives, at the end of s202, **2 428 408 numbers in 422 lines** (not 2 157 268 in 408).
**Decision (written down, as s202 asked):** keep option H in Python with v3. No C port: a C/GMP port of the cone recursion + witness search would mean new unchecked code. v3 reuses the checked `cone_check` witness functions and is fast enough
to finish root 3^1 in a few sessions on the spare CPU, and faster once owf closes (≈ 12-17) and its 2 CPUs are free.
**Session 203 chunks (v3, timeout 900, loop stopped at 11:30):** (5,7,37,1303) p6 ≥ 10^5: 40 368 (106 s); (5,7,41,283): 215 714 (402 s); (5,7,37,1301): 86 390 (181 s); all 0 weird, 0 unknown.
**TIMED OUT at 900 s even with v3:** (5,7,41,281), (5,7,47,149), (5,7,37,1297), (5,7,37,1291). Cost per p5 is still very uneven (1301: 181 s; 1297: > 900 s).
**Ledger total for root 3^1 at the end of s203: 2 770 880 numbers in 425 lines, 0 weird, 0 unknown.**
**Open for root 3^1:** the 4 timed-out chunks above, split by p6 from the start (`run_chunk.sh 6 1 CHUNK 900 LO,HI` with ranges p5+2…2000 / 2000…20000 / 20000…10^5 / 10^5…3·10^5 / 3·10^5…10^12;
the union must cover [p5+2, ∞)); (5,7,37,p5) for p5 ≤ 1289 (≈ 190 primes); (5,7,p4) for p4 ∈ {11,…,31}.
**Next session, first:** estimate the remaining size before feeding chunks (e.g. enumeration-only counts with the witness search off, on a few sampled p5 of p4 = 37 and one p4 ≤ 31), then decide: finish root 3^1
(likely only realistic once owf closes and both CPUs are free) or reduce the claim to "root 3^1 for p4 ≥ 37" and say so in draft §3. Do not just keep feeding chunks blindly.

## Session 204 (2026-12-14 12:35–~14:20 UTC): remaining size measured ⇒ finish root 3^1; planner + exact cover checker

**Estimate first (as s203 asked).** `enum_root.py --count-only` only halves the cost ((5,7,37,1301): 90 s vs 181 s), too slow to size the rest.
New `scripts/root_indep/estimate_size.py`: the same tree as `prime_dfs` (same prefix branching, windows and `cone()`), but a prime window with more than 600 primes is cut into
factor-2 log bins, 4 random primes per bin are expanded and scaled by the bin's prime count (sieve, or ∫dt/ln t for long bins); cones are counted exactly (Knuth-style tree-size estimate).
1–50 s per chunk. **Calibration (estimate vs actual):** (5,7,43) 622 896 / 620 655; (5,7,41,283) 224 888 / 215 714; (5,7,37,1301) 86 425 / 86 390; (5,7,37,1307) ranges within 25 %;
and afterwards, on this session's runs: (5,7,11) 14 182 / 14 184, (5,7,13) 4 576 / 4 628, (5,7,19) 41 903 / 42 601, (5,7,23) 107 650 / 106 108, (5,7,17) 199 695 / 199 649,
(5,7,29) 507 k / 510 600, (5,7,31) 540 k / 539 039; p6-range items mostly within 2 %.
**Remaining at the start of s204: ≈ 19.4 M numbers** (done: 2.77 M): (5,7,37,p5 ≤ 1297) 9.7 M; (5,7,41,281) 7.2 M; (5,7,47,149) 1.07 M; (5,7,p4 ≤ 31) 1.41 M. Root 3^1 ≈ 22 M primitive non-deficient
numbers in all (owf's `n` = 2.3 M for this root counts something else: its families/star loop compress many numbers).
**Why the cost is so uneven:** it concentrates where ρ_lim of the 5-prime prefix is just above 2. For p4 = 37, p5 = 1301 is the last with ρ_lim(3,5^∞,7^∞,37^∞,p5^∞) < 2
(1295·1301 = 1 684 795 < 2·842 400); just below (1297, 1291, 1289, 1277, …, 1171) the prefix must be branched with a large threshold N and some branches have ρ very close to 2,
so p6 windows reach ≈ 10^7–1.2·10^8 (largest window ends met by the estimator: 1.17·10^8 for (5,7,41,281), 1.3·10^7 for (5,7,47,149), 9.7·10^6 for (5,7,37,1291)). Biggest p5 of p4 = 37: 1291 ≈ 1.2 M, 1277 ≈ 1.0 M, 1289 ≈ 0.9 M, 1171 ≈ 0.7 M.
**Decision: finish root 3^1 (do not reduce the claim).** ≈ 17.9 M numbers left after this session's p4 ≤ 31 runs, at the measured 0.5–1.2 ms per number ⇒ ≈ 3–6 CPU-h on one niced CPU: 2–4 sessions now, fewer once owf closes.
**New tools (all in `scripts/root_indep/`):**
- `plan_splits.py CHUNK… --target=150000`: one item per chunk if its estimate ≤ target, else p-ranges of the next prime cut at geometric midpoints; a narrow range (< 64) that is still too big becomes one chunk per prime.
  The plan of everything left is `notes/data/root-indep/K6-E1-plan-s204.txt` (388 items, est. 18.9 M at planning time; ranges end at 10^12 > every window end).
- `run_plan.sh PLAN LEDGER STOP_EPOCH [TIMEOUT]`: runs the plan items not yet in the ledger (resumable), appends exit=0 lines to the ledger at once, stops on exit 1/2 (weird/unknown), no item starts after STOP.
- `check_cover.py LEDGER [--list-gaps]`: **exact** completeness check of the ledger: from the root down, every prime that can follow a non-item node must be covered exactly once (by a range item or a child node).
  "Can follow" = below the exact window end, obtained by replaying `prime_dfs` from the root along the node's primes (all prefix branching, no sampling). Exit 0 only if complete, disjoint and every line is exit=0 with 0 weird / 0 unknown.
  Negative tests: a removed line ⇒ that gap; a duplicated line ⇒ BAD LINE DUPLICATE; the top range of (5,7,37,1307) cut to 150 000 ⇒ gap [150001, 153871); overlapping ranges ⇒ OVERLAP. **Ledger ∪ plan ⇒ COVER COMPLETE AND DISJOINT.**
- `enum_root.py`: `--count-only`; `--last-range` now walks only [LO, HI) (v3 called is_prime on the whole window, up to 10^8, for every range item). Same outputs: re-run range lines reproduce their ledger sha
  ((5,7,37,1307) 1309–2000 / 2000–5000 / 5000–20000, (5,7,37,1303) 1305–20000), (5,7,47,67) 68–200 / 1000–10^8 give the s201 counts 36 / 2 548; 44 s → 6 s on 5000–20000.
- Chunk (5,19) was missing from the ledger (empty: 5/3·19/18·23/22·(29/28)² < 2); added, so the checker's root-level cover is complete.
**Runs (all 0 weird, 0 unknown):** (5,7,p4) for p4 ∈ {11, 13, 17, 19, 23} as whole chunks and p4 ∈ {29, 31} through the plan ⇒ **every (5,7,p4) with p4 ≤ 31 done: 1 417 009 numbers.** Then plan items from 13:23 to the STOP at 13:58 (see the end of this entry).
**Plan loop 13:23–13:58 (`run_plan.sh`, timeout 900, 22 items, all 0 weird / 0 unknown):** (5,7,47,149) **complete**: 11 p6 ranges, 1 084 529 numbers (est. 1.07 M);
(5,7,41,281): 11 of its 30 p6 ranges (p6 < 6 902 642), 999 272 numbers. Typical cost 0.6–1.5 ms per number; estimates were within ≈ 1 % on every range item but one (−9 %).
**Root 3^1 ledger at the end of s204: 6 271 490 numbers in 483 items (432 whole chunks + 51 ranges), 0 weird, 0 unknown.** `check_cover.py`: 2 gaps left, exactly the rest of the plan:
(5,7,37) p5 ∈ [41, 1301) and (5,7,41,281) p6 ∈ [6 902 657, 116 915 173) (exact window end). **Plan left: 336 items, est. 15.8 M numbers (≈ 3–6 CPU-h).**
**Next session:** `timeout <until STOP> sh scripts/root_indep/run_plan.sh notes/data/root-indep/K6-E1-plan-s204.txt notes/data/root-indep/K6-E1-chunks.txt $(date -d '<STOP> UTC' +%s) 900`
as a background job with an explicit timeout (STOP ≈ 35 min before the deadline), then `check_cover.py … --list-gaps`. A TIMEOUT item: re-plan only that item with `plan_splits.py CHUNK --target=50000`
(for a range item, plan the chunk and keep only the sub-ranges inside it). An exit 1/2 line stops the loop: look at it first. When `check_cover.py` exits 0: root 3^1 is done ⇒ brute-force comparison
(`brute_pnd` ≤ 5·10^7 + `compare_brute.py`, lists regenerated in /tmp/ri) and a paragraph for draft §3.

## Session 205 (2026-12-14 14:57 – ~16:30 UTC): plan loop + brute-force comparison of root 3^1 (≤ 5·10^7) + checker hardening

**Plan loop** (`run_plan.sh`, timeout 900, STOP 16:10; then a short second run 16:12–16:24, timeout 300): 36 + 6 items, **3 677 536 + 636 161 = 4 313 697 numbers, 0 weird, 0 unknown, no TIMEOUT**; all (5,7,41,281) p6 ranges up to 82 085 024 (rate ≈ 1.1–1.6 ms per number with owf on
both CPUs; estimates within ≈ 0.2 % on every range). Plus the three small plan items (5,7,37,41) 47, (5,7,37,43) 29 563, (5,7,37,47) 1 134 (run by hand, for the brute comparison).
**Root 3^1 ledger: 10 615 931 numbers in 528 items (435 whole chunks + 93 ranges), 0 weird, 0 unknown.** `check_cover.py`: no overlap, 2 gaps = the rest of the plan:
(5,7,37) p5 ∈ [53, 1301) and (5,7,41,281) p6 ∈ [82 085 039, 116 915 173). **Plan left: 291 items, est. 11.44 M numbers** (≈ 4–5 CPU-h at today's rate).
**Brute-force comparison (done early, no need to wait for the end of the root):** `brute_pnd 50000000 6 1` (20 s) gives 1 116 numbers; new `brute_items.py BRUTE LEDGER` maps each to its ledger item
(13 items: (5,7,13) 404, (5,11) 257, (5,7,17) 213, (5,7,19) 88, (5,7,23) 43, (5,13) 39, (5,7,29) 30–405 27, (5,7,31) 32–622 26, (7) 7, (5,7,37,41) 6, (5,7,37,43) 3, (5,7,41,43) 2, (5,7,37,47) 1;
negative test: a truncated ledger ⇒ exit 1 with the missing numbers). The 10 older items were re-run with `run_chunk.sh`: **every sha equals its ledger sha** (chunk 7: no sha in the ledger, count 121 equal).
`compare_brute.py 50000000` on the concatenated 13 lists: **enum ≤ B 1 116 = brute 1 116, 0 mismatches.** A bigger bound (5·10^8: ≈ 3.3 GB, and many more items to regenerate) is left for when owf has closed.
**Checker review (`check_cover.py`):** read it again: the window replay uses enum_root's own `split_below`/`threshold`/`rho_nd`; holes are walked prime by prime; duplicated range lines show as OVERLAP. One blind spot:
an item whose next prime lies beyond the exact window end W(C) was counted but never checked. Now reported as `OUTSIDE WINDOW` and fails the check (negative test: a fake (5,7,107) ⇒ "window end of 5,7 is 106").
The real ledger has none.
**Next:** same command as s204 (the plan file is unchanged; `run_plan.sh` skips done items): `timeout <until STOP> sh scripts/root_indep/run_plan.sh notes/data/root-indep/K6-E1-plan-s204.txt
notes/data/root-indep/K6-E1-chunks.txt $(date -d '<STOP> UTC' +%s) 900` in the background, STOP ≈ 35 min before the deadline; then `check_cover.py … --list-gaps`. Order: the rest of (5,7,41,281) (16 items, ≈ 1.9 M),
then (5,7,37,p5) from p5 = 1297 down. When `check_cover.py` exits 0: update the draft §5 bullet (root 3^1 complete) and re-run `brute_items.py` (should stay 1 116 / 0 / 0).

### Session 206 (2026-12-14 18:11–19:35 UTC)

Plan loop (same command, STOP 19:30): 31 items, 3 394 219 numbers, all exit 0, 0 weird, 0 unknown, no TIMEOUT. The estimates are within a few % (one item of (5,7,37,1297) came out 34 % over: 85 317 numbers against 63 639).
Speed: ≈ 1 ms per number on (5,7,41,281), and ≈ 2–3 ms per number on (5,7,37,p5).
(5,7,41,281) is now complete, and so are (5,7,37,1297) and (5,7,37,1291). **Ledger: 14 010 150 numbers in 559 items, 0 weird.** `check_cover.py`: 0 overlaps, and 1 gap = (5,7,37) with p5 ∈ [53, 1291).
That gap is exactly the rest of the plan: 260 items, est. 8.07 M numbers ⇒ ≈ 5–6 h of loop at the current rate, so 3–4 sessions.
**Next:** the same `run_plan.sh` command (it continues with (5,7,37,1289) and then goes down).

### Session 207 (2026-12-14 23:02 – 2026-12-15 00:28 UTC)

Plan loop (same command, STOP 00:15): 54 items, (5,7,37,p5) for p5 = 1289 … 1187, 3 995 288 numbers, all exit 0, 0 weird, 0 unknown, no TIMEOUT. Estimates mostly within a few %
(largest misses on small items: (5,7,37,1223) 16 571 against 14 269, +16 %; (5,7,37,1201) range 87743,749671 +9 %). Speed ≈ 0.7–2.4 ms per number, mostly ≈ 1 ms (faster than in s206).
**Ledger: 18 005 438 numbers in 613 items (442 whole chunks + 171 ranges), 0 weird.** `check_cover.py`: 0 overlaps, 1 gap = (5,7,37) with p5 ∈ [53, 1187) = the rest of the plan:
**206 items, est. 4.10 M numbers** ⇒ ≈ 70–90 min of loop at this rate, i.e. 1–2 sessions. Total ≈ 22.1 M, matching the s204 estimate.
Second short loop 00:16–00:28 (STOP 00:28): 17 items, 903 291 numbers, all exit 0, 0 weird, 0 unknown. **Ledger at session end: 18 908 729 numbers in 630 items**; check_cover: 0 overlaps,
2 gaps = (5,7,37) p5 ∈ [53,1117) and (5,7,37,1117) p6 ∈ [471209, 3532829) = the rest of the plan: **189 items, est. 3.20 M**.
**Next:** the same `run_plan.sh` command (it continues with (5,7,37,1117) range 471194,1290212); when `check_cover.py` exits 0, re-run `brute_items.py` (expect 1 116 / 0 / 0) and update draft §5.

### Session 208 (2026-12-15 01:25 – 02:01 UTC): **root 3^1 of K = 6 COMPLETE**

Plan loop (same command, STOP 02:40; it ran out of items at 02:01): the last **189 items**, (5,7,37,1117) range 471194,1290212 and then (5,7,37,p5) for p5 = 1109 … 53,
**3 201 451 numbers** (plan estimate 3 199 396, +0.06 %), all exit 0, 0 weird, 0 unknown, no TIMEOUT; 2 129 s of CPU in total (≈ 0.67 ms per number; largest item (5,7,37,421), 148 624 numbers in 185 s).
**Ledger: 22 110 180 numbers in 819 finished items (614 whole chunks + 205 ranges), weird 0, unknown 0** (sum over the ledger lines, re-done by a separate script).
`check_cover.py notes/data/root-indep/K6-E1-chunks.txt --list-gaps` ⇒ **"COVER COMPLETE AND DISJOINT", 0 gaps, 0 overlaps, exit 0.** The s204 size estimate was ≈ 22.1 M.
Brute force re-done on the final ledger: `brute_pnd 50000000 6 1` (recompiled from `brute_pnd.c`) ⇒ 1 116 numbers; `brute_items.py` ⇒ every one lies in exactly one finished item (1 116 / 0 / 0, exit 0),
the same 13 items whose lists matched brute force number by number in s205.
**Result: every odd primitive non-deficient n with ω(n) = 6 and v₃(n) = 1 is pseudoperfect** (22 110 180 numbers, each with a re-checked subset-sum witness), by a program that shares no code
with owf. owf's own root 3^1 was DONE with nfail 0 long ago, so this is the independent cross-check of one root that option H was meant to give. Draft §5 bullet updated.
Limits: one root only (the middle roots are far bigger, the deepest ones nearly empty; the «≈ 50×» written here before session 248 had no basis); Python + exact integers, not Lean; the enumerator is ours (not reviewed by anyone else).
**Option H is finished. Do not rerun.**

### Session 214 (2026-12-15 12:20–13:15 UTC): deep roots — `--upper` and first sizing of root 3^44

**Observation (new in this project; not in earlier notes):** a primitive non-deficient `n = 3^E·m` also has `n/3` deficient, so `E = E0(m)` and `ρ(m) ∈ [S_E, S_{E−1})`, with
`S_T = 4·3^T/(3^{T+1} − 1)`. For E = 44 this window has width ≈ 10^-21. owf does not use this side: it covers every non-deficient member of a root, including the multiples of root `3^{E−1}`.
The enumerator here already filtered on it at the end (`point()` checks `n/p` for every `p`, including the base), but did not prune with it.

**Tried first, dropped: a list mode of `three_e0_exact.py`** (T = 43 lists every `m` with `ρ(m) ∈ (4/3, S_43)`, which contains the `m` of every primitive `n` in roots ≥ 44).
Calibration J = 3, T = 5 aborted at once. The window contains *infinite* families: for example `m = 5·11·53^e` for all e (the limit `ρ(5·11)·53/52 = 1.3343` lies in `(4/3, S_5)`).
Only finitely many of them give a primitive `n` (`n/53` must stay deficient). The last-prime case can be filtered (E0 must drop at e), but the same happens at every level (`(5,1),(11,≥e)` hit ECAP).
A general fix needs primitivity-aware region tests at every level, i.e. Dickson cones. That is what `enum_root.py` already does, so the prototype was deleted.

**`enum_root.py --upper` (off by default, so old ledger lines are unaffected):** (a) cut any state whose lower-bound point `p` has `base^(E−1)·p` non-deficient (every member then has `n/3` non-deficient);
(b) start the next-prime walk at the first `p` whose child is not cut (`p > nl/(2dl − nl)`). Same output by construction. **Checked equal with and without it:** K = 4 roots 3^6…3^12: 56, 41, 18, 13, 5, 1, 0
(the known per-root counts); K = 5 roots 3^22, 3^24: 9, 2 (same cones and points); K = 6 root 3^44 chunks (7,23), (7,19), 11: 0, 0, 0. Speed-up is only 20–50 %: the cost is the walk over the prime windows, not the cones.

**Root 3^44 (K = 6), `--count-only --upper`, by chunks (nice 19):**

| chunk | primitive non-deficient | time | note |
|---|---|---|---|
| 17, 13 | 0 | < 1 s | p2 ≥ 13 cannot reach 4/3 |
| 11 | 0 | < 1 s | 479 cones |
| (7,29) / (7,23) | 0 / 0 | < 1 s | |
| (7,19) | 0 | 29 s (35 s without `--upper`) | 37 849 cones, max window 303 906 |
| (7,17) | 0 | 40 s | 137 284 cones, max window 383 278 |
| (7,13) | not finished in 1 500 s | | background run 12:47–13:12 |
| (7,11) | not finished in 90 s | | |
| 7 (whole) | not finished in 600 s | | |
| 5, … | not tried | | the big part, as in root 3^1 |

**Reading:** the deep root looks nearly *empty* of primitive non-deficient numbers (all finished chunks give 0), unlike root 3^1 (22.1 M). The enumeration cost is still large, because the prime windows are walked one by one.
If the rest of root 3^44 is also small in output, the full independent check of roots 3^44…3^51 is a *walk-cost* problem. A sharper next-prime window would help: the upper end from `ρ_lim`, and a lower end from
`ρ(low)·(p+1)/p` together with the remaining slots. That could make option H cover the deep roots, the ones owf is still working on.
**Verdict at session end:** (7,13) alone takes more than 25 min, and (7,11) and all of p2 = 5 are still to come. So root 3^44 costs at least several CPU-hours with this program, and eight deep roots cost tens of hours. That is not worth it
while owf finishes the same roots in ≈ 6 days, and sessions must not take owf's CPUs. **Parked.** Reopen only with a sharper method for the prime windows (e.g. a two-sided window for the next prime in exact prefixes,
from `S_E ≤ ρ < S_{E−1}`, instead of the walk from `pl` up to the `ρ_lim` end). In that case first time (7,13) again as the benchmark: > 1 500 s today.

### Session 215 (2026-12-15 14:16–15:45 UTC): `--refine`, a two-sided window for the LAST prime (deep roots reopened, partly)

**Profile first** (chunk (7,13) of root 3^44, `--upper`, 19 CPU-s): about 800 five-prime prefixes, 1.3 M primality tests and 232 k cones for the 6th prime, 0 found. The cost was the walk over the last prime's
window, which is wide (up to 968 176) because the prefix's exponents are still unbounded (`(p, ≥1)`), not because the target is wide: for an *exact* prefix the window of the last prime is
`(1/(x'−1), 1 + 1/(x−1))` with `x = 2/ρ(M)`, `x' = 2/ρ(M/3)`, i.e. width ≈ 1 on deep roots (`x'/x − 1 ≈ 10^-21`).

**`enum_root.py --upper --refine[=W]`** (opt-in; default W = 4 since 15:11, the tests below used W = 64 unless marked; old ledger lines unaffected): with one slot left, `refine_last` splits the state's unbounded exponents `(p, ≥L)` into `(p, L)` and `(p, ≥L+1)`, kd-tree style
(always the coordinate with the smallest `p^(L+1)`, i.e. the largest uncertainty of ρ), until the box's two-sided window `last_window` = [lo, hi) is ≤ W wide; then it walks each box's window as before.
lo = the `--upper` bound of s214 (below it `ρ(base^(E−1)·low)·(q+1)/q ≥ 2`), hi = the walk's own stop (`ρ_lim·q/(q−1) ≤ 2`). Splits are done only while the all-lower-bound box has a window ≤ width/2
(always on deep roots; on shallow roots it stops at once) and only for L < 400 (finite recursion). Soundness: the boxes partition the state, and each skipped prime fails one of the two inequalities for every member of its box.
- **First version failed:** splitting only when one step shrinks the window by 10 % stalled (the top of the window needs *every* exponent large at once; no single split shows it): (7,19) 37 849 → 37 233 cones, no gain.
- **Same output, checked:** identical sets of numbers with and without `--refine` on K = 4 roots 3^1…3^12 (per-root counts add to 576), K = 5 roots 3^1, 3^2, 3^3, 3^22, 3^24 (1 511 / 45 822 / 93 110 / 9 / 2 numbers),
  K = 6 root 3^44 chunks (7,29), (7,23), (7,19), (7,17), 11, 13; and the ledger sha of K = 6 root 3^1 chunks 5,13 / 5,7,73 / 5,7,53,73 / 5,7,47,167 / 5,7,53,83 (12 063 numbers) are reproduced exactly with `--upper --refine --list`
  (heavier chunks: see below).
- **W:** on (7,13) of 3^44, W = 64/16/4/1 took 43/28/22/23 s wall (contended, nice 19) ⇒ default W = 4; the equality set above (K = 4, K = 5, K = 6 chunks) re-checked with W = 4: same sets.
- **Speed:** K = 5 roots 3^22/3^24: 6.3 → 0.4 CPU-s (15×). K = 6 root 3^44: (7,19) 8.7 → 0.1 s, (7,17) 13.7 → 0.2 s; **(7,13): 20 s wall (was > 1 500 s, unfinished)**; (7,11) 8 s; **whole chunk 7: 29 s wall, 0 numbers** (was > 600 s).
  Shallow roots gain a little too (K = 5 root 3^3: 10.1 → 7.0 s).
- **Root 3^44 now:** chunks 7, 11, 13, 17 (and everything above: p2 ≥ 13 cannot reach 4/3) give **0 primitive non-deficient numbers**. **Chunk 5 is NOT done:** > 1 200 s wall (≈ 400 CPU-s at nice 19, owf has the CPUs), unfinished.
  Profile of chunk 5 with `--refine` (100 s cProfile): the cone recursion is now ≈ 70 % (`rho_nd`/`fac` recomputed per state, `upper_prune`, `threshold`), ≈ 9 cone calls per cone; the r = 1 walk is cheap (≈ 10 primality tests per 5-prefix);
  96 k five-prefixes in the first 30 CPU-s.
**Next (deep roots, option H):** chunk 5 of 3^44 needs the cones made cheaper: (a) carry `num/den` incrementally through `cone`/`split_below`/`threshold` instead of `rho_nd` from scratch (est. 2–3×), or (b) a C/GMP port of
`prime_dfs`+`refine_last`+`cone` (est. 30–50×; validate on the same equality set + ledger sha). Then size chunk 5 by sub-chunks (5,7), (5,11), … with `--count-only --upper --refine`. A full independent check of the deep roots
3^44…3^51 still competes with owf for CPU: run it at nice 19 now, or with both CPUs after CLOSED (≈ 12-21/23). For ledger lines from `--refine` runs, `check_cover.py` (which replays the plain walk) does not apply: run whole chunks (no `--last-range`).

**Root 3^44 with `--upper --refine` (K = 6; nice 19, contended by owf; count-only unless marked):** the walk visits p2 ∈ {5, 7, 11, 13, 17} (checked by instrumenting `prime_dfs`); chunk 5 visits p3 ∈ {11, 13, …, 61} (p3 = 7 is cut whole: `3^43·5·7` is abundant).

| chunk | primitive non-deficient | wall | note |
|---|---|---|---|
| 7 (whole) | 0 | 29 s | W = 64 (was > 600 s unfinished) |
| 11, 13, 17 | 0 | < 1 s | |
| (5,11) / (5,13) / (5,23) | 0 / 0 / 0 | 10 / 2 / 44 s | (5,23) with W = 64 |
| (5,29) … (5,61) (9 sub-chunks) | 0 each | ≤ 5 s each | |
| **(5,19)** | **1, pseudoperfect** (`--list`, re-checked witness) | 79 s (W = 4; > 300 s unfinished with W = 64) | `3^44·5^15·19^3·97^2·8527^3·2022140209^2` |
| (5,17) | **not finished** | > 600 s (W = 4, `--list`); > 300 s (W = 64) | 127 p4 states, p4 ∈ {23, …, 761}: split it as `--chunk=5,17,p4` |

The (5,19) number was re-checked by direct σ in a separate script (all six primes prime by trial division; `σ(n) − 2n = 1115089603435959148671228547844049314407171705950 > 0`; `n/p` deficient for every `p`). It is a
primitive abundant number in root 3^44 that owf must also cover; add it to the CLOSED-day spot-check list (look up its checkpoint subtree: prefix 3^44·5^15·19^3·97^2).

**(5,17) by its 127 p4 states (15:28–15:33, in-process, `--upper --refine` W = 4, 30 CPU-s limit per state, no witness search):** 124 states finished, 3 hit the limit: **p4 = 251 (285 primitive non-deficient numbers found before the limit), p4 = 257 (21 before the limit),
p4 = 263 (0 before the limit)**. Among the finished states only p4 = 311 has a number (1); the slowest finished ones are p4 = 181/269/271 (5–7 s). **So root 3^44 is NOT nearly empty:** it has ≥ 1 + 285 + 21 + 1 = 308 primitive non-deficient numbers,
almost all in (5,17,251) and (5,17,257). Their pseudoperfect witnesses have not been searched yet; only the (5,19) number has one.
**State of root 3^44 at the end of s215:** everything is enumerated except the states p4 = 251, 257, 263 of sub-chunk (5,17). So far: (5,19) has one number (pseudoperfect), p4 = 311 of (5,17) has one (no witness yet), and the three open states have ≥ 306. No weird number has been seen. To finish it, run the 127 sub-chunks `--chunk=5,17,p4` with `--upper --refine --list` (the heavy ones: 251, 257, 263, with long timeouts) (the p4 list comes from
instrumenting `prime_dfs` at depth 4, as in this session's `/tmp` scripts, which are not kept: rebuild it by patching `Run.prime_dfs` to record `len(st) == 4` states that pass `upper_prune`). Then write a ledger `notes/data/root-indep/K6-E44-chunks.txt`
with the flags on each line. The count-only lines above are sizing and NOT ledger lines (policy of s204); for the 0-count chunks a `--list` re-run costs the same and gives the ledger line.
Before deeper roots: (a) the C/GMP port, or (b) accept ≈ 15–30 CPU-min per deep root in Python, if (5,17)-like chunks stay the exception. The deep roots then need E = 45…51 the same way. Region `(3, ≥51)` follows from root 3^51 and E* = 51, as for owf.

## Session 217 (2026-12-16): deep roots STOPPED (Pablo)

Pablo (2026-12-16): no option H for the high roots, because owf, Kawane's reproduced run and option H would be three checks of the same thing. owf finishes 3^44…3^51 alone. The s216 results (roots 3^44: 324 numbers, 3^45: 114, all pp,
cross-checked) never reached main (that session's task pod failed in a redeploy) and are NOT to be redone. Root 3^46 is abandoned. The only option H result in the repo is root 3^1 (s208, complete and disjoint), plus s215's root 3^44 sizing above.
Do not resume this line unless Pablo asks.
