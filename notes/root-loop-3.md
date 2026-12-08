# #470, ω = 6: does the loop over the exponent of 3 close, and when? (2026-11-23)

Task from Pablo (mail "Erdos", 2026-11-23): (1) profile why `ROOTTEST=50` got stuck at 5^24; (2) a mathematical bound
on the power of 3, or a way to handle "3^≥E" at once; (3) with numbers, the E where the loop closes, or why it does not.
Constraint: the `owf` workers are not touched, and no long runs (one core, `nice 19`, short `timeout`). Everything below
was run on one core, niced, for at most a few minutes each, with the binary and data in `/tmp` (never `/lean/state/owf`).

> **Update 2026-11-23 (later the same day, task "Arréglalo tú"):** the parity fix IS now applied to the .py and the .c,
> `scripts/star_parity_repro.py` is a regression test (exit 0 = fixed), and `validate-owf.sh` is ALL OK (ω = 4: 1996 nodes,
> ω = 5: 706995). The ω = 6 data from the buggy code is set aside (`notes/omega6-invalidated.md`), and the workers restart
> from 3^1 (generation v2). Lifting (§3) was prototyped and **not adopted**: see §6.

## 0. Summary

1. **There is a soundness bug in the search (Python and C), and it changes the answer.** In `family`, the star loop
   starts at `q = max(q0, qtop+1)` and steps by 2. When `qtop` is odd, it visits only even numbers, so it tests no
   prime in the window and returns True. Reproducer: `python3 -I scripts/star_parity_repro.py`. It shows a family
   that returns True with 0 star tests, although it contains the abundant number 3^24·5^12·17^6·257^4·65521, which no
   test covers. Fix (one line each, prototype only, NOT applied to the repo scripts): after computing that start,
   add 1 if it is even.
   - With the fix, ω = 4 and ω = 5 are still True (nodes 911 → 1996 and 447944 → 706995; nfail 0), so the
     published conclusions for ω ≤ 5 stand (ω ≤ 4 is also in Lean, which does not use this code).
   - **The ω = 6 checkpoint (roots v_3 ≤ 21 "done") was produced by the buggy code**, so it is not evidence until it
     is re-run or re-checked with the fix. The workers are still running the buggy binary. That is Pablo's decision
     (board card), and it was not touched here.
2. **A bound on the power of 3, and the closing exponent.** For m coprime to 6, 3^a·m is abundant iff
   3^a·(3σ(m) − 4m) ≥ σ(m). So it is deficient for every a if σ(m)/m < 4/3, and otherwise it becomes abundant exactly
   from a = E0(m) = ⌈log_3(σ(m)/(3σ(m) − 4m))⌉. The region test "3^≥E" (ROOTTEST=E) is **necessarily False for every
   E < E0(m)** for any m with ω(m) = K − 1 (proof in §2). The loop therefore cannot close before E* = max E0(m).
   - **Calibration (ω = 5):** the worst m comes from the Fermat primes, m = 5^12·17^6·257^4·65521, with E0 = 24. With
     the fixed binary, ROOTTEST is False for E = 22, 23 and True for E = 24, 25, 26 (≈ 30k nodes). The closing exponent
     is exactly E* = 24. The buggy binary said 23.
   - **ω = 6:** the same Fermat family gives m = 5^24·17^18·257^7·65537^3·4294967231 (and others) with **E0 = 42**.
     So the loop runs at least over 3^1 … 3^41 and cannot close before E = 42 (rigorous for the fixed algorithm).
     By the ω = 5 calibration, the expected closing exponent is **E* ≈ 42**. It could be a bit higher if another
     family of m is worse; I only scanned the Fermat family exhaustively (q within 3·10^6 of 2^32, exponents ≤ 70).
     **Superseded 2026-12-07 (session 155, §7): a general scan finds E0 = 51**, for m = 5^5·17^7·251·570407·3235871116301
     (independently verified), so **E* ≥ 51**. The Fermat family is not the worst one.
   - **Whether it closes at all:** E* is finite unless there is an exact "limit configuration": at most 4 primes ≥ 5,
     with exponents in {1, 2, …} ∪ {∞} (at least one ∞), and value exactly ∏ = 4/3 (§3). Exhaustive search within caps
     (`scripts/three_limit_configs.py`: first 3 primes ≤ 3000, finite exponents ≤ 6, last prime solved exactly with no
     cap) found **none**. The closest is the Fermat product 5·17·257 (·65537), at a relative distance 2^-16 (2^-32).
     This is evidence, not a proof.
3. **Why ROOTTEST=50 got stuck at 5^24.** Inside the region 3^≥50, the loop over the exponent of 5 can only close when
   every near-tie of the type 3^50·5^b·17^c·257^d·65537^f·q is already decided at the exact exponent b. The same
   computation (`FREE=5`) gives **b ≥ 27**: the 5-loop must reach 5^27. Inside 5^24, the loop over 17 must reach
   **17^16** (`FREE=17`, worst m = 5^24·257^7·65537^3·4294967231). The checkpoint has 17^c done for c ≤ 15 at 5^24,
   so it stopped exactly at the first hard exponent. The cost per node also explodes there: 74.9 % of the time is
   `divisors256` (gprof), because the prefix 3^50·5^24·17^c has 51·25·(c+1) ≈ 20k divisors, and every family sorts
   them again. A second effect: False subtrees are never written to the checkpoint, so each resume repeats the
   failing region subtrees 17^≥1 … 17^≥15 before getting back to new work. Hence "1 new key per session".

## 1. Profiling (§1 of the task)

Tools: `scripts/roottest_branch_profile.py` (sampling profile from the `progress` lines: one sample per 200k nodes,
so the share of samples is the share of nodes per branch) and gprof (`gcc -O2 -pg`; `NODELIMIT` makes it exit
cleanly). All on one core with `nice -n 19`, binary in `/tmp`, checkpoint copied to `/tmp`.

- **Workers' logs (read-only, no CPU):** root 3^22 (78.6M nodes sampled): 85 % of nodes are below 3·5·17, and 43 %
  below 3·5·17·257. Each 5^b costs ≈ 4M nodes whatever b is (the tree shape does not depend on b), but the node rate
  drops from ≈ 33k/s (5^1) to ≈ 2.3k/s (5^23), because the numbers grow (u128 → 256-bit → mpz) and so do the divisor lists.
- **ROOTTEST=50 resumed from `roottest50.ck` (1710 keys), 200k nodes, gprof:** `divisors256` 74.9 %, `search1`
  (self) 22.8 %, the rest < 2 %. 'fam' 23890, 'qchk' 5742, 'star' 6181, nfail 0.
- **The same resume, 8 min (`timeout 480`):** progress `200000 … 27 s [(3,50),(5,24),(17,4),(257,1),(15937,1)]`,
  then `400000 … 214 s [(3,50),(5,24),(17,15),(257,2),(89989,1)]`, and **0 new checkpoint keys** in total
  (≈ 0.6M nodes over both runs). The exact subtrees 17^c (c ≤ 15) are skipped from the checkpoint, but the region
  subtrees 17^≥c are False (their closing exponent is 16), so they are never recorded and get re-explored on every resume.
  The run spends its whole budget redoing them before reaching 17^16. That is the "stall". The cost per node is
  dominated by `divisors256` (previous item): ≈ 200k nodes took 187 s at 17^4…17^15, against ≈ 30k nodes/s at small exponents.

Which branches explode, and why: the Fermat primes. (3/2)·(5/4)·(17/16)·(257/256)·(65537/65536) = 2(1 − 2^-32), so
with these primes the bound used by the pruning is just below 2, and nothing can be pruned by the bound. The search
has to raise the exponents of 5, 17 and 257 until the exact ratio decides each near-tie (§3 gives the exponents). That
is the same reason why §2's worst m are all of the form 5^b·17^c·257^d·65537^f·q with q just below 2^32.

## 2. The bound on the power of 3 and why the region test fails below E0

σ(3^E)/3^E = (3^{E+1} − 1)/(2·3^E) = 3/2 − 1/(2·3^E) < 3/2. Write ρ(m) = σ(m)/m and Δ(m) = 3σ(m) − 4m (an integer;
Δ ≠ 0 because 3 ∤ m). Then σ(3^a m) ≥ 2·3^a m ⇔ (3^{a+1} − 1)σ(m) ≥ 4·3^a m ⇔ 3^a·Δ(m) ≥ σ(m).
- If Δ(m) < 0 (ρ(m) < 4/3), 3^a·m is deficient for all a: these m are handled by the bound 3/2 for any E.
- If Δ(m) > 0, 3^a·m is deficient for a < E0(m) and abundant for a ≥ E0(m), where E0(m) = ⌈log_3(σ(m)/Δ(m))⌉.
  In terms of G = 3ρ(m)/4 − 1: E0 = ⌈log_3((1 + G)/(3G))⌉ ≈ log_3(1/G) − 1.

**Claim:** for m with ω(m) = K − 1 and Δ(m) > 0, ROOTTEST=E (region 3^≥E) is False for every E < E0(m) (fixed
algorithm). Reason: n = 3^{E0}·m is abundant and lies in the region. The region search can only certify n by (a) a
bound < 2, impossible because the bound is ≥ σ(n)/n ≥ 2; or (b) a pseudoperfect, abundant tested number dividing n.
Every tested number has 3-part exactly 3^E, so it divides 3^E·m, which is deficient. So the family that contains n
returns False (the star loop reaches the prime of n, the exact number is not abundant and the region bound is ≥ 2).
(The parity bug breaks exactly this step: with it, some of those families return True.)

So **E* = sup_m E0(m)** is a lower bound for the closing exponent. It is also the closing exponent as long as every
abundant 3^E·m is pseudoperfect (which the search tests), and for ω = 5 it is exact (24, measured).

### Numbers (`scripts/three_e0_fermat.py`, exact integer verification of each m)

| case | worst m found | closing exponent |
|---|---|---|
| ω = 5, loop over 3 (`KF=3`) | 5^12·17^6·257^4·65521 | **3^24** (fixed ROOTTEST: False at 23, True at 24) |
| ω = 6, loop over 3 | 5^24·17^18·257^7·65537^3·4294967231 (also 5^26·17^15·257^10·65537^3·4294967291, …) | **3^42** (lower bound) |
| ω = 6, loop over 5 inside 3^≥50 (`FREE=5 E3=50`) | 17^17·257^7·65537^3·4294967291 | **5^27** (same for E3 = 45) |
| ω = 6, loop over 17 inside 3^50·5^24 (`FREE=17`) | 5^24·257^7·65537^3·4294967231 | **17^16** |

Scan: the 135045 primes q in [2^32 − 3·10^6, 2^32), exponents ≤ 70; a 20000-wide window already gives 42.
Heuristic for why ≈ 42: G0(q) = (1 − 2^-32)(1 + 1/q) − 1 ≥ 5/2^64 ≈ 2.7·10^-19 (q = 2^32 − 5). The exponents of
5, 17, 257 and 65537 then subtract Σ p^{-(e+1)}, and a few thousand such sums land within ≈ 10^-23 of G0, so G ≈ 10^-21
and E0 ≈ log_3(10^21) ≈ 42–44.

## 3. Treating "3^≥E" at once, and when the loop never closes

**Never closes ⇔ E* = ∞ ⇔ ρ(m) accumulates at 4/3 from above** (ω(m) = 5). Take a sequence and pass to a subsequence:
each prime is either fixed with a fixed exponent, fixed with exponent → ∞ (factor ↑ p/(p − 1), from below), or → ∞
(factor ↓ 1, from above). Approach from above needs at least one prime → ∞, and the limit of the other ≤ 4 primes must
be exactly 4/3, with at least one infinite exponent (all finite is impossible because 3 ∤ m). Conversely, such a
configuration plus a prime q → ∞ tuned to it gives G → 0⁺. **Search:** `scripts/three_limit_configs.py 3000 6 4`
→ 0 configurations (the closest is 5^∞·17^∞·257^∞, 2^-16 below). `600 4 5` (5 primes) → 0 as well. A 5-prime exact
configuration would not make E* infinite, but it would make the current search loop forever, because the region bound
is exactly 2 and the code prunes only on < 2. These are caps, not a proof.

**Handling 3^≥E in one tree (proposal, not implemented):** keep the region node 3^≥E (bound 3/2). When a family has
all its non-3 exponents exact and its star test finds M·q^e deficient at 3^E but region-abundant, do not return False.
Instead *lift*: compute a* = E0(M′q^e) (with M = 3^E·M′), test 3^{a*}·M′·q^e for pseudoperfection (all n in the family
with v_3 ≥ a* are multiples of it, and those with v_3 < a* are deficient), and iterate e until a*(e) equals the value
for the limit q/(q − 1). This replaces the infinite loop over roots by one region tree, whose size for large E does
not depend on E (the session-31 observation: E = 50 and E = 60 visit the same nodes). The cost is about the cost of one
large root. It needs code changes plus `validate-owf.sh`, and possibly a new image for the workers: Pablo's decision.

## 4. What this means for the workers (not touched)

- With the bug, the "done" roots of ω = 6 are not a proof. Fixing it costs ≈ 1.6–2.2× more nodes (ω = 4: 2.2×,
  ω = 5: 1.6×).
- Even with the fix, the root-by-root loop has to reach at least 3^42. At ≈ 4–5 h per root per worker for the current
  roots (and growing), that is 20+ more roots, i.e. ≥ 100 worker-hours. Lifting (§3) would avoid that.
- Options for Pablo (board card): (a) stop, fix (one line in .py and .c), validate, rebuild the image and restart from
  zero; (b) keep the current run as a non-proof estimate only; (c) fix + lifting, then a single region tree.

## 5. Reproduce (one core, short)

```
python3 -I scripts/star_parity_repro.py                                  # bug, ~1 s
KF=3 HI=1e-7 LO=1e-16 python3 scripts/three_e0_fermat.py 65000 60        # ω = 5: E0 = 24
python3 scripts/three_e0_fermat.py 3000000 70                            # ω = 6: E0 = 42 (~35 s)
FREE=5 E3=50 python3 scripts/three_e0_fermat.py 3000000 70               # 5-loop inside 3^≥50: 27
FREE=17 E3=50 python3 scripts/three_e0_fermat.py 3000000 70              # 17-loop: 16
python3 scripts/three_limit_configs.py 3000 6 4                          # exact 4/3 configurations: 0
python3 scripts/roottest_branch_profile.py /lean/state/owf/logs/root-22.log   # sampling profile (read-only)
# fixed-binary calibration (prototype in /tmp, the repo .c is unchanged):
#   add `if (mpz_even_p(q)) mpz_add_ui(q, q, 1);` after `if (mpz_cmp(q0, q) > 0) mpz_set(q, q0);` in family()
#   for E in 22 23 24 25; do ROOTTEST=$E nice -n 19 taskset -c 1 ./owf_fix 5; done
```

## 6. Lifting prototype (2026-11-23): tried on one core, not adopted

Prototype: `scripts/owf_lift_prototype.py` (Python, on top of the fixed `odd_weird_family.py`; `LIFT=0` = reference).
Inside the region tree of 3 it does two things:
(a) **node lift**: at any node with base M = 3^E·M′, if Δ(M′) > 0 it splits 3^≥E into exact 3^a for a ∈ [E, A) plus
3^≥A, where 3^A·M′ is abundant, so that part is True like any non-deficient prefix. This is sound whatever the status
of the other primes.
(b) **family lift** (all other exponents exact, Δ(M′) < 0): exact families for a < A. At a = A it runs the qchk part,
then a star loop over q ∈ (qtop_A, Qlim] in which each (q, e) is tested at its own a*(q, e), stopping when a*(e)
reaches its strict limit. A is the first a with Qlim − qtop_a ≤ WIN. Run with `nice 19`, one core, `timeout` ≤ 100 s.

| case | root by root (fixed) | lifting |
|---|---|---|
| ω = 4, full search | True, 1996 nodes, 0.3 s | **False** (nostruct at 3^A·5·11^4: the 11-loop has to go deeper than in any single root, into prefixes whose P(M) is not certifiable) |
| ω = 4, region tree E = 2, 3, 4, 6 | False at once (as expected, E < E*) | does not finish in 60 s |
| ω = 5, region tree E = 24 (≥ E* = 24) | True, 29736 nodes, 9.6 s | True, same 29736 nodes, 11.4 s (nothing to lift) |
| ω = 5, region tree E = 20 and E = 12 | False in seconds | does not finish in 100 s |

**Why it fails:** with 3 in region, the bound uses 3/2 instead of σ(3^a)/3^a. The loops over the exponents of the
*other* primes then no longer close. Sampled with a SIGALRM peek at E = 20: the loop over 257 inside 3^≥20·5^8·17^5
was at 257^139 after 20 s and at 257^205 after 45 s. A region subtree (257, ≥e) has two primes in region at once
(3 and 257), lift (b) does not apply, and lift (a) needs Δ > 0 on a base that stays deficient. To make it work, the lift
would have to handle 3^≥E together with another region exponent (two-parameter families), and the inner loops would
need the same E0-type closing argument per prime. That is a new algorithm and needs its own soundness argument. It is not a tweak.

**Decision:** not correct as a complete method (wrong verdict on ω = 4, no verdict on ω = 5 below E*) and not faster,
so the workers stay on root-by-root with the fix (generation v2), as Pablo specified for this case.
The theory in §2 still gives where root-by-root must close: E* ≥ 42 for ω = 6.

## 7. General scan of E0 (2026-12-07, session 155): E* ≥ 51, not ≈ 42

`scripts/three_e0_general.py` drops the Fermat-family assumption of §2. It enumerates m = p1^e1·p2^e2·p3^e3·p4^e4·q^h with
5 ≤ p1 < … < q in general: p1 and p2 (≤ PMAX) and every exponent ≤ EMAX by DFS with the limit bound; p3 and p4 SOLVED in a
window (ρ3 within a factor 1+EPS3 below 4/3, and ρ4 within 1+DELTA of 4/3); and for q the largest prime with 3σ(m) > 4m (h ≤ 3).
That q is optimal for the given prefix and h. If ρ4 ≥ 4/3, the remaining prime can be taken → ∞ (prefix value). Every E0 is recomputed in
exact integers. Caps are heuristic (EPS3, DELTA), so the output is a LOWER BOUND for E*, like §2.

**Calibration (ω = 5, `KM=4`; measured E* = 24):** max E0 = **24** with `1000 70 1e-5 1e-2` (12 s) and with `3000 70 1e-4 5e-2`
(453 s). Witnesses: the Fermat one 5^12·17^6·257^4·65521 and a new one, 5^5·17^7·251·570407^2. The method finds the true value and
nothing above it.

**ω = 6 (`1000 70 1e-9 1e-4`, 249 s): max E0 = 51.**

| m (ω(m) = 5) | E0 |
|---|---|
| 5^5·17^7·251·570407·3235871116301 (also with q^2, q^3) | **51** |
| 5^5·17^6·251·569663^3·810287197891 | 50 |
| 5^7·17^6·257^4·56113^4·178485133139 | 49 |
| 5^30·17^3·257^5·36721·92340457537 | 46 |
| 5^24·17^11·257^3·65537^6·2164219787^3 (Fermat family, but q^3: §2's scan only tried h ≤ 2 near 2^32) | 45 |
| 5^24·17^18·257^7·65537^3·4294967231 (§2's witness) | 42 |

Independent check (`/tmp` script, trial-division primality, direct σ(3^E)σ(m) vs 2·3^E·m): all five rows above are confirmed.
**Why the Fermat family is not the worst:** the chain 5 → 17 → 251 has ε3 = 4/(3ρ3) − 1 ≈ 1.75·10^-6 (5^5·17^7·251), against 2^-16 ≈
1.5·10^-5 for 5·17·257. So p4 ≈ 1/ε3 ≈ 5.7·10^5 instead of 65537, q ≈ 3·10^12 instead of 4·10^9, and G is about 10^5 times smaller.
(The ω = 5 picture is the same: 5^5·17^7·251·570407^2 ties the Fermat witness at 24.)

**Consequences:**
- The region test 3^≥E is False for every E ≤ 50 (§2's argument), so the root loop must do the exact roots 37–50 at least
  (≈ 14 more roots; at the 2026-12-02…06 pace of ≈ 0.7 days per root with both workers together (roots 31–36), that is ≈ 10 days,
  so CLOSED no earlier than about 2026-12-17, and later if E* > 51 or the roots get dearer). The "3–4 more days" estimate of session 154 is wrong.
- Consistent with §1: ROOTTEST=50 had to fail anyway (50 < 51).
- Nothing changes in the method (lifting §6 stays rejected), so there is no new decision for Pablo, only a later ETA.

**Larger cap `1000 70 1e-9 1e-3`** (642 s, 259907 3-prefixes against 40891): same maximum, **51**, same witness. New family in the top 25: (5, 19, 97, 8527) and (5, 17, 311, 1321) with 44. **Caps that remain heuristic:** DELTA (prefixes with ρ4 more than 1e-9 from 4/3 put q below ≈ 1e9;
G = (3σ4 − Dq)/(4m4q) is at least 1/(4m4q), so only luck could make one of them win), h ≤ 3, EMAX = 70, p1, p2 ≤ 1000. Not tried: DELTA = 1e-7 (p4
windows ~100× wider; too slow in Python). So E* ≥ 51 is rigorous (explicit m); E* = 51 is only the best estimate.
Reproduce: `python3 -I scripts/three_e0_general.py 1000 70 1e-9 1e-4` (≈ 4 min, one core) and
`KM=4 python3 -I scripts/three_e0_general.py 1000 70 1e-5 1e-2` (12 s).

## 8. Exact (exhaustive) computation of E* (2026-12-07, session 161): `scripts/three_e0_exact.py`

§7 only gives a LOWER bound (explicit m with E0 = 51; heuristic caps). This script decides `E* ≤ T` with no cap that could hide a case:
E0(m) ≤ T ⇔ ρ(m) ∉ (4/3, S_T), S_T = 4·3^T/(3^{T+1} − 1). DFS over primes 5 ≤ p1 < … < pJ (J = ω(m) = K − 1), each exponent exact or a
region "≥ e" (prefix abundancy as an interval [lo, hi], hi a supremum; exact rational arithmetic, integer cross-multiplication). Prunes: completions all
< 4/3 (stride-2 bound, as in owf) or all ≥ S_T (lo ≥ S_T). Last prime: only q in [1/(r2 − 1) − 1, 1 + 1/(r1 − 1)] (r1 = 4/(3 hi), r2 = S_T/lo) can hit
the window, each tested over all exponents. A failure at an exact prefix names a genuine m with E0 > T; "window"/"cap" failures are inconclusive.
No code shared with owf, and no pseudoperfect test (different predicate). Checkpoint: True subtrees of depth ≤ 2 (`notes/data/e0exact-J<J>-T<T>.ck`).

**Calibration:** J = 2: E* = 5 (T = 4 fails at 5^2·13); J = 3: E* = 11 (T = 10 fails at 5^5·17^3·251^2); J = 4 (ω = 5): **E* = 24** (T = 23 fails at
5^5·17^7·251·570407^2, T = 24 True, 1.2 s), which is the measured closing exponent of the ω = 5 search. Brute force (primes < 3000 resp. 20000, exponents ≤ 30
resp. 10; scratch script) gives the same maxima 5 and 11 for J = 2, 3.

**ω(m) = 5, T = 51: True (session 162, 2026-12-08 00:0x UTC). So E* = 51 exactly** (lower bound: the §7 witness with E0 = 51). Final counters
{'n': 52829782, 'leaf': 28456243, 'qtest': 19710713, 'maxwin': 88204329286, 'skip': 89}. The resumed run took 3300 s (from 5^20·17^9, through p1 = 5, the region
(5, ≥e), and p1 = 7, 11, 13), and session 161 had already run ≈ 85 min. QCAP changed from 10^6 to 10^12 mid-run, which is harmless: True subtrees do not depend on QCAP, and an
inconclusive stop would have printed False. History: session 161: about 85 min on one core at nice 19, no failure. It went through the witness subtree 5^5·17^7, and the checkpoint
`notes/data/e0exact-J5-T51.ck` reaches 5^20·17^9. Resume with `python3 -I scripts/three_e0_exact.py 5 51 1000000000000 notes/data/e0exact-J5-T51.ck`.
