# Independent spot-check of the ω = 6 checkpoint (session 189b, 2026-12-11)

## Why this, and what was weighed (written before coding)

The ω = 6 draft (`paper/omega6-draft.md` §5) has one open TODO that we can act on without Pablo: *"independent re-check … publication
of the checkpoint so that any subtree can be re-verified"*. So far nothing re-checks the checkpoint **lines** themselves. The C and Python owf versions run the
same algorithm. EMAX = 1/2 (sessions 157–160) re-derive the bounded slice from the root, but never look at the file that will be published.
This is the main open weakness of our main result.

Alternatives weighed in this session (none reuses the triage that sessions 184–185 already closed):

| option | impact | chance of success | cost (CPU / quota / Pablo) | verdict |
|---|---|---|---|---|
| **A. Independent spot-check tool for the published checkpoint lines** (this note) | directly strengthens the only result we may publish; it is also the tool a referee or reader would need | high (bounded, exact, calibratable) | low CPU (nice, ≤ 20 min), no Pablo | **chosen** |
| B. Kawane multi-ray / hole bookkeeping in Lean | small: all 5 lemmas are already Lean-checked (188); the rest only matters if their C++ run is reproduced (#329) | medium | 1–2 sessions | dropped: diminishing returns |
| C. EMAX = 3 slice from the root | medium | high | ≥ 9 CPU-h (session 164), competes with owf for the 2 CPUs | dropped (CPU) |
| D. OEIS-style data set (odd primitive abundant numbers by ω, with witnesses) | small: AHMP 2019 covers the counts; submitting needs Pablo | high | low, but publishing is his call | dropped |
| E. Park the research line until owf closes (≈ 12-17) | saves quota | — | — | rejected: the task says not to run empty sessions |

## What a checkpoint line claims (from `scripts/odd_weird_family.py`, `search`/`search1`/`family`)

A line `repr((f, un, ud, j, q0))` is written only when `search1` returned True for that subtree. Take M = ∏ p^e over f, with the exponents **exactly**
as written. In both line types (region bound `q/(q−1)` and exact ratio), True can only come from these cases: M abundant; the bound `un/ud` excluding
every completion; `family` checking every `Mq` / `Mq^e`; or the bound in recursion. So the line implies:
*every odd n = M·r, where r is a product of exactly j further distinct primes ≥ q0 and n is primitive non-deficient, is pseudoperfect.*
The region line claims more than this (larger exponents of its last prime), and this tool does not check that extra part.

## Tool: `scripts/ck_spotcheck/spotcheck.py` (shares no code with owf)

- It enumerates the completions with every extra exponent ≤ EMAX. Pruning uses exact Fractions: every proper partial product must be deficient,
  and `A·(q/(q−1))^r > 2` must hold.
- Primitive non-deficient means σ(n) ≥ 2n and n/p deficient for every p | n.
- Pseudoperfect: a DFS over the proper divisors (in decreasing order, with suffix-sum pruning) looks for a subset summing to σ(n) − 2n. Each witness is then **re-checked**
  (distinct, proper, exact sum). If the DFS runs out of budget the result is UNKNOWN, never a pass. If the enumeration runs out of budget the line is TOO_BIG and is not counted.
- `python3 -I spotcheck.py SEED NLINES EMAX NODEBUDGET parts…` samples lines. `… line "(f, un, ud, j, q0)" EMAX BUDGET` checks a single subtree.

## Checks of the tool

- **Calibration:** `line "([], 1, 1, 6, 3)" 1 1e8` gives **14172** completions, all pseudoperfect by witness. This is the squarefree ω = 6 count of session 157
  (and of shu195/odd-weird-sqfree-bound). Time: 4 s.
- **Negative controls:** `line "([(2,1)],1,1,2,3)" 1` gives FAIL on 70 = 2·5·7, and `line "([(2,2)],1,1,2,3)" 1` gives FAIL on 836 = 4·11·19. Both are weird numbers, so the tool does detect
  non-pseudoperfect primitive abundant numbers (exit code 1).

## Run (2026-12-11 00:25–00:45 UTC, seed 190, 300 lines out of all 6 parts, EMAX = 2, node budget 1e5)

The run was cut by its 20-minute timeout (owf holds the CPUs; the run got 6.5 CPU-min). **225 lines** were processed. Raw output: `notes/data/ck-spotcheck-s190.txt`.
- 105 OK: 99 have an empty EMAX ≤ 2 slice (nothing to check), and **6 lines have completions: 10 492 numbers in total, all pseudoperfect by a re-checked witness.**
  Those 6 were re-run in `line` mode for the counts: 15 + 1 + 302 + 10007 + 1 + 166, 0 UNKNOWN, 0 FAIL.
- 120 TOO_BIG (enumeration over 1e5 nodes).
- **0 FAIL.** No line of the sample is contradicted.

## Limits (honest)

- This is a sample of a bounded slice, not a proof. Most deep lines (3^35+) have an empty slice at EMAX ≤ 2, because the remaining primes need high exponents
  to reach abundancy 2. So for those the check is vacuous, and the 10 492 checked numbers all come from shallow roots (3^1…3^15).
- Half the sampled lines are TOO_BIG at 1e5 nodes. The enumeration of the last prime is linear in q, up to 2/(2−A), which is huge for prefixes with A close to 2.

## Next step

1. Make TOO_BIG lines cheaper. For the last prime, solve for the q-window directly (as in `family`: q ≤ σ/D for e = 1) instead of stepping q. Or select lines
   whose slice is non-empty but small (estimate first). One session, low CPU.
2. Stratified sampling by root 3^k, so that deep roots are covered by lines whose slice is non-empty (e.g. j = 3 with a small last prime).
3. When owf closes, run the tool on the final checkpoint and cite the run in §5 of the draft, next to the publication of the checkpoint.

## Session 190 (2026-12-11 01:56–03:20 UTC): last-prime q-window + re-run of the same lines

- **Change:** for the last prime the enumeration no longer steps q from q0. For each exponent e ≤ EMAX, g_e(q) = σ(q^e)/q^e is strictly decreasing, so binary search gives
  the window directly: q ≤ qhi (A·g_e(q) ≥ 2), q ≥ first q with A_p·g_e(q) < 2 for every p | M (n/p deficient), and for e ≥ 2 q ≥ first q with A·g_{e−1}(q) < 2 (n/q deficient).
  Only odd primes in that window are tested. The primitivity test on the leaves is unchanged, so the window only skips q values that would be rejected. Also new: `relist OUT.txt EMAX BUDGET`
  (re-check the lines of an earlier output), full lines in the output (the old one cut them at 120 characters; the 225 old lines were resolved uniquely against the parts).
- **Equivalence check (old stepping vs window, `check_line(..., window=False/True)`):** same counts on the 6 non-empty lines of session 189, EMAX 1 and 2 (15, 1, 302/3, 10007/2087, 1, 166/127), and
  calibration 14172 (EMAX 1). Negative controls still FAIL on 70 and 836 (exit 1).
- **Run:** `relist` on the 225 lines of session 189, EMAX 2, budget 1e5, 40-min timeout (owf has the CPUs): **152 lines** done. Output `notes/data/ck-spotcheck-s191.txt`.
  Of those 152: 75 were already OK and still are (same counts); **69 of 77 old TOO_BIG lines are now OK**; 8 are still TOO_BIG. 24 lines have non-empty slices:
  **14 667 numbers, all pseudoperfect by a re-checked witness, 0 UNKNOWN, 0 FAIL.** Roots covered by non-empty slices: 3^1…3^27 (before, only up to 3^15).
- **Still open:** 73 lines not reached (timeout); roots 3^28+ still give empty EMAX ≤ 2 slices in this sample. Next: (1) finish the 73 lines (`relist` on the unfinished ones);
  (2) stratified sample by root with j ≥ 3 lines from 3^28+ (look for non-empty slices; EMAX 3 for the last prime only, if cheap); (3) on CLOSED, a run on the final checkpoint.

## Session 191 (2026-12-11 04:07–05:40 UTC): the 73 unreached lines + stratified sample of roots 3^28+

- **Rest of the session-189 sample:** the 73 lines that session 190 did not reach were resolved against the parts (all uniquely; prefix match of the old 120-character lines)
  and re-run with `relist`, EMAX 2, budget 1e5 (40 min). **All 73 done:** 66 OK, 7 TOO_BIG; 15 non-empty slices, **6 848 numbers, all pseudoperfect by a re-checked witness, 0 UNKNOWN, 0 FAIL**.
  Non-empty slices now include roots 3^29, 3^33, 3^37. Output `notes/data/ck-spotcheck-s191-rest.txt`.
  ⇒ The whole seed-190 sample (225 lines) is finished: 15 TOO_BIG in total (8 + 7), 0 FAIL; 39 non-empty slices with 14 667 + 6 848 = **21 515 numbers**, all pseudoperfect.
- **Stratified sample (roots 3^28…3^41, 8 random lines per root, seed 191; input `notes/data/ck-spotcheck-strat-in.txt`):** EMAX 2, budget 1e5, 44-min timeout. 103/112 lines reached
  (roots 3^28…3^39 complete, 7/8 of 3^40, 3^41 not reached): **103 OK, 0 TOO_BIG, 0 FAIL, 0 UNKNOWN**; 6 non-empty slices (roots 3^32, 3^33 ×2, 3^34, 3^37 ×2), **193 numbers, all pseudoperfect**.
  Output `notes/data/ck-spotcheck-s191-strat.txt`. As expected, deep lines are mostly empty at EMAX ≤ 2 (97/103), so the check there is thin, but not vacuous.
- **Next:** (1) on CLOSED, run the tool on a fresh sample of the final checkpoint (incl. roots 3^40…3^51) and cite it in §5; (2) optional: the 7 + 8 TOO_BIG lines with a larger budget (low priority).
  The spot-check line is otherwise saturated until owf closes.

## Session 209 (2026-12-15 03:44–04:02 UTC): stratified sample extended to roots 3^40…3^43

- Input `notes/data/ck-spotcheck-s209-strat-in.txt`: the 9 lines of the s191 stratified input that s191 did not reach (1 of 3^40, 8 of 3^41), then 8 random lines with j ≥ 3 for each of 3^42 and 3^43
  (`random.Random(209)`, over all parts `notes/data/omega6-v2*.ck.gz`, 134 779 lines as of 2026-12-15 00:10). Note: part 1 is `omega6-v2.ck.gz` (no hyphen); a glob `omega6-v2-*` misses its 40 000 lines.
- Run: `spotcheck.py relist notes/data/ck-spotcheck-s209-strat-in.txt 2 100000` (EMAX 2, budget 1e5), 18 min, nice'd. **25 lines: 24 OK (3^41, 3^42, 3^43: 8/8 each), 1 TOO_BIG
  (the 3^40 line `([(3, 40), (5, 5), (17, 15)], …)`, 9 min: this is where s191's run stopped), 0 FAIL, 0 UNKNOWN**; 1 non-empty slice (3^41, `(5, 3), (17, 10)`): 1 completion, pseudoperfect by a re-checked witness.
  Output `notes/data/ck-spotcheck-s209-strat.txt`.
- Total stratified sample now: roots 3^28…3^43, 128 lines (8 per root; 103 in s191 + 25 here), 1 TOO_BIG; 7 non-empty slices; 194 completions, all pseudoperfect. On CLOSED day only 3^44…3^51 remain (same recipe; put the
  heavy 3^40 line last or leave it out).

## Session 210 (2026-12-15): input generator for the CLOSED-day re-sample

- New `scripts/ck_spotcheck/make_strat_input.py SEED NPER JMIN OUT.txt K1,K2,... CK.gz…`. It writes a `relist` input: for each root 3^k in the order given, NPER lines with j ≥ JMIN, drawn with one `random.Random(SEED)`
  shared across the roots. The header records the per-root candidate counts. Exit 2 if a root has fewer than NPER candidates (it then writes all of them).
- Validated: `make_strat_input.py 209 8 3 OUT 42,43 notes/data/omega6-v2*.ck.gz` reproduces **exactly** the 16 lines of 3^42/3^43 in `notes/data/ck-spotcheck-s209-strat-in.txt` (candidates 3 297 / 3 368, as in its header).
  The short-root path was tested too (exit 2).
- **CLOSED day:** `python3 -I scripts/ck_spotcheck/make_strat_input.py 210 8 3 notes/data/ck-spotcheck-closed-in.txt 44,45,46,47,48,49,50,51 notes/data/omega6-v2*.ck.gz`, then
  `nice python3 -I scripts/ck_spotcheck/spotcheck.py relist notes/data/ck-spotcheck-closed-in.txt 2 100000 > notes/data/ck-spotcheck-closed.txt` (with `timeout`; ≈ 20 min for 25 lines in s209).

## Session 214 (2026-12-15 12:07–12:19 UTC): interim sample of the roots still running (3^44, 3^45)

- Why now: the partial roots already have thousands of checkpoint lines (j ≥ 3: 2 002 for 3^44, 1 833 for 3^45), so a sample now can catch a problem in the running roots days before CLOSED.
  A different seed (214) from the CLOSED-day draw (210), so that draw stays fresh.
- Input `notes/data/ck-spotcheck-s214-strat-in.txt` (`make_strat_input.py 214 8 3 … 44,45 notes/data/omega6-v2*.ck.gz`, over 135 572 lines). Run: `spotcheck.py relist … 2 100000`, nice 19, 12 min.
- **Result: 16/16 OK (8 per root), 0 TOO_BIG, 0 FAIL, 0 UNKNOWN, but every EMAX ≤ 2 slice is empty** (no primitive non-deficient completion with extra exponents ≤ 2). Output `notes/data/ck-spotcheck-s214-strat.txt`.
  As for 3^28…3^43, this check is thin on deep roots. A primitive `n = 3^E m` needs `n/3` deficient, so `ρ(m) ∈ [S_E, S_{E−1})`, a window of width ≈ 10^-21 at E = 44. Bounded exponents almost never land there.
  A full-exponent re-check of deep roots is in `notes/root-independent-design.md` (Session 214).
- CLOSED day: unchanged (seed 210 over 3^44…3^51).

## Session 256 (2026-12-23): do the lines cover the roots? (`scripts/ck_spotcheck/coverage_check.py`)

**Why.** The spot-check asks whether a line is right. Nothing asked whether the lines are *enough*. That a root is done was known only from a log line written by the search, and in 14 of the first 48 roots the counters of that line cover only the part after the last restart.
**What it does.** It takes the depth-3 lines as claims and rebuilds the levels above them from the definitions, without code of the search and without its logs: for every prime `q` in turn, a region child or the exact children up to one, until `U · ∏ p/(p−1) < 2` over the actual next primes (the search uses the weaker `q, q+2, …`).
Lines of depth 1 and 2 are recomputed, not trusted. If a root is CLOSED it also asks for the region `3^(≥ E)` and for the branch without 3, i.e. the whole search.
**Result on the checkpoint of 23:00 UTC:** 153 205 lines (48 + 2 819 + 150 338 at depth 1, 2, 3), none malformed or repeated. **All 48 finished roots are covered**, by 130 088 depth-3 lines. The rest belong to 3^49 and 3^50, to region children of 3 that failed, or lie beyond the sharper bound.
10 344 depth-3 lines are closed at once by one of the two bounds (8 612 + 1 732), which the program verifies; 139 994 remain as claims.
**Is the check any good?** Deleting one line of the cover: gap reported in 120 of 120 cases (roots 1, 37, 48). Deleting an unused line: no gap (30 of 30). Root 49 declared DONE too early: rejected. The region `≥ 48` is not covered, as it should be (`E* = 51`).
Synthetic endings (made-up lines for 3^49, 3^50 and the region `≥ 51`): the complete one is accepted, one missing line or a missing root 3^50 is rejected.
**A bug of its first version, found by the deletion test:** it counted as "used" the lines of region children that failed later. The verdicts were right; the count was not (134 338 instead of 130 088).
**Not covered by it:** whether a single depth-3 line is right (sample above; rules in Lean).

## Session 258 (2026-12-24): roots 3^44…3^49 sampled ahead of the closing day; how thin the sample is on deep roots

- **Sample:** `make_strat_input.py 210 8 3 … 44,45,46,47,48,49` (the closing-day draw; finished roots get no more lines, so its first 48 lines are fixed). **48/48 OK, 0 TOO_BIG, 0 FAIL, all slices empty.** 40 lines (3^44…3^48) in 18 min, then the 8 of 3^49.
  Input `notes/data/ck-spotcheck-closed-a-in.txt`, output `…-closed-a.txt` (two runs, so two TOTAL lines). Left for the closing day: 16 lines of 3^50 and 3^51.
- **What the sample shows, counted from the recorded outputs:** 401 lines (225 random + 176 stratified), 16 too big, 385 solved. **Only 46 of the 385 have any completion with extra exponents ≤ 2** (39 of 210 random, 7 of 175 stratified; 21 709 completions; deepest root with one: 3^41).
  For the other 339 the answer `OK` means only "nothing with small exponents there". The note gave the 21 709 without saying this; §5.4 now does, and `check_verification_note.py` recomputes these figures (its header promised that check, but it did not exist).
  The interim sample of s214 (16 lines of 3^44/3^45, all empty) is not in these counts.
- **`notes/data/ck-spotcheck-nonempty-in.txt`:** the 46 lines that do have completions, in one file, so that a reader can repeat the part of the sample that can fail. Run today: 46/46 OK, 21 709 completions, all pseudoperfect, 0 unknown, the same total as the recorded runs (15 min of CPU, 53 min of wall time next to owf). It is now in `paper/REPRODUCING.md` 1b.
- **Coverage** (05:47 UTC, 154 345 lines): all **49** finished roots covered by 132 892 of the 151 445 depth-3 lines; 8 632 + 1 745 lines verified without a search; 0 problems.

## Session 273 (2026-12-28): the final checkpoint

Coverage: 160 739 lines (52 + 2 969 + 157 718 at depth 1, 2, 3), none malformed or repeated. The 50 roots, the region `3^(≥ 51)` and the branch without 3 are covered, by 138 500 lines of depth 3; 10 800 lines (8 982 + 1 818) are verified by the program itself, 146 918 remain as claims. Exit 0.
Sample: 16 lines of 3^50 and 3^51 (seed 210): 16 OK, 0 FAIL, all slices empty. With s258 this completes the 64 lines of the closing-day draw.
