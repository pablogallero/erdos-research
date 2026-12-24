# How to reproduce the checks behind `omega6-verification.md`

One entry per check: the command, the output to expect, the time, and what it does and does not show. Run everything from the repository root.

- **Needs:** Linux, Python 3 (standard library only), `gcc` and GMP (`libgmp-dev`); for the Lean part, `elan`.
- **Tested** on 2026-12-23 (session 256) in a clean copy of the repository (`git archive`), Python 3.12, gcc 12.2, arm64. The times are from that day, at lowest priority on
  a machine with 2 cores that were both busy, so expect less.
- **Not re-run that day:** everything marked *recorded*. There the expected output comes from the logs in the repository.
- `-I` keeps Python from importing files that happen to be in the current directory.

## 1. The search (§3–4 of the note)

**1a. Does the checkpoint cover every finished root?** (2.5 min)

```sh
python3 -I scripts/ck_spotcheck/coverage_check.py notes/data/omega6-v2*.ck.gz
```

Expected: every root listed as DONE is covered, `0 problem(s)`, exit 0. This program shares no code with the search and does not read its logs. It takes the checkpoint lines with three primes as claims and
rebuilds the levels above them in exact arithmetic, so it would notice a skipped prime, a skipped exponent or a line lost in a restart. It does not check the claims themselves; 1b samples them.

**1b. Sample of the claims** (recorded on 2026-12-15: 24 lines `OK`, 1 `TOO_BIG`, 0 `FAIL`; about 20 min that day)

```sh
python3 -I scripts/ck_spotcheck/spotcheck.py relist notes/data/ck-spotcheck-s209-strat-in.txt 2 100000
```

The recorded output is `notes/data/ck-spotcheck-s209-strat.txt`. On 2026-12-23 this was stopped after 25 min, on a machine busy with other checks; the 4 lines done by then were the same as the recorded ones.
Only one of these 25 lines has a number to check, so a run that prints `OK` 24 times shows little. The next command repeats the part of the whole sample that does have numbers: the 46 lines (of 385 solved) with at least one completion. Expected: 46 lines `OK`, `'pp': 21709`, 0 unknown, 0 fail, as recorded in `notes/data/ck-spotcheck-nonempty.txt` (2026-12-24: 15 min of CPU, 53 min in all at lowest priority next to the search).

```sh
python3 -I scripts/ck_spotcheck/spotcheck.py relist notes/data/ck-spotcheck-nonempty-in.txt 2 100000
```

**1c. The program itself** (recorded)

```sh
sh scripts/validate-owf.sh
gcc -O2 -o /tmp/owf scripts/odd_weird_family.c -lgmp
START3=1 STOP3=1 /tmp/owf 6 /tmp/root1.ck
```

- The first command compares the C program with the Python version for `ω = 4` and `5` (1 996 and 706 995 nodes, byte-identical checkpoints) and ends with `ALL OK`. It takes 1–2 min.
- The last one runs root `3^1` from an empty checkpoint. The worker needed 43 s for it on 2026-11-25 and printed
  `STOP3 reached: 3^1 done {'n': 2323823, 'fam': 1335145, 'qchk': 554640, 'star': 563457, 'skip': 0, 'nfail': 0}`. The search is deterministic, so a new run has to print the same line and write the same
  698 checkpoint lines (those of the repository whose prefix starts with `(3, 1)`).
- Any other root works the same way (`START3=E STOP3=E`). `notes/data/omega6-v2-roots.txt` has the counters. Those with `'skip': 0` belong to a complete run and are comparable; with `skip` > 0 they only count
  the part after the last restart. Most roots take hours or days, about 1 200 h in total (`scripts/owf_wall_time.py` reads the workers' logs, which are not in the repository).

**1d. Would the program notice a weird number?** (tests 12 min, `mutants` about 40 min; measured on 2026-12-24 with both running at once on the busy machine; the mutants were run in several parts that day)

```sh
python3 -I scripts/owf_control/weird_control.py search digits mq windows tree star
python3 -I scripts/owf_control/weird_control.py mutants
```

Expected: `0 problem(s)` from both, and `CAUGHT` on each of the 18 lines of the second. The first runs the functions of the C and Python programs from `2^E` instead of `3^E`, where weird numbers exist, and
compares every answer with plain sets or with the list from the second program (3a). It never starts the search itself. The second damages the C code on purpose, one change at a time. This tests the source in the repository, not the image that ran.

**1e. State of the search** (1 s)

```sh
python3 -I scripts/omega6_close_check.py --table
```

Expected: exit 0 once the search is closed, exit 1 while roots are missing.

## 2. The closing exponent `E* = 51` (Lemma D)

```sh
python3 -I scripts/three_e0_exact.py 4 24
python3 -I scripts/three_e0_exact.py 4 23
cp notes/data/e0exact-J5-T51.ck /tmp/e0.ck
python3 -I scripts/three_e0_exact.py 5 51 1000000000000 /tmp/e0.ck
```

Expected: `4 24 True` and `4 23 False` (1 s each), then `5 51 True` (25–50 s). The last command trusts the subtrees in the checkpoint. Without the last argument it starts from nothing: 52.8 million nodes, about 45 min at the speed
measured here (an estimate, not run). That 50 is not enough follows from one number, which `scripts/check_verification_note.py` checks.

## 3. The second program (§5.2)

**3a. Does it find weird numbers when they exist?** (2–4 min)

```sh
python3 -I scripts/root_indep/weird_control.py
```

Expected: `14 roots, 353763 primitive non-deficient numbers, 282 weird; 0 problem(s)`. With base 2 instead of 3, the program has to list exactly the known primitive weird numbers, and it does (OEIS A002975, A258333, A258883, A273815).

**3b. Known counts** (`ω = 4`: 2 s; `ω = 5`: *recorded*, 16 min)

```sh
for E in 1 2 3 4 5 6 7 8 9 10 11 12; do python3 -I scripts/root_indep/enum_root.py 4 $E; done
python3 -I scripts/root_indep/enum_root.py 5 24 --upper --refine
```

Expected: the twelve counts add up to 576; root `3^24` has 2 numbers. All roots for `ω = 5` are in `notes/data/root-indep/K5-counts.txt` (total 3 913 172).

**3c. Root `3^1` for `ω = 6`** (1 s, 1 s; the whole root is *recorded*, 8.6 h)

```sh
python3 -I scripts/root_indep/check_cover.py notes/data/root-indep/K6-E1-chunks.txt
sh scripts/root_indep/run_chunk.sh 6 1 5,7,37,587 600
```

Expected: `numbers 22110180`, `COVER COMPLETE AND DISJOINT`; then one ledger line with `sha=8be3e071914c08fd  primitive non-deficient 1537, weird 0, unknown 0`, the same as in the ledger. Any of its 819 lines can be repeated like this
(a line with `range=LO,HI` needs `LO,HI` as a fifth argument).

**3d. Brute force below `5·10^7`** (11 s)

```sh
gcc -O2 -o /tmp/brute_pnd scripts/root_indep/brute_pnd.c
/tmp/brute_pnd 50000000 6 1 > /tmp/brute61.txt
python3 -I scripts/root_indep/brute_items.py /tmp/brute61.txt notes/data/root-indep/K6-E1-chunks.txt
```

Expected: `brute numbers in exactly one finished item: 1116; in none: 0 []; in several: 0 []`.

## 4. Bounded exponents (§5.3)

```sh
python3 -I scripts/bounded_exp_omega6_check.py 6 1
```

Expected: `'found': 14172, 'perfect': 0, 'pp': 14172, 'notpp': 0` (2 s). Exponents up to 2 (≈ 44.1 M numbers) are *recorded* chunk by chunk in `notes/data/omega6-emax2-chunks.txt`, with the command.

## 5. Kawane's claim (§5.1 and §5.5)

```sh
python3 -I scripts/kawane_v3_check/sum_slices.py notes/data/kawane-v3/run/slice-*.log
mkdir /tmp/kawane
cat notes/data/kawane-v3/kawane-erdos470-v3.zip.part* > /tmp/kawane/v3.zip
python3 -I -m zipfile -e /tmp/kawane/v3.zip /tmp/kawane/x
python3 -I scripts/kawane_v3_check/check_data.py /tmp/kawane/x .
python3 -I scripts/kawane_v3_check/pareto_port_check.py
```

Expected: `RESULT: their run is reproduced: 51 564 tasks, weird = 0, UNRES = 0, every counter as published` (1 s); `RESULT: OK` (3 s); `instances passed: 300 / 300` and both negative controls caught (8 min).
`sum_slices.py` adds up our logs of the run of his program. To repeat the run itself: `deploy/kawane/` (*recorded*, 1 h 51 min with one thread). It is third-party code: read it first and run it without network.

## 6. `3 ∤ n` and `ω = 7`: the 229 numbers (§5.5)

```sh
sh scripts/coprime3_omega7/run.sh /tmp/c3
cmp /tmp/c3/witnesses.txt notes/data/coprime3-omega7-witnesses.txt
```

Expected: `total 229 not shown pseudoperfect 0`, `OK: exact and float stages agree`, and no output from `cmp` (1.5 min). The theorem itself (`ω ≥ 8` if `3 ∤ n`) is proved in Lean and does not depend on this.

## 7. Lean (§6)

```sh
lake exe cache get
lake build
lake build ErdosResearchExtra
python3 -I scripts/check_verification_note.py --axioms /tmp/Ax.lean
lake env lean /tmp/Ax.lean
```

Expected: both builds succeed (tested on 2026-12-23 in the working copy with everything cached, not from scratch). The first download of Mathlib's cache is several GB. The default build takes about 16 min from scratch; the second library is larger (not timed from scratch). The third command also checks the note against the repository
(files, Lean names, figures). The last one (2 min) prints the axioms of every theorem the note cites, 29 today; only `propext`, `Classical.choice` and `Quot.sound` may appear.

## 8. Regnier's case accounting (§7)

```sh
curl -sfo /tmp/inventory.txt https://raw.githubusercontent.com/AndrewRegnier/erdos-470/7580fedc/research/erdos470/constructive/upstream7/inventory.txt
python3 -I scripts/regnier_rank7_check/accounting_check.py /tmp/inventory.txt
```

Expected: `equations needed: 77 (sector 5) + 251 (sector 7); not accounted for: []` (30 s). This checks only the list of cases of that claim, not that the cases are solved.

## What no command here shows

- That each depth-3 claim of the checkpoint is right. The rules that close a node are proved in Lean, the claims are sampled (1b), and a root can be run again (1c), but there is no formal proof of the search.
- That the image that ran the search was built from the C file in this repository. The indications are good: the file has not changed since 23 November, two days before the run started, and `deploy/owf/Dockerfile` rejects the
  code before the bug fix (the build tests for 1 996 nodes at `ω = 4`; the old code gives 911). But its tag (`98d98ea605ab`) is not a commit of this repository, and no hash of the source was recorded. Repeating root `3^1` (1c) would settle it.
