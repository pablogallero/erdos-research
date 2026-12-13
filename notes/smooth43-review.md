# Review of the "43-smooth" preprint (Nawaf, Erdős #470) — session 192 (2026-12-11)

Source: GitHub `Epiqplayz/erdos-470-odd-weird-smoothness` (HEAD 5491247139, 2026-12-01), the source of Zenodo
10.5281/zenodo.24589880 (concept 24589881). Unrefereed; AI-assisted (their `DISCLOSURE.md`). Licence file "Other" (README says MIT),
so we keep **no copy** of their files in the repo, only hashes and our own reproduction. SHA-256 of the files read (all equal to their `SHA256SUMS.txt`):
`paper/odd_weird_43smooth_nawaf.tex` 3b0f2bfd…, `cert_p29_tighten.json` 378cd7f8…, p31 6a4ec0a4…, p37 b4f38ac4…, p41 255e250e…, p43 763911fd….
Their Python code was **not run** (only `verify_smoothness_certificate.py` was downloaded, and it was not executed).

## Why this, now (options compared at the start of the session)

| Option | Value | Chance | CPU | Verdict |
|---|---|---|---|---|
| A. Read + independently reproduce the 43-smooth claim (draft §6 says "must be read and compared"; open since session 157) | closes a write-up TODO; tells us whether a third-party #470 result holds | high (their method is short and fully described) | low–medium (Python, minutes) | **chosen** |
| B. More Kawane Lean (multi-ray bookkeeping) | marginal (all 5 lemmas done, line saturated) | high | low | no |
| C. 15 TOO_BIG spot-check lines at budget 1e6 | marginal (sample already large) | high | medium | no |
| D. Independent count of OPAN(5) = 3 913 172 (A303933) | moderate | needs a region argument for unbounded exponents (multi-session) | medium | later, maybe |
| E. Literature sweep only | small (last sweep 12-09) | — | none | folded into A |

## Their claim and method (read in full: the .tex, README, CLAIM_LEDGER, LIMITATIONS, LEAN4_STATUS)

Theorem 1: no odd weird number is 43-smooth ⇒ P⁺(n) ≥ 47; primitive odd weird ⇒ 2 < I(n) < 96/47; if moreover P⁺(n)² | n, I(n) < 2257/1128.
Method: for each support S ⊆ {3,…,43}, |S| ≥ 3 (|S| ≤ 2 is deficient: 3/2·5/4 < 2), a cone partition of the exponent space
C(e, F) (F frozen, U free, f ≥ e on U). Rules: covered by a known witness | witness leaf if I(e) ≥ 2 | deficient if I_max ≤ 2 |
single jump if |U| = 1 | multi-jump (Lemma 2.1) + split on argmin (e_q, q) if |U| ≥ 2. Termination by König (Lemma 2.2).
**Soundness checked on paper (this session):** Lemma 2.1 is correct (the bound uses I(q^f) < q/(q−1) for some other q ∈ U, which is strict, and p^{f+1}(N−2D) ≤ N ⇔ (N/D)(1 − p^{−(f+1)}) ≤ 2).
The partition is disjoint and exhaustive. Witnesses kill their cone by upward closure (a multiple of a pseudoperfect number is pseudoperfect). A witness from a smaller support also
covers a cone if it divides the cone's minimal point. Termination is not needed for soundness (a run that finishes is the proof). Corollaries (2), (3) follow from n/q deficient.
Theorems 3–7 (Egyptian bound, L-completeness, holes, clean core, σ = 2n+2) were only skimmed; they are not used by Theorem 1, and we do not rely on them.
Lean: 103 declarations on foundations only (Lean 4.36); the certificate replay is NOT in Lean (they say so).

## Our independent reproduction (`scripts/smooth43_check/`)

- `cone_check.py P` — our own implementation of the procedure **from the paper's description** (not from their code), exact `Fraction`/int arithmetic,
  our own subset-sum witness search (greedy, then pruned DFS), every witness re-checked (distinct proper divisors summing to σ − 2n). Exit 1 and `BAD` lines if any leaf is
  weird or undecided. Supports in order of size, then lexicographic; witnesses shared across supports (only those with support ⊆ S are scanned; same answer).
- `compare.py OURS CERT` — compares our witness vectors with theirs, and re-checks with our arithmetic every witness in their JSON (n, σ, A, and the subset), reading the JSON as data.
- Negative control: `cone_check.py 7 --with2` (allows the prime 2) reports `WEIRD {2:1, 5:1, 7:1}` = 70, the smallest weird number. So the tool can fail.

Results (session 192):

| P | supports | our witnesses | their witnesses | same vectors | their witness errors | deficient (ours = their "Deficient") | max exponent | weird / undecided | time |
|---:|---:|---:|---:|---|---:|---:|---:|---|---:|
| 29 | 466 | 578 | 578 | 578/578 | 0 | 285 = 285 | 10 (= theirs) | 0 / 0 | 5 s |
| 31 | 968 | 1 479 | 1 479 | 1 479/1 479 | 0 | 587 = 587 | 16 | 0 / 0 | 44 s |
| 37 | 1 981 | 3 573 | 3 573 | 3 573/3 573 | 0 | 1 184 = 1 184 | 16 | 0 / 0 | 188 s |
| 41 | 4 017 | 9 837 | 9 837 | 9 837/9 837 | 0 | 2 363 = 2 363 | 16 | 0 / 0 | ≈ 31 min (old code, 2 CPUs shared with owf) |
| 43 | 8 100 | partial: 12 764 for \|S\| ≤ 8 (7 007 supports) | 30 368 (12 764 for \|S\| ≤ 8) | counts equal per size 3…8 (8, 192, 1 004, 2 896, 6 164, 12 764); vectors not compared | 0 | — | — | 0 / 0 up to \|S\| ≤ 8 | killed (exit 137, probably memory) at 07:58 during \|S\| = 9, after 45 min |

Our node counts differ from theirs (e.g. 2 200 vs 1 428 for P = 29): we count every visit, including re-visits after a multi-jump and covered cones. Their counting rule is not stated.

## Verdict (session 192)

- For P ≤ 41 the theorem ("no odd weird number is P-smooth") is **independently reproduced**: our code, written from the paper, finds no weird leaf. Its witness vectors are identical to theirs,
  so the two runs explore the same tree. This is the same algorithm, not a second algorithm, but the algorithm is short and checked on paper.
- For P = 43: all 30 368 of their witnesses are correct (our arithmetic), and our own run agrees on every support of size ≤ 8 (0 weird; witness counts equal per size). The supports of size 9–13
  (1 093 supports, 17 604 of their witnesses) were not re-run: the process was killed during size 9.
- Not checked by us: whether their certificate tree is exhaustive (we redo the search instead; for P ≤ 41 that is covered), and Theorems 3–7 (not used by Theorem 1).
- Relation to our ω = 6 work: none logically (they bound the largest prime, we bound ω). Both give the same leaf for some supports with ω ≤ 6 and primes ≤ 43, but nothing more.

## Next step

Finish P = 43 in a later session (low priority): add a `--from-size k` option and checkpoint the witness list per support size (the witness list of sizes ≤ 8 is needed for the covered
test, so either rebuild it, which takes ≈ 10 min, or save it); check memory (the size-9 supports have the largest divisor sets: generate divisors ≤ A only, done, but the
`cur` list is copied per support). Do not spend more than one session on it.

## Session 193 (2026-12-11 09:00 – ~10:35 UTC): P = 43 resumed with checkpoints (unfinished, resumable)

- `cone_check.py` gained `--ckpt=FILE.gz` (witness list rewritten after every support size, and every 2 min within sizes ≥ 9 with a
  `# at k i` line = first i supports of size k done), `--resume` (reloads it and **re-checks every loaded witness as pseudoperfect**, so a bad
  checkpoint cannot hide a weird number; then skips the done supports), `--memgb=G` (address-space limit, MemoryError ⇒ UNKNOWN), and a
  log line for supports that take > 60 s. Resume tested on P = 31 (from the end of size 5 and from support 50 of size 6): witness set
  identical to a full run.
- Run: `nice python3 scripts/smooth43_check/cone_check.py 43 --list --ckpt=notes/data/smooth43/ours-P43-ckpt.txt.gz --resume --memgb=6`.
  Sizes ≤ 8 redone in < 10 min (same counts as session 192: 8, 192, 1 004, 2 896, 6 164, 12 764 cumulative), RSS ≤ 400 MB. **But memory is real:**
  after support #569 (5,7,11,17,23,29,31,41,43) (628 s) RSS was **6 058 MB** (at the 6 GB cap) ⇒ the exit 137 of session 192 was memory. Suspect: `witness()` on a
  leaf with a huge divisor list (`ds` + `suf` + DFS) or the cone recursion. Fix before resuming: cap the divisor count (fall back to UNKNOWN, reported) and log it. Effective CPU ≈ 1/3 core (owf has the CPUs).
- Size 9 (715 supports): the supports that contain 3 are almost all covered; the ones without 3 are slow (#551 (5,7,11,13,29,31,37,41,43)
  took 458 s; #536, #565–#568 60–180 s each). **0 weird, 0 unknown so far.** State at the end of the session: see the `# at` line of the
  checkpoint (`# at 9 568`: supports 1–568 of 715 of size 9 done, 21 154 witnesses cumulative; theirs: 30 368 in total over all sizes).
- Remaining: ≈ 145 supports of size 9 (the slow tail: no 3) + 378 of sizes 10–13 (a support of size ≥ 10 out of 13 primes misses at most
  3, so most contain 3 and should be mostly covered, but the no-3 ones will again be slow). Estimate: 2–4 more sessions at this CPU share. Witness counts per size can be compared with theirs only by
  re-downloading their P = 43 certificate (we keep no copy); the claim that matters (0 weird) needs no comparison.
- **Resume:** same command (it continues from the checkpoint). Do not delete `notes/data/smooth43/ours-P43-ckpt.txt.gz`.

## Session 194 (2026-12-11 11:30 – ~13:05 UTC): memory cause found, divisor cap + meet-in-the-middle fallback, size 9 advanced

- **Cause of the memory blow-up:** support #569 (5,7,11,17,23,29,31,41,43) has leaves such as 5^12·7^10·11^8·17^4·23^5·29^2·31^3·41·43^4 with **more than
  4·10^6 divisors ≤ E = σ − 2n**; `witness()` built them all (plus the suffix sums). Python then keeps the freed memory (RSS stayed at 6 GB).
- **Changes to `cone_check.py`:** `DIVCAP` (default 4e6, `--divcap=N`): above it, `mitm_greedy` is tried. It is the same plain greedy as the fast path, but each step finds the
  largest unused proper divisor ≤ remainder by meet-in-the-middle (two sorted half-lists + bisect), so the full list is never built. If the greedy fails, a hybrid is tried:
  greedy steps until the divisors ≤ remainder are ≤ DIVCAP, then the exact DFS (`subset_dfs`, factored out of `witness()`). Every result is re-checked (distinct proper divisors, sum E).
  Still failing ⇒ UNKNOWN, logged, and kept in the checkpoint as a `B` line. Checkpoints are still written with UNKNOWNs; only WEIRD stops them. An UNKNOWN leaf leaves only that leaf open
  (its cone consists of multiples of it), so it can soundly be settled later. `--trust-ckpt`: on resume, only non-deficiency of the loaded witnesses is checked (the full re-check of 21 154 witnesses took
  > 15 min, longer than a useful chunk). New `verify_witnesses.py FILE START END` re-checks them separately, chunked (negative control `3·5·7` ⇒ BAD). `--only=k:i` re-runs one support.
- **Tests:** P = 31 full run gives a witness set identical to `ours-P31.txt.gz`. `mitm_greedy` = plain greedy on 300 random P = 43 witnesses (identical lists). The 7 leaves where the
  greedy failed are all solved by the hybrid (10–20 s each).
- **Run:** support #569 still hit the 6 GB cap (`MemoryError` ⇒ recorded as `B UNKNOWN-MEMORY (5, 7, 11, 17, 23, 29, 31, 41, 43)` in the checkpoint; its BIG leaves themselves were all solved, 0 UNKNOWN
  leaves). The run went on past it. See the progress line below for where the chunk stopped.
- **State at the end of session 194 (12:58 UTC):** checkpoint `# done 9`, `# at 10 263` (sizes ≤ 9 done except the recorded #569; 263/286 supports of size 10 done), 27 066 witnesses,
  **0 weird, 0 UNKNOWN leaves**, 1 `B UNKNOWN-MEMORY` support (#569 of size 9). After #569 the size-9 tail went much faster than feared. The slow supports (60–570 s) are again those without 3.
  RSS fell back below 1 GB after #569.
- **Witness re-check (`verify_witnesses.py` on the session-193 checkpoint, 21 154 W lines):** lines 0–9 999 OK (0 bad). The chunks 10 000–21 153 did not finish (CPU shared with owf and the run).
- **Next (resume):** (1) `timeout ≤1680 nice -n 5 python3 scripts/smooth43_check/cone_check.py 43 --list --ckpt=/work/repo/notes/data/smooth43/ours-P43-ckpt.txt.gz --resume --trust-ckpt --memgb=6`
  until `# done 13`: 23 supports of size 10 + 78 + 13 + 1 left, probably 1 session. (2) Support #569 alone, with nothing else running: `... --resume --trust-ckpt --only=9:569 --divcap=1e6 --memgb=6`,
  save its output in `notes/data/smooth43/p43-only-9-569.txt`, and if it is clean drop the `B` line (documented). (3) `verify_witnesses.py` on ALL W lines of the final checkpoint (chunks of 5 000,
  ≥ 10 000 for the old part). Only then can the claim "0 weird for P = 43" go into draft §6.

## Session 195 (2026-12-11 14:00 – ~15:30 UTC): P = 43 full pass finished; #569 closed; one support (11:77) still open

- **Full pass (14:00–14:19 UTC):** resumed with `--resume --trust-ckpt --memgb=6`. Sizes 10–13 finished in about 20 min. Checkpoint `notes/data/smooth43/ours-P43-ckpt.txt.gz` is now at `# done 13`: 8 100 supports,
  28 063 witnesses, **weird = 0**, unknown = 2, both `B UNKNOWN-MEMORY` supports: 9:569 `(5,7,11,17,23,29,31,41,43)` and the new 11:77 `(5,11,13,17,19,23,29,31,37,41,43)`.
  The second one ran 399 s and then hit the 6 GB cap (MemoryError). Summary line: `P=43 primes=13 supports=8100 nodes=10781 covered=3415 witness=997 deficient=23 jump1=313 multijump=2016 split=4329 weird=0 unknown=2 maxexp=10`.
- **9:569 alone** (`--only=9:569 --divcap=1e6`, 14:30–14:40): **625 s, RSS 1.26 GB, 343 new witnesses, bad = [], weird = 0, unknown = 0**, maxexp 13; 120 BIG leaves were all solved by the MITM greedy.
  Output (summary + its 343 W lines): `notes/data/smooth43/p43-only-9-569.txt`. The `B` line for 9:569 is still in the checkpoint file (`--only` does not write the checkpoint). Read it as superseded by
  that output. Its 343 witnesses are not yet re-checked by `verify_witnesses.py`; the checker re-checks each witness when it finds it, but the separate re-check is still to do.
- **11:77 alone** (`--only=11:77 --divcap=1e6`, `timeout 2400`, 14:40–15:20): **not finished** in 40 min. There were 298 BIG leaves, all solved (MITM greedy/hybrid OK) and there was no UNKNOWN/MemoryError, but `--only` prints
  only at the end, so the timeout lost everything. Lesson: `--only` needs its own checkpoint (or a longer, uninterrupted run).
- **Status of the claim:** our own P = 43 run has 0 weird on every support except 11:77 (open, no UNKNOWN so far). The draft §6 still must NOT say "reproduced for P = 43" until 11:77 closes and
  `verify_witnesses.py` passes on all W lines (checkpoint + p43-only-9-569).
- **Next:** (1) add a checkpoint to `--only` (save W lines + `# at` progress of the top-level cone; or run 11:77 split into its first-level children); or run it with `timeout` close to the
  background limit as the first thing in a session (≥ 40 min needed). (2) `verify_witnesses.py` in chunks of 5 000 on all W lines. (3) Draft §6 wording.

## Session 196 (2026-12-13 17:09 – ~18:45 UTC): support 11:77 closed ⇒ our P = 43 pass is complete (0 weird)

- `cone_check.py --only-log=FILE` (new): with `--only`, every new witness is appended to FILE and flushed as soon as it is found. A restart reloads FILE (only complete lines; support and non-deficiency asserted), so those leaves count as
  covered and a timed-out `--only` run resumes instead of starting over. It was not needed in the end: the run finished in one go.
- **11:77 `(5,11,13,17,19,23,29,31,37,41,43)` alone** (`--resume --trust-ckpt --only=11:77 --divcap=1e6 --memgb=6 --only-log=…`, 17:10–18:16 UTC, with no other cone run but a verifier chunk in parallel):
  **3 966 s, RSS 881 MB, 1 962 new witnesses, bad = [], weird = 0, unknown = 0**, maxexp 12. Output (summary + W lines; identical to the log): `notes/data/smooth43/p43-only-11-77.txt`.
- ⇒ **Our own P = 43 run: 0 weird on all 8 100 supports.** The two `B UNKNOWN-MEMORY` lines in the checkpoint (9:569, 11:77) are superseded by `p43-only-9-569.txt` and `p43-only-11-77.txt`.
- **Witness re-check (`verify_witnesses.py`)**, ledger `notes/data/smooth43/verify-ledger.txt`: checkpoint W lines 0–17 499 OK (0–9 999 in s194, 10 000–17 499 in s196). The chunk 17 500–22 499 under `ulimit -v 3 GB` died with MemoryError
  on a BIG leaf (default DIVCAP 4e6) ⇒ `verify_witnesses.py` now honours `DIVCAP=…` in the environment (e.g. `DIVCAP=1e6`); the retry with `DIVCAP=1e6`, `ulimit -v 5000000` passed 17 500–21 499 ⇒ **W lines 0–21 499 OK, 0 bad**.
- **Remaining:** re-check checkpoint W lines 21 500–28 062, plus `p43-only-9-569.txt` (343) and `p43-only-11-77.txt` (1 962), with `DIVCAP=1e6`, `ulimit -v 5000000`, chunks of ≤ 2 500 (BIG leaves are slow).
  After that, draft §6 can say "independently re-verified" and the 43-smooth line is finished.

## Session 197 (2026-12-13 19:38 – ~21:10 UTC): witness re-check COMPLETE + P = 43 vector comparison ⇒ 43-smooth line DONE

- **`verify_witnesses.py` finished** (ledger `notes/data/smooth43/verify-ledger.txt`, `s197` lines): checkpoint W lines 21 500–28 062 (`DIVCAP=1e6`, `ulimit -v 5000000`, chunks of 1 500, about 10 min each),
  `p43-only-9-569.txt` 343/343, `p43-only-11-77.txt` 1 962/1 962. ⇒ **all 30 368 witnesses of our P = 43 run were re-checked in a fresh process, 0 bad** (0–9 999 in s194, 10 000–21 499 in s196, the rest in s197).
- Failed and fixed: the first 11:77 chunk (0..1000, `DIVCAP=1e6`) died with MemoryError in `subset_dfs` (suffix sums; freed memory piles up inside one Python process on these 11-prime leaves).
  Redone with `DIVCAP=2e5` in chunks of 100 (a new process each time): ≈ 20 s per chunk, all OK. Lesson: for large supports, use small chunks and a low DIVCAP.
- **Vector comparison P = 43:** their `cert_p43_tighten.json` was re-downloaded from raw.githubusercontent at HEAD 5491247139 (SHA-256 763911fd…, the same as in s192), only to /tmp, and deleted afterwards.
  `compare.py` on our W lines (checkpoint + both `p43-only-*`) gives `theirs=30368 ours=30368 common=30368 only_theirs=0 only_ours=0 their_witness_errors=0`.
  ⇒ for P = 29, 31, 37, 41 and 43 our independent implementation reproduces their certificate **exactly**. Their code was still not run.
- **43-smooth line: DONE.** Draft §6 has its final wording. Nothing else is pending here (optional only: the Lean side, which they do not have either; not planned).
