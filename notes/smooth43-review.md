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
