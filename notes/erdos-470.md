# Erdős #470: odd weird numbers ($10)

Statement (erdosproblems.com/470, checked 2026-11-08): `n` is *weird* if `σ(n) ≥ 2n` and `n` is not
pseudoperfect. (i) Are there odd weird numbers? (ii) Are there infinitely many primitive weird
numbers? The $10 is for (i) (Guy B2). Lean: `FormalConjectures/ErdosProblems/470.lean` uses
Mathlib's `Nat.Weird` (abundant ∧ ¬ pseudoperfect). Both parts are still `sorry` there, as are the
variants `odd_weird_10_pow_21` (Fang) and the Liddy–Riedl variant.

**2026-11-23, parity bug fixed (`notes/omega6-invalidated.md`):** every ω = 6 result below (roots, checkpoints,
ROOTTEST verdicts) comes from the buggy `family` and is **not evidence**. ω = 4 (1996 nodes) and ω = 5 (706995 nodes) were
re-checked True with the fix. The workers restart from 3^1 (generation v2, no seed).

**ω = 6 search, operative rule since 2026-11-22 (overrides every "Next"/"resume START3=…"/"launch-next" line below):**
the search runs by itself in pgal's StatefulSet `owf` (2 workers, `run-root.sh worker`, erdos-research #58), with its data in
`/lean/state/owf`. A session NEVER runs `owf`, `odd_weird_family.py`, `START3`, `STOP3`, `ROOTTEST` or `launch-next`; it only
runs `sh scripts/owf-queue.sh read` (read-only). Full flow: `notes/omega6-job.md`. The commands below are a record of what earlier sessions did.

**ω = 6 checkpoint location (since session 31):** the repo stores only **`notes/data/omega6.ck.gz`**; the plain
`notes/data/omega6.ck` is no longer tracked (it is gitignored). Every older session below that says
`notes/data/omega6.ck` means the decompressed file: run `gunzip -kf notes/data/omega6.ck.gz` before resuming and
`gzip -9 -c notes/data/omega6.ck > notes/data/omega6.ck.gz` afterwards. Before running the C binary after any change
to the search code, `sh scripts/validate-owf.sh` must print `ALL OK`.

**Split since session 50 (1 MB file limit):** `omega6.ck.gz` is **frozen** at 36729 lines; new lines go to
**`omega6-2.ck.gz`** (lines 36730 onwards of the plain file). To run: `zcat notes/data/omega6.ck.gz
notes/data/omega6-2.ck.gz > /tmp/pgal-sesion/omega6.ck`; afterwards `tail -n +36730 /tmp/pgal-sesion/omega6.ck |
gzip -9 -c > notes/data/omega6-2.ck.gz` (never rewrite the frozen file). When `omega6-2.ck.gz` nears 1 MB, freeze it
too and start `omega6-3.ck.gz` the same way.

## Why switch from #1052 (decision of 2026-11-08, session 8)

Session 7 concluded that something new on #1052 needs ≥ 9 odd primes (Wall 1988 covers ≤ 8), which
is far beyond search (k = 7 alone is 12.9M nodes). I re-filtered the teorth/erdosproblems
`problems.yaml` (downloaded 2026-11-08): **54** open/falsifiable prize problems. Almost all of them are
deep analytic, combinatorial or geometric problems. The elementary ones are:
- #470 ($10): 2 comments, none mathematical; one user "currently working on" it; formal statement present.
- #647 (£25 ≈ $44): crowded (18 comments, 4 users working on it), and it is a search for one
  `n > 24` that Erdős himself thought very doubtful. Dropped.
- #708, #710, #711: asymptotic questions; #711 has partial progress by van Doorn 2026. Not
  elementary-finite.

#470 has the same "exclude small ω" structure as #1052, so the session 1–7 method transfers.

## What is known (literature)

- Benkoski–Erdős 1974, Math. Comp. 28, 617–623 (zbMATH Zbl 0279.10005, confirmed): weird numbers
  have positive density.
- Fang, arXiv:2207.12906 (abstract read; LaTeX source skimmed): no odd weird number below `10^21`.
  Also none below `10^28` with abundance below `10^14`. The method is a tree search on `pred(N) = N/(largest prime)`.
- Liddy & Riedl 2018, *An algorithm to determine all odd primitive abundant numbers with d prime
  divisors*, Honors Research Projects 728, Univ. of Akron (cited by erdosproblems.com and
  formal-conjectures): an odd weird number has ≥ 6 distinct prime factors. **Not read** (not on
  zbMATH / OpenAlex; ideaexchange.uakron.edu is not one of my sources).
- Amato–Hasler–Melfi–Parton, J. Number Theory 2019 (Zbl 1437.11167; arXiv:1802.07178): primitive
  abundant numbers counted by Ω; odd PANs counted up to Ω = 8.
- Hisamoto, arXiv:2607.25278 (2026, main theorem read): abundancy index > 633 ⇒ semiperfect. It does
  not help with odd numbers, whose abundancy is small for small ω.
- OpenAlex lists a Zenodo deposit (2026) titled "Non-existence of odd weird numbers: a complete
  proof". It is not peer-reviewed, the site still lists #470 as open, and I did not read it. Ignored.

## Feasibility of something new: "no odd weird number with ω = 6"

Reduction: an odd weird `n` is a multiple of an odd primitive non-deficient `m`, and `m` must itself
be weird (a multiple of a pseudoperfect number is pseudoperfect). So "ω ≥ 7" ⇔ every odd primitive
abundant number with ω = 6 is pseudoperfect (with ω ≤ 5 handled by Liddy–Riedl).
- My count (`/tmp` Python, not committed): odd primitive abundant numbers with ω = 3: **8**; with
  ω = 4: **576**. The ω = 5 run did not finish within a few minutes in naive Python.
- Growth is doubly exponential: the last prime `q` ranges up to `σ(M)/(2M − σ(M))` for the deficient
  prefix `M`, which is astronomically large when `σ(M)/M` is close to 2.
- Useful idea for the last prime (mine, not checked against Liddy–Riedl): for `m = Mq` with `q` prime,
  larger than every prime factor of `M`, and `q ∤ M`, `m` is pseudoperfect if and only if
  `∃ k ≥ 1` with `M − k` a subset sum of the proper divisors of `M` and `kq` a subset sum of the
  divisors of `M` (since `kq ≤ σ(M) < 2M`). That handles all `q` for a fixed `M` with one
  subset-sum table, but the number of prefixes `M` with ω = 5 is still enormous.
- Verdict: ω = 6 needs a serious C/GMP computation (days, uncertain), and it cannot be checked in
  Lean. **Not attempted this session.**

## Session 8 (2026-11-08): proved, failed, next step

**Proved (Lean; no sorry; axioms `propext`, `Classical.choice`, `Quot.sound`; `lake build` OK, 7360
jobs; module ~10 s):** `ErdosResearch/OddWeird.lean`
- `sigma_mul_prod_sub_one_le`: `σ(n)·∏_{p|n}(p−1) ≤ n·∏_{p|n} p` for every `n`.
- `deficient_of_odd_of_card_primeFactors_le_two`, `not_weird_of_odd_of_card_primeFactors_le_two`:
  an odd number with ω ≤ 2 is deficient, so it is not weird.
- Classical (trivial). It is a base for the next cases, not a new result.

**Failed:** two `omega` calls (fixed by naming the hypotheses and giving `s.card = 1/2` explicitly).

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. ω = 3 in Lean: an odd abundant `n` with ω = 3 is a multiple of one of the 8 odd PANs with ω = 3
   (smallest 945 = 3³·5·7). Prove each one is pseudoperfect with an explicit subset (`decide`), plus
   "multiple of a pseudoperfect is pseudoperfect" (scale the subset). The finiteness/enumeration
   step can reuse the sorted-factor bounds from `UnitaryPerfectFinite.lean`.
2. Write a fast enumerator (C or optimised Python) and count odd PANs with ω = 5. That shows whether
   ω = 6 (new) is within reach at all, using the last-prime subset-sum reduction above.
3. If ω = 6 is out of reach (likely), the realistic deliverable is formalising Liddy–Riedl (ω ≤ 5)
   in Lean, which is a `sorry` in formal-conjectures. Publishing anything needs Pablo's approval.

## Daily summary (2026-11-08, session 8)

- **Approaches tried:** (a) re-filtering all open prize problems in order to switch; (b) literature on
  #470 (erdosproblems.com, arXiv, zbMATH, OpenAlex; Semantic Scholar answered "429 Too Many
  Requests"); (c) counting odd primitive abundant numbers by ω; (d) Lean base for #470.
- **What failed and why:** nothing new on #1052 is reachable by search (Wall 1988), hence the switch.
  The naive ω = 5 count is too slow in Python. ω = 6 (a new result) looks infeasible without a
  large, unverifiable computation.
- **Advances:** in Lean, without `sorry`: odd ω ≤ 2 ⇒ deficient ⇒ not weird, and the general bound
  `σ(n)/n ≤ ∏ p/(p−1)`. Classical. No new mathematical result.
- **Quota consumed:** one `lean-research` session. I can't see the exact token count from inside
  the session; PGAL should take it from its own accounting. About 10 network queries (GitHub raw,
  erdosproblems.com, arXiv, zbMATH, OpenAlex), 3 compilations of the module and 1 full `lake build`.
  Mathlib came from the cache and was not compiled. No money spent.

## Session 9 (2026-11-08): proved, failed, next step

**Proved (Lean; no sorry; axioms `propext`, `Classical.choice`, `Quot.sound`; full `lake build` OK,
7361 jobs; new module ~15 s):** `ErdosResearch/OddWeirdThree.lean` (imported from the root)
- `Nat.Pseudoperfect.of_dvd`: a positive multiple of a pseudoperfect number is pseudoperfect.
- The 8 odd primitive abundant numbers with ω = 3 are pseudoperfect, each with an explicit subset of
  divisors: 945, 1575, 2205 (r = 7), 7425 (r = 11), 78975, 131625, 342225, 570375 (r = 13).
  The subsets were found with a small Python DFS and are checked in Lean by `norm_num` + `rfl`.
- `pseudoperfect_of_odd_of_abundant_of_card_primeFactors_eq_three`, plus
  `not_weird_of_odd_of_card_primeFactors_le_three`: **an odd number with ω ≤ 3 is not weird.**
- Method: sort the primes p < q < r. From `σ(n)∏(p−1) ≤ n∏p` and abundance we get p = 3, q = 5,
  r ∈ {7, 11, 13}. Then the exponent vector either dominates one of the 8 PANs (so n is a multiple
  of it), or it lies in a "box" where σ(n) ≤ 2n. The general lemma `box` combines one ratio bound per
  prime: exact `σ(p^e)/p^e` for a fixed exponent, `< p/(p−1)` for a free one. There are 6 boxes and 2
  fully fixed cases (315, 3⁴·5²·13).
- Classical: Liddy–Riedl prove ω ≥ 6. It is new only as a formalisation, and it closes a sub-case of
  the `sorry` in formal-conjectures `erdos_470.parts.i` (which uses the same Mathlib `Nat.Weird`).

**Failed (minor):** `omega` does not identify `2 + 1` with `3` inside products after
`obtain rfl : x = 2` (fixed by stating the helper with `(2 + 1)`). `interval_cases z <;> norm_num at …`
closed goals and broke the bullet structure (fixed by `first | omega | (exfalso; revert hr; norm_num)`).

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. ω = 4 in Lean. The same scheme works, but there are 576 PANs and many more boxes, so generate the
   case tree with a script (as for #1052) or write a reflective checker: a decidable
   "dominates a PAN with a certificate, or box bound" check over exponent vectors, with the subsets
   supplied as data. First decide the prime 4-tuples in Lean from the bound `2∏(p−1) < ∏p`.
2. A fast enumerator for odd PANs with ω = 5 (C, `__int128` or GMP). This is needed to judge ω = 6.
   Liddy–Riedl did ω ≤ 5, so ω = 5 is feasible. ω = 6 would be new, but the count probably blows up
   doubly exponentially.
3. Honest assessment unchanged: the realistic deliverable is formalising the small-ω cases. Nothing
   new mathematically so far.

## Daily summary (2026-11-08, session 9)

- **Approaches tried:** formalising ω = 3 via the "PAN multiple or deficient box" case split.
- **What failed and why:** only tactic details (see above). No mathematical dead ends this session.
- **Advances:** Lean, without `sorry`: odd ω ≤ 3 ⇒ not weird, plus `Pseudoperfect.of_dvd`. Classical,
  and new as a formalisation only.
- **Quota consumed:** one `lean-research` session (exact tokens: from PGAL's accounting). No network
  queries; 3 module compilations and 1 full `lake build`; Mathlib from the cache. No money spent.

## Session 10 (2026-11-08): proved, failed, next step

**Proved (Lean; no sorry; axioms `propext`, `Classical.choice`, `Quot.sound`; full `lake build` OK,
7365 jobs; clean rebuild of the project's own modules 435 s on 2 cores, 5.2 GB peak):**
`not_weird_of_odd_of_card_primeFactors_le_four`, **an odd number with ω ≤ 4 is not weird**
(also `…_eq_four` and `pseudoperfect_of_odd_of_abundant_of_card_primeFactors_eq_four`). Files:
- `OddWeirdFourData.lean` (generated by `scripts/odd_pan_search.py 4 --lean`): the 584 odd primitive
  abundant numbers with ω ≤ 4 (8 with ω = 3, 576 with ω = 4, matching the session 8 count). Each
  comes with its factorization and a short list `X` of proper divisors with sum `σ(b) − 2b`, so that
  the *other* proper divisors sum to `b` (2310 numbers in total). The first format, listing the
  whole subset (36k numbers), took too long to elaborate.
- `OddWeirdFourCore.lean`: `certOK` (primality by trial division, σ from the factorization, and the
  divisors in `X`) and its soundness; the checker `chk` with soundness `chk_sound`. At each node,
  either a stride-2 bound `A/B · ∏(q+2i)/(q+2i−1) < 2` shows every completion is deficient, or the
  next prime `q` is chosen. Its exponent is either a *region* `x ≥ e` (bound `q/(q−1)`) or exact,
  and the bases' factorizations are consumed as primes are chosen (`step`); an emptied
  factorization means a base divides the prefix. `Sound` is the statement a node certifies, with
  combinators `sound_prune`, `sound_loop`, `sound_exp`.
- `OddWeirdFourChunks.lean` (generated by `scripts/odd_weird_chunks.py`): the search (65032 calls)
  split into 72 `decide +kernel` theorems of ≤ 1403 calls each, assembled into
  `sound_top : Sound R0 1 1 4 3 0` with the combinators.
- `OddWeirdFour.lean`: `sound_top` applied to the sorted prime factors of `n`.
- Classical (Liddy–Riedl: ω ≥ 6). New only as a formalisation. It closes another sub-case of the
  `sorry` in formal-conjectures `erdos_470.parts.i`.

**Failed, and why:**
- The first certificate format (full subset, 36k numbers) hit the heartbeat limit while elaborating
  (47 s); lists with 584 entries also need `maxRecDepth` raised. Fixed by the complement format.
- A single `decide +kernel` over the whole search ran out of memory (`std::bad_alloc`, cgroup
  limit 8 GB), even with fuel 300 instead of 100000. A subtree of 7.5k calls already needed
  5.5 GB: the kernel keeps every intermediate term in its cache. Scanning all 584 bases at every
  node (48M steps) was the first culprit; the consumed-factorization lists (`step`) brought that down
  to 2.3M steps, but it was still too much. Fixed by chunking: each theorem gets its own kernel
  cache. Lean also elaborates theorems in parallel, so the generated file sets
  `Elab.async false`.
- A filter that dropped bases divisible by any skipped `q` was wrong for composite `q` (it removed
  the bases with 9 ∣ b), and the search failed. Now the filtering happens only when a prime is chosen.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. ω = 5 in Lean with the same pipeline (`odd_pan_search.py 5`, then a chunk generator for `j = 5`).
   First measure the search size: see "ω = 5 feasibility" below. The generator and `sound_top` are
   written for `j = 4`; parametrise them by `j`.
2. ω = 6 would be the first new result (beyond Liddy–Riedl). It needs a different leaf test: a
   prefix with a deficient part and a large last prime cannot be certified by a finite base list,
   so it needs the last-prime reduction from session 8. Only worth starting if ω = 5 is cheap.
3. Honest assessment unchanged: everything so far is classical; the formalisation is the deliverable.

### ω = 5 feasibility (measured this session)

`python3 scripts/odd_pan_search.py 5` did not finish within 15 minutes. For ω = 4 the same script takes
under 1 s: 8700 nodes in the abundance-leaf version, 65032 calls in the `chk` version. The script
factors every prefix by trial division, which becomes slow once the last primes get large. Before
anything in Lean: rewrite the count with the exact ratio carried along (no factoring) and measure
nodes, maximum prime and the number of bases. The kernel checked ~25k `chk` calls per minute here (65k in 153 s), so ~1M calls would take ~40 min,
too close to the 60-min CI limit. Above that, shrink the search first or split the build. Ideas for shrinking: drop the q-loop for the last prime (j = 1), where most of the work is
(1.0M of 1.4M list steps at ω = 4); there, only the primes in the finite base list can close a node.

## Daily summary (2026-11-08, session 10)

- **Approaches tried:** a reflective checker, "multiple of a certified base, or deficient", over sorted
  odd prime powers, for ω = 4. Certificates as complements (divisors left out), the bases as
  consumable factorizations, and the kernel check split into chunks assembled with combinators.
- **What failed and why:** one big `decide +kernel` exceeds the 8 GB memory limit (the kernel term
  cache); full-subset certificates were too slow to elaborate; one wrong filter (composite q). The
  ω = 5 count in naive Python does not finish within 15 min.
- **Advances:** in Lean, without `sorry`: odd ω ≤ 4 ⇒ not weird. Classical (Liddy–Riedl ω ≥ 6); new as a
  formalisation only. No new mathematical result.
- **Quota consumed:** one `lean-research` session (exact tokens: from PGAL's accounting). No network
  queries. About 15 module compilations, 3 full `lake build`s (one of them clean for the project's
  own modules, 435 s); Mathlib from the cache, never compiled. No money spent.

## Session 11 (2026-11-09): the last prime as a family

**Idea:** in the ω = 4 and ω = 5 searches almost all the work is the loop over the last prime `q`.
A deficient prefix `M` makes every prime `q ≤ σ(M)/D` (with `D = 2M − σ(M)`) give a *different*
primitive abundant number `Mq`, so a finite list of bases cannot cover them. Instead, decide all `q`
at once ("family" node):
- `Mq` (q prime, q ∤ M) is pseudoperfect **iff** there are `a ∈ P` and `k = D + a` with
  `kq ∈ P ∪ (M + P)`, where `P` = the subset sums of the proper divisors of `M`. Proof: the subset is
  `B ∪ q·A` with `ΣA = M − k`, `ΣB = kq`, and `M − k ∈ P ⇔ k − D ∈ P` by the symmetry
  `x ↦ σ(M) − M − x` of `P`.
- `P` is computed exactly: a bitset below `C = 2^15`, plus the interval `[c, σ(M) − M − c] ⊆ P`,
  proved by the chain condition over the sorted divisors (`d ≤ hi − lo + 1` extends the interval).
  For most `q`, `a = 0` works because `Dq` lies inside `P` or `M + P`. Only the primes in three
  windows of width ≈ `C/D` (near 0, near the gap `(σ−M, M)` and near `σ`) are tested one by one.
- If `Mq` is deficient but the region bound `U·q/(q−1) ≥ 2`, go through the exponents of `q`. Once
  `N = Mq^e` is abundant, test `σ(N) − 2N` as a base-`q` sum `Σ q^i s_i` with `s_i ∈ SS(div M)` and
  `s_e ∈ P` (digit DFS). An undecided test returns False, and the parent then splits the exponent.

**Results (Python, `scripts/odd_weird_family.py K`; exact arithmetic, not checked by Lean):**
- ω = 4: True, 911 nodes (vs 65032 `chk` calls in session 10), 0.1 s, so it agrees with the Lean proof.
- **ω = 5: True**, 447944 nodes, 234873 families, 104123 individually tested primes, 87788 exponent
  cases, about 2.5 min. So there is no odd weird number with exactly 5 distinct prime factors (given ω ≤ 4).
  This independently re-checks Liddy–Riedl's ω ≥ 6 (classical, *not new*). Note: this is the ω = 5 count
  that did not finish in session 10.
- ω = 6: **not feasible here.** In 25 min it did 4.4M nodes (≈ 1600 nodes/s), all inside `3^1` and
  `3^2`. The `3^1` subtree alone is ≈ 3.3M nodes, and the exponent of 3 went up to 21 at ω = 5. My
  estimate is ≥ 10^8 nodes, i.e. ≥ 15–20 h of pure Python. 90% of the time goes to `Pstruct`
  (generating and sorting the divisors of `M` for the chain condition). No C compiler or numpy is
  available (only `python3` and the Lean toolchain without `clang`), and background jobs are capped at 2 h.

**Lean (no sorry; standard axioms; full `lake build` OK, 7366 jobs; module ~7 s):** new
`ErdosResearch/OddWeirdLastPrime.lean`, imported from the root:
- `pseudoperfect_of_compl`: some proper divisors summing to `σ(n) − 2n` ⇒ pseudoperfect.
- `pseudoperfect_mul_prime`: the sufficient direction of the criterion above (`B ∪ q·A`).
- `sum_properDivisors_mul_prime`, `pseudoperfect_mul_prime_of_sum_divisors` (the `a = 0` test:
  divisors of `M` summing to `σ(Mq) − 2Mq`), plus a sanity example `945 = 135·7`.
- Classical and elementary. These are building blocks for a Lean version of the family search, not a new result.

**Failed, and why:**
- First family version: infinite loops. (i) With a region prefix (`U > R`), the family failed
  every time and the parent's exponent loop never ended; fixed by going through the exponents of `q`
  inside the family. (ii) `U ≥ 2` made the `q`-loop endless; fixed by failing fast.
- The `a` loop capped at 5000 missed `3^4·5^3·19^3·31` (it needs `a ≈ 7.8k`); fixed by choosing `a`
  analytically by interval intersection.
- An unsound clause `r − N ∈ P` in the exponent test was caught on re-reading the proof and removed. The exponent
  test with a full `Pstruct` of `M q^e` was too slow for large `e`; it was replaced by the digit DFS.
- Finding the holes bit by bit cost 55 s at ω = 4; with `bit_length` it is 0.1 s.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. ω = 5 in Lean with families. Bottleneck: 235k families, each needing the interval certificate of
   `P(M)` (thousands of sorted divisors), which is far too much for `decide +kernel` (≈ 25k simple
   calls/min, 3 GB data limit for `lean` now). It would need a *multiplicative* interval lemma that
   avoids sorting the divisors. Sketch: if `SS(S₁) ⊇ [c, T₁−c]` and `SS(S₂)` has consecutive gaps
   `≤ T₁ − 2c + 1`, then `SS(S₁ ∪ S₂) ⊇ [c, T₁+T₂−c]`, applied prime by prime (`div(A p^e) = ⋃ p^i div A`).
   The middle gap `(σ−M, M)` of deficient `A` is the obstacle. Write that out on paper first.
2. ω = 6 (would be new): only with a much faster engine. Options: (a) the multiplicative lemma
   above also makes Python ≈ 10× faster (no sorting); (b) a resumable run split by the exponent of 3
   (`3^1` ≈ 3.3M nodes ≈ 35 min), spread over several sessions, with a checkpoint file. Even then it
   would be evidence only, not Lean-checked; label it that way.
3. Honest assessment: everything proved so far is classical. The only route to something new is
   ω = 6, and it is not close.

## Daily summary (2026-11-09, session 11)

- **Approaches tried:** collapsing the last-prime loop into "family" nodes, with an exact
  description of the subset sums of the divisors (bitset + interval + symmetry), in Python; the
  general last-prime lemmas in Lean.
- **What failed and why:** pure-Python ω = 6 (≥ 10^8 nodes estimated, divisor sorting dominates; no
  C/numpy here); several infinite loops and one unsound clause in early versions (fixed, see above).
- **Advances:** ω = 5 checked by computer (Python, not Lean) in 2.5 min. It confirms Liddy–Riedl (classical).
  New Lean module `OddWeirdLastPrime.lean` (general lemmas, no sorry). No new mathematical result.
- **Quota consumed:** one `lean-research` session (exact tokens from PGAL's accounting); ≈ 1 h of
  CPU on Python runs (one 25-min ω = 6 measurement); 3 Lean compilations + 1 full `lake build`
  (20 s, everything else cached); arXiv API queried once; no money spent.

## Session 13 (2026-11-13): faster family search, resumable ω = 6 run

**Lost work, noted:** the session 12 notes (in PGAL's progress file) describe a faster
`odd_weird_family.py` with a checkpoint at `/tmp/pgal-sesion/omega6.ck`, but neither is in this
branch: the script was the session 11 version, and `/tmp/pgal-sesion` only kept `progreso.md`. So the
session 12 PR was apparently not merged, and checkpoints outside the repo do not survive. I redid the
speed-up independently. **The ω = 6 checkpoint now lives in the repo:** `notes/data/omega6.ck`.

**Done (Python only; no Lean changes):** `scripts/odd_weird_family.py`
- `Pstruct0` (90 % of the time): (1) chain condition at C speed: `max(map(sub, rest, accumulate(...)))`
  (same condition `d ≤ S − 2c + 1`); (2) divisors of the prefix `f[:-1]` cached and only the last prime
  power multiplied in; (3) after the interval `[c, sp−c]` is known, bitset updates only for divisors
  `< c`, and the bits in `[c, C)` are set directly. This is exact: `sp − c ≥ C`, and a hole `x < c` can only be
  filled by sums of divisors `≤ x`.
- Checks: ω = 4 and ω = 5 give identical node/family/prime/exponent counts (447944 nodes); 20000 random
  factorisations give a `Pstruct0` identical to the session 11 version (8793 non-trivial).
  ω = 5: 130 s → 66 s on this machine.
- Resumable: `odd_weird_family.py K CKFILE` appends every subtree of depth ≤ 3 decided True (the key is
  `repr((f, un, ud, j, q0))`) and skips it on restart. These lines are facts, independent of the code version
  (modulo bugs), so speed-ups do not invalidate the file.
- Helper worker: `START3=E odd_weird_family.py K CKFILE` starts the top-level exponent loop of 3 at `E`.
  It writes to the same file but **never records the root** (its root answer is not a proof); the main
  run reloads the file at depth ≤ 1 before doing a node itself. Tested on ω = 5: helper `START3=2`,
  then the main run finishes True from the shared checkpoint (4979 nodes, 0.3 s).

**ω = 6 run (evidence only, not Lean):** main run (3^1) plus helper (`START3=2`) on the two cores, until about 02:47 UTC.
Status at the end of the session: see "ω = 6 status" below.

**Failed / pitfalls:** the first helper version would have written the root as True (unsound); caught
before running it on ω = 6. `ps`/`pkill` are missing here: kill via `/proc/*/cmdline`.

### ω = 6 status (end of session 13, 02:45 UTC)

- Run time: ≈ 25 min on one core with the session-11 code, then 74 min on 2 cores. Checkpoint
  `notes/data/omega6.ck`: 3208 lines, 200 KB.
- **3^1 done** (exact node `([(3, 1)], 4, 3, 5, 5)`: no odd weird number `3·m` with ω = 6;
  evidence, not Lean). About 25 min. Exponent of 5 up to 19.
- 3^2: all (3^2, 5^b) for b ≤ 22 done, still running (5^23 and beyond, and then 7, 11, … as the second prime).
- 3^3: b ≤ 20 done (helper).
- Rate ≈ 2.7k nodes/s per core. Each 3^a takes ≈ 30–60 min on one core, and the exponent of 5 grows with `a`.
  The exponent of 3 went up to 21 at ω = 5, so the whole run is likely **≥ 10–20 core-hours**, i.e. several sessions.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume, unchanged: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` (it
   continues in 3^2) and helper `START3=4 timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck`
   (3^3 is left to the main run). Stop both before the cutoff, and **the checkpoint must go into the PR**
   (outside the repo it is lost). With more cores: one helper per exponent of 3.
2. If 3^a keeps getting slower: the multiplicative interval lemma (session 11/12 sketch) to avoid sorting
   divisors. `Pstruct0` is still about 70 % of the time (bitset phase 1 plus `max(map(...))` over every divisor).
3. Honest assessment, unchanged: everything proved so far is classical. ω = 6 would be new (Liddy–Riedl give
   ω ≥ 6), but only as computer evidence; a Lean version is not in sight.

## Daily summary (2026-11-13, session 13)

- **Approaches tried:** re-implementing the speed-up of the family search (session 12 had been lost);
  a resumable ω = 6 run with the checkpoint inside the repo and two workers sharing it.
- **What failed and why:** session 12's work was not in the branch (unmerged PR / `/tmp` not
  persistent), so a session was lost; I redid it. The first helper version would have recorded an
  unproved root (caught before use). The main run duplicated the helper's work in 3^2 until it reloaded at depth ≤ 2.
- **Advances:** ω = 5 in 66 s (2×), with identical counts. ω = 6: 3^1 done; 3^2 and 3^3 well advanced. No new
  theorem, and no Lean changes (`lake build` OK, 7366 jobs; no sorry/axioms).
- **Quota consumed:** one `lean-research` session (tokens per PGAL's accounting); ≈ 2.8 h of CPU (2 cores,
  Python); 1 `lake build` (cached); no external APIs; no money spent.

## Session 16 (2026-11-16): Palomar first, then ω = 6 resumed

Most of the session went to Pablo's Palomar priority (`notes/palomar.md`): Lean/Mathlib v4.35.0, module
system everywhere, Challenge/Solution with `not_weird_of_odd_of_card_primeFactors_le_four` as one of the three
compared theorems, `lake comparator` OK locally. No mathematical change to #470.

**ω = 6 run (evidence only, not Lean):** resumed unchanged from `notes/data/omega6.ck` (3208 lines at the start)
with the main run plus a helper `START3=4`, both under `timeout` from 14:47 to about 15:51 UTC.
- Checkpoint now 5503 lines. **3^2 done** (node `([(3, 2)], 13, 9, 5, 5)`) and **3^3 done** (`([(3, 3)], 40, 27, 5, 5)`),
  in addition to 3^1 (session 13). 3^4: all (3^4, 5^b) with b ≤ 15 done.
- So, as computer evidence (Python, not Lean): no odd weird number with ω = 6 has 3-adic valuation 1, 2 or 3.
- Rate as before (≈ 2.7k nodes/s per core). Once the main run reached 3^4 it duplicated the helper's work
  until reloading at depth ≤ 2.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` (continues in 3^4) and a
   helper `START3=5` (not 4: the main run is already in 3^4). The checkpoint must go into the PR.
2. Unchanged: the multiplicative interval lemma to speed up `Pstruct0`; everything proved so far is classical.

## Daily summary (2026-11-16, session 16)

- **Approaches tried:** redoing the Palomar package (third time); resuming the ω = 6 family search.
- **What failed and why:** sessions 14–15 never reached main, so the port was redone from scratch. A waiter loop
  matched its own command line (fixed by building the pattern at runtime). No mathematical failure.
- **Advances:** Palomar package complete locally (build + comparator OK). ω = 6: 3^2 and 3^3 finished; 3^4 up to 5^15.
- **Quota consumed:** one session; ≈ 2.1 h of CPU (2 cores, Python, 64 min); 3 `lake build`s + 1 `lake comparator`
  (no Mathlib compilation); GitHub/zbMATH/schema API reads only; no money spent.

## Session 17 (2026-11-16): Lean CI fix, then ω = 6 resumed

First, the Lean CI on main was red because `lean.yml` was invalid YAML (details in `notes/palomar.md`).
Fixed by quoting one step name. No mathematical change to #470.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (5503 lines) with the main run
(in 3^4) plus a helper `START3=5`, both under `timeout 4800`, from 21:41 to 23:01 UTC.
- Checkpoint now 6359 lines. 3^4: every (3^4, 5^b) with b ≤ 23 is done, and the main run was inside 5^24.
  3^5: (3^5, 5^b) with b ≤ 4 is done, and the helper was inside 5^5.
- Still holds as computer evidence: no odd weird number with ω = 6 and v_3 ∈ {1, 2, 3}.
  3^4 is not finished yet: the bound on b is still being reached.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with the same two commands: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck`
   and helper `START3=5 timeout T python3 …`. The checkpoint must go into the PR.
2. Unchanged: the multiplicative interval lemma to speed up `Pstruct0`. Everything proved so far is classical.

## Daily summary (2026-11-16, session 17)

- **Approaches tried:** checked the CI of the Palomar package now on main; resumed the ω = 6 family search.
- **What failed and why:** the Lean workflow on main (8c7c6f49) failed with 0 jobs. An unquoted `": "` in a
  step name made the YAML invalid. Fixed. The Palomar preflight on that commit was already green.
- **Advances:** the CI fix; ω = 6 checkpoint 5503 → 6359 lines (3^4 up to 5^23, 3^5 up to 5^4).
- **Quota consumed:** one session; ≈ 2.7 h of CPU (2 cores, Python, 80 min); 1 `lake build` (cached);
  GitHub API reads only; no money spent.

## Session 18 (2026-11-16/17): Palomar handed over, then ω = 6 resumed

**Palomar:** main `0005a6dba7f327312141cd958a5640632dddeb7d` has both workflows green: "Lean" (run 43978396168)
and "Palomar preflight", mode full (run 43978398173). Pablo was notified on board card #106 with the full SHA and
the path `comparator.json` (repo root). Nothing was submitted to Palomar. No Lean changes this session.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (6359 lines) with the main run plus a
helper `START3=5`, both under `timeout 5000`, from 23:52 to 01:15 UTC.
- Checkpoint now 7627 lines. **3^4 is finished** (root `[(3, 4)]` recorded): together with earlier sessions,
  no odd weird number with ω = 6 and v_3 ∈ {1, 2, 3, 4} (computer evidence).
  3^5: every (3^5, 5^b) with b ≤ 10 is done; both workers were inside 5^11.
- **Inefficiency found:** after finishing 3^4, the main run entered 3^5 and duplicated the helper's subtree
  (the workers do not share progress in memory; some checkpoint lines appear twice, which is harmless).

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` (it will skip
   finished 3^5 subtrees) and helper **`START3=6`** (not 5) so the two do not overlap. The checkpoint must go
   into the PR.
2. Unchanged: the multiplicative interval lemma to speed up `Pstruct0`. Everything proved so far is classical.

## Daily summary (2026-11-17, session 18)

- **Approaches tried:** verified the CI of main for Palomar; resumed the ω = 6 family search.
- **What failed and why:** nothing broke. Part of the 3^5 work was done twice (see above).
- **Advances:** Palomar hand-over to Pablo (card #106); 3^4 finished for ω = 6; checkpoint 6359 → 7627 lines.
- **Quota consumed:** one session; ≈ 2.8 h of CPU (2 cores, Python, 83 min); GitHub API reads only; no build;
  no money spent.

## Session 19 (2026-11-17): ω = 6 continued

**Palomar:** no reply from Pablo on card #106 yet. Main has moved on to `7cd609e` (merge of #18). On that commit
"Lean" and "Palomar preflight" are both green. The Palomar files have not changed since `0005a6db…`, so the hand-over
still holds. No Lean changes this session.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (7627 lines) with the main run (in 3^5)
plus a helper `START3=6`, both under `timeout 5300`, from 02:09 to 03:37 UTC. With `START3=6` the two runs did not
overlap.
- Checkpoint now 8242 lines. 3^5: every (3^5, 5^b) with b ≤ 13 is done, and the main run was inside 5^14 (17^14).
  3^6: every (3^6, 5^b) with b ≤ 6 is done, and the helper was inside 5^7 (17^10).
- Cost per (3^a, 5^b) subtree grows with b: about 15–20 min of one core each for 3^5 at b ≈ 12–14.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with the same pair: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck`
   and helper `START3=6`. When the main run finishes 3^5, stop it and restart it with `START3=7` so it does not
   duplicate the helper. The checkpoint must go into the PR.
2. Unchanged: the multiplicative interval lemma to speed up `Pstruct0`. At the current rate the open range of v_3
   will take many sessions, so the speed-up matters more than more CPU. Everything proved so far is classical.

## Daily summary (2026-11-17, session 19)

- **Approaches tried:** resumed the ω = 6 family search with the two workers on disjoint subtrees.
- **What failed and why:** nothing failed.
- **Advances:** checkpoint 7627 → 8242 lines; 3^5 done up to 5^13, 3^6 done up to 5^6.
- **Quota consumed:** one session, ≈ 2.9 h of CPU (2 cores, Python, 88 min). Reads only, to the GitHub API and the
  board. No build, no money spent.

## Session 20 (2026-11-17): ω = 6 continued

**Palomar:** no reply from Pablo on card #106. Main is now `f2b6d3a` (merge of #19). "Lean" and "Palomar preflight"
are both green on it, and the Palomar files are unchanged, so the hand-over still holds. No Lean changes this session.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (8242 lines) with the main run (in 3^5)
plus a helper `START3=6`, both under `timeout 5100`, from 04:26 to 05:51 UTC.
- Checkpoint now 8791 lines. 3^5: every (3^5, 5^b) with b ≤ 16 is done, and the main run was inside 5^17 (17^12).
  3^6: every (3^6, 5^b) with b ≤ 11 is done, and the helper was inside 5^12 (17^4).
- Each (3^a, 5^b) subtree still costs about 15–25 min of one core. Finished roots: v_3 ∈ {1, 2, 3, 4}.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with the same pair: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` and helper
   `START3=6`. When the main run finishes 3^5, restart it with `START3=7`. The checkpoint must go into the PR.
2. The multiplicative interval lemma to speed up `Pstruct0`. CPU alone will need many more sessions.

## Daily summary (2026-11-17, session 20)

- **Approaches tried:** resumed the ω = 6 family search with the two workers on disjoint subtrees.
- **What failed and why:** nothing failed.
- **Advances:** checkpoint 8242 → 8791 lines; 3^5 done up to 5^16, 3^6 done up to 5^11.
- **Quota consumed:** one session, ≈ 2.8 h of CPU (2 cores, Python, 85 min). Reads only, to the GitHub API and the
  board. No build, no money spent.

## Session 21 (2026-11-17): ω = 6 continued

**Palomar:** no reply from Pablo on card #106. Main is now `77f6bef` (merge of #20), and both "Lean" and "Palomar
preflight" are green on it. The Palomar files are unchanged. No Lean changes this session.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (8791 lines) with the main run (in 3^5)
plus a helper `START3=6`, both under `timeout 5100`, from 06:41 to 08:06 UTC.
- Checkpoint now 9213 lines. 3^5: every (3^5, 5^b) with b ≤ 19 is done, and the main run was inside 5^20.
  3^6: every (3^6, 5^b) with b ≤ 14 is done, and the helper was inside 5^15 (17^12).
- Finished roots: v_3 ∈ {1, 2, 3, 4}. Max b done so far: 3^1 → 19, 3^2 → 24, 3^3 → 28, 3^4 → 26 (b is bounded, so
  these roots are complete).

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with the same pair: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` and helper
   `START3=6`. When the main run finishes 3^5, restart it with `START3=7`. The checkpoint must go into the PR.
2. The multiplicative interval lemma to speed up `Pstruct0`. CPU alone will need many more sessions.

## Daily summary (2026-11-17, session 21)

- **Approaches tried:** resumed the ω = 6 family search with the two workers on disjoint subtrees.
- **What failed and why:** nothing failed.
- **Advances:** checkpoint 8791 → 9213 lines; 3^5 done up to 5^19, 3^6 done up to 5^14.
- **Quota consumed:** one session, ≈ 2.8 h of CPU (2 cores, Python, 85 min). Reads only, to the GitHub API and the
  board. No build, no money spent.

## Session 22 (2026-11-17): ω = 6 continued

**Palomar:** no reply from Pablo on card #106. Main is now `9888c19` (merge of #21), and both "Lean" and "Palomar
preflight" are green on it. The Palomar files are unchanged. No Lean changes this session.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (9213 lines) with the main run (in 3^5)
plus a helper `START3=6`, both under `timeout 5340`, from 08:58 to 10:27 UTC.
- Checkpoint now 9567 lines. 3^5: every (3^5, 5^b) with b ≤ 21 is done, and the main run was inside 5^22.
  3^6: every (3^6, 5^b) with b ≤ 17 is done, and the helper was inside 5^18.
- Finished roots: v_3 ∈ {1, 2, 3, 4}. Max b done so far: 3^1 → 19, 3^2 → 24, 3^3 → 28, 3^4 → 26.
- Pace: about 2–3 values of b per root per 90-min session. Each b gets slower as it grows, so CPU alone will not
  finish 3^5 and 3^6 soon, and v_3 ≥ 7 is still untouched.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with the same pair: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` and helper
   `START3=6`. When the main run finishes 3^5, restart it with `START3=7`. The checkpoint must go into the PR.
2. The multiplicative interval lemma to speed up `Pstruct0`. Given the pace above, it is now the priority over raw CPU.

**Daily summary:**
- **Approaches tried:** only the resumable ω = 6 family search, on 2 cores.
- **What failed and why:** nothing failed.
- **Advances:** checkpoint 9213 → 9567 lines; 3^5 done up to 5^21, 3^6 done up to 5^17.
- **Quota consumed:** one session, ≈ 3 h of CPU (2 cores, Python, 89 min). Reads only, to the GitHub API and the
  board. No build, no money spent.

## Session 23 (2026-11-17): faster family search, ω = 6 continued

**Palomar:** no reply from Pablo on card #106. Main is now `f595018` (merge of #22), and both "Lean" and "Palomar
preflight" are green on it. The Palomar files are unchanged. No Lean changes this session.

**Speed-up of `scripts/odd_weird_family.py` (exact, same search):** a cProfile of ω = 5 (112 s under the profiler)
showed `isprime` at 20 s (10.5M calls, almost all on small q), the chain condition `max(map(sub, …))` at 28 s,
`divisors` + sort at 19 s and the phase-1 bitset loop at 22 s.
- `isprime`: an exact sieve of Eratosthenes below 2^24 (Miller–Rabin above that, as before).
- Chain condition: checked by hops instead of three full C passes. From index j, every divisor up to
  `S_j − 2c + 1` (found with `bisect_right`, since the divisors are sorted) passes, because S only grows. The
  next index either passes with its own S or is a genuine violation, so the condition is exactly the old one.
  S is kept incrementally with slice sums, so no prefix-sum list is built.
- Checks: ω = 4 and ω = 5 give the same node/family/q/star counts (911/560/1087/278 and
  447944/234873/104123/87788). On 20000 random prefixes the old and new `Pstruct0` agree.
  ω = 5 under the profiler: 112 s → 67 s (≈ 1.7×).
- The multiplicative interval lemma was **not** implemented. After this change the remaining cost is the
  phase-1 bitset loop (22 s) and `divisors` + sort (18 s). The lemma would only help with the second, and it
  needs a careful soundness proof for the middle gap. It is lower priority now.

**ω = 6 run (evidence only, not Lean):** resumed from `notes/data/omega6.ck` (9567 lines). The old script ran
11:14–11:34 UTC; then both workers were restarted with the faster script under `timeout 3900` (11:34–12:39 UTC).
The restart lost only the depth-3 subtree each worker was in the middle of.
- Checkpoint now 10069 lines (9567 → 9576 in the first 20 min, → 10069 in the next 65 min).
  3^5: every (3^5, 5^b) with b ≤ 24 is done (main was inside 5^25). 3^6: every (3^6, 5^b) with b ≤ 21 is done
  (helper was inside 5^22).
- Finished roots: v_3 ∈ {1, 2, 3, 4}. Max b on finished roots: 3^1 → 19, 3^2 → 24, 3^3 → 28, 3^4 → 26.
  So 3^5 should be close to finishing (a few more b).

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):**
1. Resume with the same pair: main `timeout T python3 scripts/odd_weird_family.py 6 notes/data/omega6.ck` and helper
   `START3=6`. When the main run finishes 3^5 (record `([(3, 5)], …)`), restart it with `START3=7`. The checkpoint
   must go into the PR.
2. More speed: the phase-1 bitset loop and `divisors` + sort are what is left. Possible approach: carry the low
   bitset of SS(div(prefix)) down the DFS. Below C the subset sums of the proper divisors equal those of all the
   divisors once M ≥ C, so each child adds only its new divisors below C.

**Daily summary:**
- **Approaches tried:** profiling and two exact speed-ups of the family search; the resumable ω = 6 search on 2 cores.
- **What failed and why:** nothing failed. A first profile with `nice -n 19` got no CPU and was killed by its
  `timeout` before printing (rerun with `timeout -s INT`, which lets cProfile print).
- **Advances:** ≈ 1.7× faster search with identical counts; checkpoint 9567 → 10069 lines; 3^5 up to 5^24, 3^6 up to 5^21.
- **Quota consumed:** one session, ≈ 3 h of CPU (2 cores, Python, ~85 min, plus ~8 min of profiling/tests).
  Reads only, to the GitHub API and the board. No build, no money spent.

## Session 24 (2026-11-17/18): ω = 6 continued (no code or Lean changes)

**Palomar:** no reply on card #106. Main is `e7eaa49b`, and both "Lean" and "Palomar preflight" are green on it.

**Done:** resumed the pair (main + helper `START3=6`, both under `timeout 5100`, 23:01–00:26 UTC).
Checkpoint `notes/data/omega6.ck` 10069 → 10512 lines. 3^5 done for 5^b with b ≤ 27 (now inside b = 28);
3^6 done for b ≤ 24 (now inside b = 25). Finished roots: v_3 ∈ {1,2,3,4}. Still evidence only, not Lean.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):** unchanged from session 23: (1) resume the same pair; when the main run records
`([(3, 5)], …)`, restart it with `START3=7`; the checkpoint must go into the PR. (2) Carry the low bitset down
the DFS for speed (at ~3 b per root per session, CPU alone needs many more sessions).

**Daily summary:**
- **Approaches tried:** only the resumable ω = 6 search on 2 cores.
- **What failed and why:** nothing.
- **Advances:** checkpoint +443 lines; 3^5 up to 5^27, 3^6 up to 5^24.
- **Quota consumed:** one session, ≈ 2.8 h of CPU (2 cores × ~85 min, Python). Reads only (GitHub API, board).
  No build, no money spent.

## Session 25 (2026-11-18): ω = 6 continued (no code or Lean changes)

**Done:** resumed the pair (main + helper `START3=6`, both under `timeout 5300`, 01:16–02:44 UTC).
Checkpoint `notes/data/omega6.ck` 10512 → 10956 lines. 3^5 done for 5^b with b ≤ 29 (now inside b = 30);
3^6 done for b ≤ 28 (now inside b = 29). Finished roots: v_3 ∈ {1,2,3,4}. Still evidence only, not Lean.
Palomar: no reply on card #106; main `1314c236` has "Lean" and "Palomar preflight" green.

**Next step (in order; history — for the ω = 6 search see `notes/omega6-job.md`):** unchanged: (1) resume the same pair; when the main run records `([(3, 5)], …)`,
restart it with `START3=7`; the checkpoint must go into the PR. (2) Carry the low bitset down the DFS for speed.

**Daily summary:**
- **Approaches tried:** only the resumable ω = 6 search on 2 cores.
- **What failed and why:** nothing.
- **Advances:** checkpoint +444 lines; 3^5 up to 5^29, 3^6 up to 5^28.
- **Quota consumed:** one session, ≈ 2.9 h of CPU (2 cores × ~88 min, Python). Reads only (GitHub API, board).
  No build, no money spent.

## Session 26 (2026-11-18): ω = 6 continued (no code or Lean changes)

- Palomar: no reply on card #106. On main `10e5fdb4`, both "Lean" and "Palomar preflight" are green.
- ω = 6 (evidence only, not Lean): checkpoint `notes/data/omega6.ck` went from 10956 to 12497 lines (11689 after removing duplicates).
  **3^5 is finished**, so the roots v_3 ∈ {1,…,5} are done. For 3^6 the whole 5-branch is done (5^b, b ≤ 31),
  and the 7-branch is done for 7^c with c ≤ 6. For 3^7, 5^b is done for b ≤ 6.
- Trap: after the main run finished 3^5 it moved into 3^6 and duplicated the helper. I killed it and restarted it
  with `START3=7`.
- **Checkpoint format (review of this PR).** `notes/data/omega6.ck` is written by `scripts/odd_weird_family.py 6 CKFILE`
  (function `search`). Each line is `repr((f, un, ud, j, q0))` of a subtree of depth ≤ 3 that the search decided True
  (no odd weird number in it): `f` = prefix [(prime, exponent)], `un/ud` = the reduced upper bound on σ(n)/n used for
  the rest, `j` = primes still to place, `q0` = smallest allowed next prime. The loader reads it into a set and skips
  those subtrees. The same prefix `f` appears with two different `un/ud` on purpose: `search1` calls each prefix twice,
  once with the region bound q/(q−1) (“exponent ≥ e”) and once with the exact ratio σ(q^e)/q^e. These are different
  subproblems, not contradictory results. **Duplicates:** 811 lines were exact repeats, written when two workers
  (main run + `START3` helper) finished the same subtree concurrently (the overlap trap noted in sessions 18 and 26).
  They were removed in this session (12500 → 11689 lines, same set of keys, every line parses with `ast.literal_eval`).
  Order is first occurrence; the loader does not depend on order.
- **Reliability.** This is evidence only, not a proof: no Lean check. The checkpoint only skips work; the claim
  “no odd weird number with ω = 6” needs a single run without `START3` to finish with `6 True` against this file.
  Sound only as far as the script is (ω = 4 agrees with Lean; ω = 5 agrees with Liddy–Riedl).
- Next step: run helper `START3=6` and a second run with `START3=7`, both under `timeout`. When one of them
  finishes its root, restart it with `START3=8`. The faster path is to carry the low bitset down the DFS.

## Session 27 (2026-11-18): ω = 6 continued (no code or Lean changes)

- Palomar: no reply on card #106. On main `81722651c2f5e16b53c2e6197e4a6bc56a60ab27`, both "Lean" and "Palomar preflight" are green.
- ω = 6 (evidence only, not Lean): checkpoint `notes/data/omega6.ck` went from 11689 to 13096 lines (after dedupe).
  **3^6 is finished** (key `([(3, 6)], 1093, 729, 5, 5)` recorded), so the roots v_3 ∈ {1,…,6} are done.
  For 3^7, the 5-branch is done for 5^b with b ≤ 15. For 3^8, it is done for b ≤ 2.
- Trap repeated: the `START3=6` run finished its root at ~06:35 and moved into 3^7, overlapping the `START3=7` run
  for ~15 min. That produced 184 duplicate lines, which I removed (first-occurrence order, same key set). I then stopped
  that run and restarted it with `START3=8`. Fix worth making: an env var `STOP3` so that a helper stops after its root.
- Next step: run `START3=7` and `START3=8`, both under `timeout`. When one of them finishes its root, restart it with `START3=9`.
  Faster path: carry the low bitset down the DFS.

**Daily summary:**
- **Approaches tried:** only the resumable ω = 6 search on 2 cores.
- **What failed and why:** nothing mathematical. Workers overlapped once (see trap).
- **Advances:** the 3^6 root is closed; 3^7 is up to 5^15; 3^8 is up to 5^2.
- **Quota consumed:** one session, ≈ 3 h of CPU (2 cores × ~90 min, Python). Reads only (GitHub API, board).
  No build, no money spent.

## Session 28 (2026-11-18): ω = 6 continued, `STOP3` added (no Lean changes)

- `scripts/odd_weird_family.py`: new optional env var `STOP3=E`. A worker stops (exit 0, root never recorded) once
  the root exponent 3^E is finished, so helpers no longer drift into the next root. Search logic unchanged; ω = 4
  still gives 911 nodes and True. Test: `STOP3=1` on ω = 4 stops after 3^1 as expected.
- ω = 6 (evidence only, not Lean): ran `START3=7 STOP3=7` and `START3=8 STOP3=8` for ~88 min each.
  Checkpoint `notes/data/omega6.ck` 13096 → 13633 lines, **0 duplicates** (thanks to STOP3).
  3^7: 5-branch done for 5^b with b ≤ 20. 3^8: done for b ≤ 4. Finished roots still v_3 ∈ {1,…,6}.
- Next step: resume with `START3=7 STOP3=7` and `START3=8 STOP3=8` under `timeout`. When one exits with
  "STOP3 reached", start `START3=9 STOP3=9`. Speed-up still pending: carry the low bitset down the DFS.

**Daily summary:**
- **Approaches tried:** resumable ω = 6 search on 2 cores, plus a small tooling fix (STOP3).
- **What failed and why:** nothing.
- **Advances:** 3^7 from 5^15 to 5^20; 3^8 from 5^2 to 5^4.
- **Quota consumed:** ≈ 3 h CPU (2 cores × 88 min, Python). Board read only. No build, no money spent.

## Session 29 (2026-11-18): ω = 6 continued (no code or Lean changes)

- Palomar: card #106 is still open with no reply. The Palomar files are unchanged.
- ω = 6 (evidence only, not Lean): ran `START3=7 STOP3=7` and `START3=8 STOP3=8` under `timeout 5300` (~88 min each).
  Checkpoint `notes/data/omega6.ck` 13633 → 14425 lines, **0 duplicates**. 3^7: 5^b done for b ≤ 25.
  3^8: 5^b done for b ≤ 10. Finished roots are still v_3 ∈ {1,…,6}. Neither worker reached "STOP3".
- Next step: as in session 28 (resume both workers; start `START3=9 STOP3=9` when one prints "STOP3 reached").
  Speed-up still pending: carry the low bitset down the DFS.

**Daily summary:**
- **Approaches tried:** resumable ω = 6 search on 2 cores.
- **What failed and why:** nothing.
- **Advances:** 3^7 from 5^20 to 5^25; 3^8 from 5^4 to 5^10.
- **Quota consumed:** ≈ 3 h CPU (2 cores × 88 min, Python). Board read only. No build, no money spent.

## Session 31 (2026-11-18/19): C/GMP port of the family search; ω = 6 continued with it (no Lean changes)

Task from Pablo (mail "Erdos"): port `odd_weird_family.py` to C/GMP with the same checkpoint, validate on ω = 4/5,
continue ω = 6 with it, optionally carry the bitset down the DFS, and estimate how many roots 3^E are left.
(Session 30 had done a port, but it never reached the repo; this one was written again from scratch.)

- **New `scripts/odd_weird_family.c`** (build: `sh scripts/build-odd-weird-family.sh /tmp/owf`, i.e.
  `gcc -O2 -o /tmp/owf scripts/odd_weird_family.c -lgmp`; the binary is not committed). It is a line-by-line port:
  same node order, counters, failure list, START3/STOP3, and the same checkpoint keys (Python repr), so both
  versions share `notes/data/omega6.ck`. Hot spot (sorted divisors + `Pstruct0`) runs in `unsigned __int128`
  when σ < 2^126, in fixed 256-bit integers when σ < 2^254 (primes < 2^64), and in mpz otherwise; the bitset
  shift-or only touches words that can change (exact: bits above T+d are zero, bits ≥ c are set afterwards).
  The divisor list of (q, e) is (q, e−1)'s list merged with base·q^e (incremental).
- **Validation:** ω = 4 identical counters (911 nodes). ω = 5 identical counters
  (447944 / 234873 / 104123 / 87788) and a **byte-identical checkpoint** with Python, on all three paths
  (auto, `PSLOW=1` = mpz only, `PSLOW=2` = w256). Cross-resume Python→C and C→Python (cut after 12 s / 6 s)
  finish True with the same key set as a full run. ω = 6 (3^8 slice, 1.5M nodes, 590k families): auto and
  mpz-only give identical counters and checkpoint; in a 90 s run, Python's new keys are an exact prefix of C's.
  **Reproducible check (mandatory after any change to either version):** `sh scripts/validate-owf.sh` builds the C
  binary in a temp dir and, for K = 4 and 5, compares Python vs C (auto, `PSLOW=1`, `PSLOW=2`) result line,
  counters, failure list and checkpoint bytes, then does both cross-resumes (timeout-cut run finished by the other
  version, same key set as a full run). Exits non-zero on any mismatch. Last run: `ALL OK` in 1 min 46 s.
- **Speed:** ω = 5 in 5.2 s CPU vs 36 s Python (≈ 7×). In ω = 6 / 3^8 (σ often > 2^126) the w256 path took a
  500k-node slice from 12.2 s to 7.6 s CPU; overall ≈ 4–5× Python there.
- **Bitset carried down the DFS (optional): not done.** Session 30 measured only ≈ 8 % for it, and the sorted
  merge would have to be redone and revalidated; the 256-bit path was the better use of the time.
- **ω = 6 (evidence only):** C workers `START3=7 STOP3=7` (→ **3^7 finished**), then `START3=8 STOP3=8` and
  `START3=9 STOP3=9`. Finished roots: v_3 ∈ {1,…,7}. See progreso for the 5^b reached.
- **Estimate of the remaining roots.** The top-level loop over v_3 = E stops at the first E whose *region*
  subtree (`search([(3,E)], …, un/ud = 3/2, j = 5, q0 = 5)`) is True. `ROOTTEST=E` runs just that call.
  Calibration on ω = 5: False for E ≤ 22 in ≤ 4k nodes, True at 23 (18k nodes), exactly where the real run closes.
  ω = 6: **False (rigorous, deterministic) for E = 8, 12, 16, 20, 25, 30, 35, 36, 37, 38, 40** (≤ 1.5M nodes,
  ≤ 2 min each); E = 45 and 50 are still running after 2.2M nodes / 4 min without failing (inconclusive).
  So the loop goes past E = 40 unless one of the untested E ≤ 39 is True (on ω = 5 the pattern was monotone).
  Estimate (rough): what is established is only a **lower bound**: the loop does not close at E = 40 (rigorous),
  so **at least ≈ 33 roots remain after 3^7** (unless an untested E ≤ 39 closes, which the monotone ω = 5 pattern
  makes unlikely). There is **no measured upper bound**: E = 45 and 50 are unresolved, and E ≈ 41–50 (≈ 33–42 roots)
  is an extrapolation, not a measurement; the closing exponent could be higher. Per root the C version needs very
  roughly 2–3 core-hours (3^8/3^9 advance ≈ 8–9 values of b per 35 min per worker; b goes to ≈ 26–31 and later
  b are heavier; large E not measured), so the order of magnitude is **≈ 100 core-hours, possibly more**. The first
  thing to tighten it is to let `ROOTTEST=45` / `ROOTTEST=50` finish.
- **Checkpoint format change:** `omega6.ck` grew past 1 MB (17599 lines, 0 duplicates; 3^8 done for 5^b with b ≤ 25,
  3^9 for b ≤ 18 at the stop), so the repo now stores **`notes/data/omega6.ck.gz`** (gzip -9) and ignores the plain
  file. Before running: `gunzip -kf notes/data/omega6.ck.gz`; after: `gzip -9 -c notes/data/omega6.ck > notes/data/omega6.ck.gz`.
  The plain file is deleted from the repo in this change (`git rm notes/data/omega6.ck`, done in follow-up 2; the
  earlier `git rm --cached` did not survive into the PR), so only the `.gz` is tracked.
  **Integrity check of the `.gz` (done on 2026-11-19):** `gzip -t` OK; it decompresses to 17599 lines with 0
  duplicate lines; every one of the 14425 lines of the previously tracked `omega6.ck` is present, plus 3174 new
  lines (keys from 3^7 to its end and from 3^8 / 3^9). Commands: `zcat … | sort | uniq -d | wc -l` → 0;
  `comm -23 old new` → 0; `comm -13 old new` → 3174.

### Session 31 follow-up 2 (review, 2026-11-19)

- **Single canonical checkpoint:** `notes/data/omega6.ck` is now deleted in the diff (`git rm`); only
  `notes/data/omega6.ck.gz` is tracked. The old plain file stays in git history (commit 5598d477).
- **Verifiable evidence:** new plain-text `notes/data/omega6-evidence.txt` with the sha256 of the `.gz` and of its
  decompressed content, the line count (17599), 0 duplicates, the proof that the previous checkpoint (14425 lines,
  sha256 given) is an exact byte prefix of the new one (+3174 lines: 768 in 3^7, 1105 in 3^8, 1301 in 3^9), the
  backup procedure, and the real output of `sh scripts/validate-owf.sh` (`ALL OK`, exit 0) together with the
  sha256 of the validated `.py`, `.c` and script.
- **Backup:** the checkpoint is append-only. The backup before a run is the committed file plus a session-local
  copy. The prefix check above shows that no line was lost when session 31 resumed ω = 6 with C.
- **ROOTTEST (C, one core each, region subtree of root 3^E):**
  - E = 45: **False** after 7,066,159 nodes (789 s). The loop does not close at 45 (rigorous for this algorithm).
  - E = 50: no failure after 20.6M nodes (80 min, at 5^8); stopped at 02:38 UTC for lack of time, inconclusive.
  - E = 60: visits **exactly the same nodes** as E = 50: all 83 progress lines (every 200k nodes, up to 16.6M nodes)
    have identical node and family counts and prefixes. Stopped at 16.6M nodes. E = 45 diverges from E = 50 at 2.8M nodes.
  - Observation (not proved): from some E on, the region subtree no longer depends on E. So either it is True for
    all large E (the loop closes at the first such E, plausibly between 46 and 50), or it is False for all of them,
    and then the top-level loop over v_3 never closes and the search does not terminate for ω = 6.
- **Estimate of the remaining roots, with its margin:**
  - Lower bound: the loop does not close at any tested E ≤ 45, so it runs over 3^8 … 3^46 at least, i.e.
    **≥ 39 roots after 3^7**. This is rigorous for the tested E; an untested E in 41–44 could still close, but the
    monotone ω = 5 pattern makes that unlikely.
  - Upper bound: **not available**. If E = 50 turns out True, the loop closes at some E ≤ 50, so there are **39–43
    roots** (central ≈ 41). If E = 50 is False, the same-tree observation suggests that no larger E closes either, and
    then the number of roots is unbounded (the method would need a different stopping argument).
  - Cost: the region subtree alone of a large root takes > 70 min of one C core. With the earlier 2–3 core-hours per
    root, that gives **≥ ≈ 80–120 C core-hours** if the loop closes by E = 50, and no bound otherwise.
- **Next step for the estimate:** let `ROOTTEST=50` finish (several core-hours, under `timeout`, across sessions if
  needed; it has no checkpoint of its own). Its answer decides between "39–43 roots" and "the loop does not terminate".

### Session 32 (2026-11-19): 3^8 finished; ROOTTEST=50 made resumable (no code or Lean changes)

- C binary built from `scripts/odd_weird_family.c` with sha256 b0841f9c… (the version that `validate-owf.sh`
  validated), so no re-validation was needed.
- **3^8 finished** (`START3=8 STOP3=8`, about 36 min, 19.96M nodes, `nfail 0`). Roots v_3 ∈ {1..8} are done.
  Then `START3=9 STOP3=9` ran until the end of the session.
- **ROOTTEST is now resumable:** given a CKFILE, `ROOTTEST=E /tmp/owf 6 CKFILE` records the True subtrees at depth
  1–3. Their keys (prefix `[(3,E), …]`, ratio 3/2 at depth 1) are exactly the keys that the main search builds for
  the region subtree of root 3^E. So they are sound facts, and the main search could reuse them. They are kept
  apart in `notes/data/roottest50.ck.gz` so that the ω = 6 evidence stays separate. Merging them into
  `omega6.ck` later is valid. Nothing is recorded at depth 0 under ROOTTEST: it calls `search` with L = 1, and a
  True result at L = 1 is the region answer for 3^50, which is a valid fact.
- ROOTTEST=50 ran 5200 s this session (22.4M nodes, no failure) and reached `[(3,50),(5,9),(17,8),…]`; it is still
  inconclusive. Its checkpoint `roottest50.ck.gz` has 569 lines (0 duplicates), so the next session resumes it
  instead of starting from scratch (session 31 lost 80 min of the same work).
- 3^9 (about 28 min this session): depth-2 subtrees done for 5^b with b ≤ 22 (it was b ≤ 18).
- Checkpoint `omega6.ck.gz`: 17599 → 18825 lines, 0 duplicates, and the old file is an exact byte prefix. Every line
  is complete (the workers were killed by PID; the file is flushed after each line).
- Lost: one core sat idle for about 22 min after 3^8 finished (around 03:44) until I noticed at 04:06. Check more
  often than every 25 min, or chain `START3=E+1` automatically.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** (1) keep going with ROOTTEST=50 (resumes) on one core and `START3=9 STOP3=9` on the other. When 3^9
  finishes, start 10. (2) If ROOTTEST=50 turns out False, stop the ω = 6 loop: it does not terminate by this
  method (see session 31 follow-up 2).

### Session 33 (2026-11-19, 05:25–06:55 UTC): 3^9 finished; ROOTTEST=50 continued (no code or Lean changes)

- C binary from `scripts/odd_weird_family.c` with sha256 b0841f9c… (validated version), so no re-validation.
- **3^9 finished** (`START3=9 STOP3=9`, ~40 min this session, 19.35M nodes, `nfail 0`). Roots v_3 ∈ {1..9} are done.
  Then `START3=10 STOP3=10` ran ~50 min: depth-2 subtrees done for 5^b with b ≤ 15 (the log reached 5^16).
- ROOTTEST=50 (resumed from its checkpoint) ran 90 min, about 9.6M more nodes with no failure, and reached
  `[(3,50),(5,11),(17,14),…]`. Still inconclusive. Its checkpoint grew from 569 to 723 lines.
- Checkpoints: `omega6.ck.gz` 18825 → 20893 lines; `roottest50.ck.gz` 569 → 723 lines. 0 duplicates in both, each old
  file is an exact byte prefix of the new one, and both end in a newline.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` (it picks up from its checkpoint) and `START3=10 STOP3=10`. When 3^10 finishes, start 11.
  ROOTTEST=50 advances only about 1 b of 5 per 90 min, so it may need several sessions. Consider giving it both cores.

### Session 34 (2026-11-19, 07:45–09:15 UTC): 3^10 and ROOTTEST=50 continued (no code or Lean changes)

- C binary from `scripts/odd_weird_family.c` with sha256 b0841f9c… (validated version), so no re-validation.
- `START3=10 STOP3=10`, 90 min, ~31.6M nodes, no failure: depth-2 subtrees of 3^10 now done for 5^b with b ≤ 25
  (log reached 5^26). 3^10 is not finished yet. Roots v_3 ∈ {1..9} remain the finished ones.
- ROOTTEST=50 (resumed), 90 min, ~8.2M nodes, no failure: depth-2 subtrees done for 5^b with b ≤ 12 (now at 5^13, 19^7).
  Still inconclusive.
- Checkpoints: `omega6.ck.gz` 20893 → 21595 lines; `roottest50.ck.gz` 723 → 884 lines. 0 duplicates in both, each
  old file is an exact byte prefix of the new one, and both end in a newline.
  sha256 (decompressed): omega6 2c523c15…, roottest50 57663962….
- Failed: nothing. Pace is the limit (3^10: ~10 b of 5 per 90 min; ROOTTEST=50: ~2 b per 90 min).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume both runs exactly as before (`ROOTTEST=50` on rt50.ck; `START3=10 STOP3=10` on omega6.ck; when 3^10
  prints "STOP3 reached", start 11). Speed work (profile w256 path; bitset carry) is still the way to shorten this.

### Session 35 (2026-11-19, 10:03–11:36 UTC): 3^10 finished; 3^11 and ROOTTEST=50 continued (no code or Lean changes)

- C binary from `scripts/odd_weird_family.c` with sha256 b0841f9c… (validated version), so no re-validation.
- **3^10 finished** (`START3=10 STOP3=10`, 12.78M nodes in this run, `nfail 0`, "STOP3 reached" at ~10:52).
  Roots v_3 ∈ {1..10} are done. Then `START3=11 STOP3=11` ran ~43 min (~35M nodes, no failure): depth-2 subtrees
  of 3^11 done for 5^b with b ≤ 12 (the log reached 5^13).
- ROOTTEST=50 (resumed), 93 min, ~7.2M nodes, no failure: depth-2 subtrees done for 5^b with b ≤ 14 (now at 5^15, 17^12).
  Still inconclusive.
- Checkpoints: `omega6.ck.gz` 21595 → 23378 lines; `roottest50.ck.gz` 884 → 1029 lines. 0 duplicates in both, each old
  file is an exact byte prefix of the new one, and both end in a newline.
  sha256 (decompressed): omega6 b80c5ce3…, roottest50 28fa1943….
- Failed: nothing. Pace is still the limit.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` on rt50.ck and `START3=11 STOP3=11` on omega6.ck; when 3^11 finishes, start 12.

### Session 36 (2026-11-19, 12:26–13:58 UTC): 3^11 and ROOTTEST=50 continued (no code or Lean changes)

- C binary from `scripts/odd_weird_family.c` with sha256 b0841f9c… (validated version), so no re-validation (ω = 4
  build smoke test: 911 nodes, True).
- `START3=11 STOP3=11`, 90 min, ~32.6M nodes, no failure: depth-2 subtrees of 3^11 done for 5^b with b ≤ 22 (the log
  reached 5^23). 3^11 is not finished. Roots v_3 ∈ {1..10} are still the finished ones.
- ROOTTEST=50 (resumed), 90 min, ~5.4M nodes, no failure: depth-2 subtrees done for 5^b with b ≤ 16 (now at 5^17).
  Still inconclusive. One stretch of ~15 min without progress lines (slow node, process was running).
- Checkpoints: `omega6.ck.gz` 23378 → 24074 lines; `roottest50.ck.gz` 1029 → 1168 lines. 0 duplicates in both, each old
  file is an exact byte prefix of the new one, and both end in a newline. Snapshots were taken with `head -n N` of the
  live file, so they never include a half-written line.
  sha256 (decompressed): omega6 5b6a59eb…, roottest50 6dc69e1a….
- Failed: nothing. Pace is still the limit.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` on rt50.ck and `START3=11 STOP3=11` on omega6.ck; when 3^11 finishes, start 12.

### Session 37 (2026-11-19, 14:46–16:16 UTC): 3^11 and ROOTTEST=50 continued (no code or Lean changes)

- C binary from `scripts/odd_weird_family.c` with sha256 b0841f9c… (validated version), so no re-validation (ω = 4
  build smoke test: 911 nodes, True). Board empty (no reply from Pablo); Palomar files unchanged.
- `START3=11 STOP3=11`, 89 min, ~23M nodes, no failure: depth-2 subtrees of 3^11 done for 5^b with b ≤ 29 (the log
  reached 5^30). 3^11 is not finished. Roots v_3 ∈ {1..10} are still the finished ones.
- ROOTTEST=50 (resumed), 89 min, ~5.8M nodes, no failure: depth-2 subtrees done for 5^b with b ≤ 17 (now at 5^18,
  17^11). Still inconclusive.
- Checkpoints: `omega6.ck.gz` 24074 → 24613 lines; `roottest50.ck.gz` 1168 → 1251 lines. 0 duplicates in both, each old
  file is an exact byte prefix of the new one, both end in a newline (snapshots with `head -n N`).
  sha256 (decompressed): omega6 05d3cf63…, roottest50 0d3792b7….
- Failed: nothing. Pace is still the limit (3^11 is a slow root: ~3 sessions so far).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` on rt50.ck and `START3=11 STOP3=11` on omega6.ck; when 3^11 finishes, start 12.

### Session 38 (2026-11-19/20, 23:00–00:38 UTC): 3^11 finished, 3^12 started, ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- **3^11 finished** (`STOP3 reached`, 11.35M nodes in this run, nfail 0), so the roots v_3 ∈ {1..11} are done. About 10 idle
  core-minutes were lost before I saw it. `START3=12 STOP3=12` then ran for 37 min (~35M nodes, no failure). The log reached
  5^13, so subtrees are done for b ≤ 12 according to the log.
- ROOTTEST=50 (resumed), 98 min, ~4.4M nodes, no failure. The log reached (5,19),(17,13), so 5^b is done for b ≤ 18. Still
  inconclusive.
- Checkpoints: `omega6.ck.gz` 24613 → 26318 lines; `roottest50.ck.gz` 1251 → 1329 lines. 0 duplicates, the old files are exact
  byte prefixes, and snapshots were taken with `head -n N`. sha256 (decompressed): omega6 a29c302f…, roottest50 9bb3cfe2….
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=12 STOP3=12`, and check every 10 min so that 3^13 starts as soon as 3^12 finishes.

### Session 39 (2026-11-20, 01:25–02:51 UTC): 3^12 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=12 STOP3=12`, 85 min, ~30M nodes, no failure. The log reached (5,22), so 5^b is done for b ≤ 21. 3^12 is not finished,
  so the finished roots are still v_3 ∈ {1..11}.
- ROOTTEST=50 (resumed), 85 min, ~3.8M nodes, no failure. The log reached (5,20),(17,12), so 5^b is done for b ≤ 19. Still
  inconclusive.
- Checkpoints: `omega6.ck.gz` 26318 → 26956 lines; `roottest50.ck.gz` 1329 → 1403 lines. 0 duplicates, the old files are exact
  byte prefixes, and the final file ends with a newline. sha256 (decompressed): omega6 5a8401cd…, roottest50 197314ac….
- Failed: nothing. Pace is the only limit: ~10 b per session on 3^12, ~1 b per session on ROOTTEST=50.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=12 STOP3=12`, and check every 10 min so that 3^13 starts as soon as 3^12 finishes.

### Session 40 (2026-11-20, 03:40–05:13 UTC): 3^12 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=12 STOP3=12`, 92 min, ~24M nodes, no failure. The log reached (5,28),(17,13), so 5^b is done for b ≤ 27. 3^12 is not
  finished, so the finished roots are still v_3 ∈ {1..11}.
- ROOTTEST=50 (resumed), 92 min, ~4.0M nodes, no failure. The log reached (5,21),(17,13), so 5^b is done for b ≤ 20. Still
  inconclusive.
- Checkpoints: `omega6.ck.gz` 26956 → 27393 lines; `roottest50.ck.gz` 1403 → 1478 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 790714ae…, roottest50 7c041605….
- Failed: nothing. Pace is the only limit (~6 b per session on 3^12 at high b, ~1 b per session on ROOTTEST=50).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=12 STOP3=12`, check every 10 min, start `START3=13 STOP3=13` when 3^12 finishes.

### Session 41 (2026-11-20, 05:58–07:28 UTC): 3^12 finished, 3^13 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- **3^12 finished** at 06:18 (`STOP3 reached: 3^12 done`, n 5449571 in that run, nfail 0), so the finished roots are v_3 ∈ {1..12}.
- `START3=13 STOP3=13` from 06:18, 69 min, no failure. The log reached (5,16), so 5^b is done for b ≤ 15.
- ROOTTEST=50 (resumed), 89 min, ~2.8M nodes, no failure. The log reached (5,22),(17,7), so 5^b is done for b ≤ 21. Still
  inconclusive.
- Checkpoints: `omega6.ck.gz` 27393 → 29220 lines; `roottest50.ck.gz` 1478 → 1548 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 bdb5cc56…, roottest50 c21d72eb….
- Failed: nothing. Pace is the only limit (~16 b per session on a fresh root, ~1 b per session on ROOTTEST=50).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=13 STOP3=13`; check every 10 min and start `START3=14 STOP3=14` when 3^13 finishes.

### Session 42 (2026-11-20, 08:15–09:45 UTC): 3^13 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=13 STOP3=13`, 89 min, ~25.6M progress count, no failure. The log reached (5,23), so 5^b is done for b ≤ 22. 3^13 not
  finished; finished roots still v_3 ∈ {1..12}.
- ROOTTEST=50 (resumed), 89 min, ~2.0M nodes, no failure. The log is still at (5,22) (now (17,15)). Still inconclusive.
- Checkpoints: `omega6.ck.gz` 29220 → 29762 lines; `roottest50.ck.gz` 1548 → 1555 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 8bb6dcbc…, roottest50 0087d5ee….
- Failed: nothing. ROOTTEST=50 is now very slow inside 5^22 (7 keys in a session).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume both runs as before; start `START3=14 STOP3=14` when 3^13 finishes.

### Session 43 (2026-11-20, 10:33–12:01 UTC): 3^13 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=13 STOP3=13`, 88 min, ~19.6M progress count, no failure. The log reached (5,27), so 5^b is done for b ≤ 26. 3^13 not
  finished; finished roots still v_3 ∈ {1..12}.
- ROOTTEST=50 (resumed), 88 min, ~3.4M nodes, no failure. **5^22 finished** (~11:10); the log reached (5,23),(17,11). Still
  inconclusive.
- Checkpoints: `omega6.ck.gz` 29762 → 30087 lines; `roottest50.ck.gz` 1555 → 1628 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 17302a67…, roottest50 876cdb13….
- Failed: nothing. Pace only (~4 b per session on 3^13 at high b, ~1 b per session on ROOTTEST=50).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume both runs as before; start `START3=14 STOP3=14` when 3^13 finishes.

### Session 44 (2026-11-20/21, 23:00–00:30 UTC): 3^13 finished, 3^14 started, ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=13 STOP3=13`: **3^13 finished** at ~23:30 ("STOP3 reached", n = 6231060 in this run, nfail 0), so finished roots are
  now v_3 ∈ {1..13}. Then `START3=14 STOP3=14` for ~59 min, no failure; the log reached (5,14), so 5^b is done for b ≤ 13.
- ROOTTEST=50 (resumed), 89 min, ~1.2M nodes, no failure. The log is at (5,23),(17,14). Still inconclusive.
- Checkpoints: `omega6.ck.gz` 30087 → 31891 lines; `roottest50.ck.gz` 1628 → 1632 lines. 0 duplicates, the old files are exact
  byte prefixes. sha256 (decompressed): omega6 c0196a5e…, roottest50 4bfb1805….
- Failed: nothing. Pace only (ROOTTEST=50 inside 5^23 is very slow: 4 keys this session).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=14 STOP3=14`; start `START3=15 STOP3=15` when 3^14 finishes.

### Session 45 (2026-11-21, 01:19–02:50 UTC): 3^14 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=14 STOP3=14`, 90 min, ~24M progress count, no failure. The log reached (5,20), so 5^b is done for b ≤ 19. 3^14 not
  finished; finished roots still v_3 ∈ {1..13}.
- ROOTTEST=50 (resumed), 90 min, ~3.6M nodes, no failure. **5^23 finished** (~02:05); the log reached (5,24),(17,12). Still
  inconclusive.
- Checkpoints: `omega6.ck.gz` 31891 → 32342 lines; `roottest50.ck.gz` 1632 → 1706 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 d1a69736…, roottest50 1c6cdcd3….
- Failed: nothing. Pace only. Watch the size: `omega6.ck.gz` is now 649 KB (+~8 KB/session); split it before 1 MB.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=14 STOP3=14`; start `START3=15 STOP3=15` when 3^14 finishes.

### Session 46 (2026-11-21, 03:36–05:08 UTC): 3^14 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=14 STOP3=14`, 91 min, ~19.6M progress count, no failure. The log reached (5,25),(17,15), so 5^b is done for b ≤ 24.
  3^14 not finished; finished roots still v_3 ∈ {1..13}.
- ROOTTEST=50 (resumed), 91 min, ~1.2M nodes, no failure; the log is still inside (5,24) (reached (17,15)). Still inconclusive;
  5^24 is very slow (3 new keys), like 5^22 and 5^23 were.
- Checkpoints: `omega6.ck.gz` 32342 → 32714 lines; `roottest50.ck.gz` 1706 → 1709 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 f77e4507…, roottest50 59eb1ec3….
- Failed: nothing. Pace only. `omega6.ck.gz` is now 645 KiB (660 KB); split it before 1 MB.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `ROOTTEST=50` and `START3=14 STOP3=14`; start `START3=15 STOP3=15` when 3^14 finishes.

### Session 47 (2026-11-21, 05:55–07:24 UTC): 3^14 and ROOTTEST=50 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=14 STOP3=14`, 88 min, ~17.2M progress count, no failure. The log reached (5,29), so 5^b is done for b ≤ 28.
  3^14 not finished; finished roots still v_3 ∈ {1..13}.
- ROOTTEST=50 (resumed), 88 min, ~0.8M nodes, no failure; still inside (5,24) (log at (17,16)). Still inconclusive;
  only 1 new key, so 5^24 is the slowest slice so far.
- Checkpoints: `omega6.ck.gz` 32714 → 33015 lines; `roottest50.ck.gz` 1709 → 1710 lines. 0 duplicates, the old files are exact
  byte prefixes, and both end with a newline. sha256 (decompressed): omega6 2794de1a…, roottest50 b2be0063….
- Failed: nothing. Only slow progress. `omega6.ck.gz` is now 669 KB; split it before it reaches 1 MB.
- Assessment: ROOTTEST=50 has stalled in 5^24 (≈ 4 keys in 3 sessions). With one core it may take many more sessions to finish.
  Consider giving both cores to 3^14/3^15, or profiling ROOTTEST in 5^24, before spending more CPU on it.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `START3=14 STOP3=14` (b ≥ 29 left) and `ROOTTEST=50`; start `START3=15 STOP3=15` when 3^14 finishes.

### Session 48 (2026-11-21, 08:09–09:40 UTC): 3^14 finished; 3^15 and 3^16 started (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- **Decision:** ROOTTEST=50 was NOT resumed. It had stalled in 5^24 (≈ 4 keys in 3 sessions), so its core went to roots that
  make real progress. Its checkpoint `roottest50.ck.gz` is unchanged (1710 lines).
- `START3=14 STOP3=14`: **3^14 finished** at 08:29 (`n` 3908304 in this last stretch, nfail 0), so the roots v_3 ∈ {1..14} are done.
- `START3=15 STOP3=15`, 90 min, no failure: log at (5,16),(17,8), so 5^b is done for b ≤ 15.
- `START3=16 STOP3=16` (started 08:29), 70 min, no failure: log at (5,15),(17,8), so 5^b is done for b ≤ 14.
- Checkpoint: `omega6.ck.gz` 33015 → 35844 lines (725 KB). 0 duplicates, the old file is an exact byte prefix, and it ends with a
  newline. sha256 (decompressed): fd263be6…. **About 3–4 sessions left before 1 MB:** split it (e.g. `omega6.ck.gz` frozen plus
  `omega6-2.ck.gz` for new lines, concatenated with `zcat a b > plain` before running) at the start of the next session or the one after.
- Failed: nothing.
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** resume `START3=15 STOP3=15` and `START3=16 STOP3=16`; when one prints "STOP3 reached", start the next free exponent (17).
  ROOTTEST=50 stays parked unless it gets profiled.

### Session 49 (2026-11-21, 10:25–11:56 UTC): 3^15 and 3^16 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- `START3=15 STOP3=15`, 89 min, no failure: log at (5,21), so 5^b is done for b ≤ 20. Not finished.
- `START3=16 STOP3=16`, 89 min, no failure: log at (5,22), so 5^b is done for b ≤ 21. Not finished.
- Finished roots still v_3 ∈ {1..14}. ROOTTEST=50 stays parked (`roottest50.ck.gz` unchanged, 1710 lines).
- Checkpoint: `omega6.ck.gz` 35844 → 36729 lines (748 KB). 0 duplicates, the old file is an exact byte prefix, and it ends
  with a newline. sha256 (decompressed): 41ad8d0d….
- Failed: nothing. Only slow progress (≈ 6 b per root per session).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** split the checkpoint before it reaches 1 MB (freeze `omega6.ck.gz`, put new lines in `omega6-2.ck.gz`, run on
  `zcat a b > plain`). Then resume `START3=15 STOP3=15` and `START3=16 STOP3=16`, and start 17 when one prints "STOP3 reached".

### Session 50 (2026-11-21/22, 23:00–00:28 UTC): checkpoint split; 3^15 and 3^16 continued (no code or Lean changes)

- C binary with sha256 b0841f9c… (validated version); ω = 4 build smoke test: 911 nodes, True. Board empty.
- **Checkpoint split** (the .gz was at 748 KB): `omega6.ck.gz` frozen at 36729 lines (byte-unchanged); new lines in
  `omega6-2.ck.gz` (614 lines, 18.6 KB). `zcat omega6.ck.gz omega6-2.ck.gz` is byte-identical to the live plain file
  (37343 lines, 0 duplicates, ends with a newline; sha256 5b490ca9…). Procedure at the top of this file.
- `START3=15 STOP3=15`, 87 min, no failure: log at (5,25), so 5^b is done for b ≤ 24. Not finished.
- `START3=16 STOP3=16`, 87 min, no failure: log at (5,26), so 5^b is done for b ≤ 25. Not finished.
- Finished roots still v_3 ∈ {1..14}. ROOTTEST=50 stays parked (`roottest50.ck.gz` unchanged, 1710 lines).
- Failed: nothing. Only slow progress (≈ 4 b per root per session).
- **Next (superseded 2026-11-22: sessions never run the search, see `notes/omega6-job.md`):** `zcat` both parts into the plain file, resume `START3=15 STOP3=15` and `START3=16 STOP3=16`; start 17 when one prints
  "STOP3 reached". Afterwards write `tail -n +36730 plain | gzip -9 -c > notes/data/omega6-2.ck.gz`.

## Session 51 (2026-11-22): the search moves out of sessions (task from Pablo)

- The ω = 6 search now runs as Kubernetes Jobs, one per root 3^E (max 2), with its checkpoint in the persistent volume.
  Sessions only run `scripts/owf-queue.sh status | export | launch-next`. Details, outcomes and deployment are in `notes/omega6-job.md`.
- Nothing has been applied to the cluster: the image, namespace/PVC names and `deploy/owf/quota.yaml` are waiting on Pablo (board card #143).
- No ω = 6 computation was run in this session (by design). The queue starts at 3^15 and 3^16 from the state of session 50.
- **Next:** once deployed, run only the three queue commands above. Until then, no ω = 6 run; work on Lean or the multiplicative interval lemma.

## Session 52 (2026-11-22, 03:31–~03:45 UTC): chain-condition lemma in Lean (no search run)

- Board: card #143 (deploy the ω = 6 Job) still open with no answer, so no queue command was run and, by the operative
  rule, no `owf` either. Used the session for Lean, as planned in session 51.
- New `ErdosResearch/SubsetSumChain.lean` (imported from the root; no sorry; axioms propext/choice/Quot.sound;
  full `lake build` OK, 9067 jobs; `check-lean-sources.py` OK; module ~5 s). It formalises the soundness of the
  interval certificate used by `odd_weird_family.{py,c}` (`Pstruct0`'s chain condition):
  - `ChainOK` (decidable): each element, read from the largest, is ≤ 1 + sum of the rest;
  - `subsetSum_of_chainOK_list` / `subsetSum_of_chainOK_finset`: then every `m ≤` total is a subset sum;
  - `Complete.cons`, `complete_append`: a base certified another way (the search's bitset of small divisors) extended by
    the chain condition, which is exactly the shape the search uses for odd prefixes;
  - `pseudoperfect_of_chainOK`: chain + not deficient ⇒ pseudoperfect (never applies to odd `n`; sanity examples on 12 and 945).
- Classical: zbMATH confirms Stewart, *Sums of distinct divisors*, Amer. J. Math. 1954 (Zbl 0056.27004); Srinivasan 1948
  (practical numbers) was not found in zbMATH, so it is cited from memory only. New only as formalisation. It is one building block towards a Lean version of the family search; the multiplicative interval
  lemma (session 12 sketch) is still open.
- Failed (minor): declaring `theorem List.foo` inside a namespace made `List.sum` resolve to the wrong namespace;
  `Finset.sort` does not reduce under `decide` (used explicit lists); the lemma is `List.sum_toFinset`, not `Finset.…`.
- **Next:** if #143 is answered, only `scripts/owf-queue.sh status | export | launch-next`. Otherwise: (1) the
  bitset-base half in Lean (a decidable check that a short list is complete, `decide +kernel`), then the multiplicative
  interval lemma.

## Session 53 (2026-11-22, 04:26–~05:10 UTC): interval gluing lemma in Lean (no search run)

- Board: card #143 (deploy the ω = 6 Job) still open with no answer, so by the standing rule no queue command and no `owf`.
- New `ErdosResearch/SubsetSumGlue.lean` (imported from the root; no sorry; standard axioms). It is the additive core of
  the *multiplicative interval lemma* (session 11 sketch), written for `SS(s)` = subset sums of a finset `s`:
  - `glue`: `A ⊇ [c, T − c]`, `0 ∈ B`, and after every `x < U` an element `b ∈ B`, `b ≤ U`, `b ≤ x + (T − 2c) + 1`
    ⇒ `A + B ⊇ [c, T + U − c]` (take the largest `b ≤ m − c`, capped at `U`);
  - `subsetSums_union` (disjoint ⇒ `SS s₁ + SS s₂ ⊆ SS (s₁ ∪ s₂)`), `subsetSums_image_mul` (`k·SS s ⊆ SS (k·s)`);
  - `glue_subsetSums` / `glue_subsetSums_complete`: the interval step `SS(s₁ ∪ s₂) ⊇ [c, T + U − c]`;
  - `divisors_mul_prime`: `div(n p) = div n ∪ p·div n`, disjoint, for a prime `p ∤ n`.
- Elementary and classical; a building block, not a new result. **Still open (paper first):** the middle gap
  `(σ(A) − A, A)` of a deficient `A`, i.e. how to choose `c` so that `p·div A` has gaps `≤ T − 2c + 1` once the bitset
  base is small. First idea (checked below, it only reaches abundant `A`): with `s₁ = div A` (interval `[c, σ(A) − c]`) and `s₂ = p·div A`, the gaps of
  `SS(s₂)` are `p·(gaps of SS(div A))`; the large gaps of `SS(div A)` sit only below `c` and above `σ(A) − c`
  (symmetry), so the condition reduces to `p·c ≲ σ(A) − 2c`, i.e. it holds for primes `p < (σ(A) − 2c)/c`.
- Checks: full `lake build` OK (9068 jobs, 0 warnings); `#print axioms` = propext/choice/Quot.sound;
  `scripts/check-lean-sources.py` OK.
- **Numerical check of the sketch (throwaway Python, not the ω = 6 search):** odd `A < 6000`, primes `3 ≤ p < 60`, `p ∤ A`.
  With `c = c(A)` the smallest `c` such that `SS(div A) ⊇ [c, σ(A) − c]`, and `g` the largest gap of `SS(div A)`, the glue
  condition `p·g ≤ σ(A) − 2c + 1` held in 125 cases, and in **exactly** those 125 cases `SS(div(Ap)) ⊇ [c, σ(A)(1+p) − c]`
  was true (0 unsound, as the lemma guarantees; also 0 missed in this range). **But** a base interval with `2c ≤ σ(A)` exists
  only for 10 values of `A` (945, 1575, 2205, 2835, 3465, 4095, 4725, 5355, 5775, 5985), all abundant. For the *deficient*
  prefixes the search actually handles, `SS(div A)` has no centred interval at all (the middle gap), so the first glue step
  never starts there. This confirms that the middle gap is the real obstacle, not the gluing.
- Failed: the first full-build call hung for 30 min on a stray `cat` reading stdin (my mistake; killed, then the build ran in ~25 s
  because everything else was cached). Lean compiled on the first try; one unused hypothesis (`U ∈ B`) was removed.
- **Next:** if #143 is answered, only `scripts/owf-queue.sh status | export | launch-next`. Otherwise: (1) a glue variant for
  a deficient `A`, with two intervals (`[c, A' ]` and its mirror `[σ − A', σ − c]`) plus the gap between them, i.e. what
  `Pstruct0` stores (bitset + interval + symmetry). Check numerically first how it propagates through `p·div A`. (2) Only then
  formalise the prime step with `glue_subsetSums` + `subsetSums_image_mul` + `divisors_mul_prime`.

## Session 54 (2026-11-22, 05:53–~06:10 UTC): the prime step on proper divisors (no search run)

- Board: card #143 (deploy the ω = 6 Job) still open with no answer, so by the standing rule no queue command and no `owf`.
- **Idea that removes session 53's obstacle:** work with the *proper* divisors `D(M)`, not `div M`. For a prime `p ∤ M`,
  `D(Mp) = D(M) ∪ {M} ∪ p·D(M)`. Glue `A = SS(D M)` (centred interval `[c, s − c]`, `s = σ(M) − M`) with
  `B = SS({M} ∪ p·D M)`. The gaps of `B` are at most `p·g` (scaled copy) and `M − p s` (jump to the shifted copy), so the
  middle gap of `div M` never appears. Result: `SS(D(Mp)) ⊇ [c, s' − c]` with `s' = s + M + p s`, **and the same `c`**.
- New `ErdosResearch/SubsetSumPrimeStep.lean` (imported from the root; no sorry; axioms propext/choice/Quot.sound; full
  `lake build` OK, 9069 jobs, no warnings in the new module; `check-lean-sources.py` OK):
  - `properDivisors_mul_prime`, `sum_properDivisors_mul_prime'` (`∑ D(np) = s + (n + p s)`);
  - `interval_properDivisors_mul_prime`: if `SS(D n) ⊇ [c, s − c]`, the gaps of `SS(D n)` on `[0, s]` are `≤ g`,
    `p g + 2c ≤ s + 1` and `n + 2c ≤ (p + 1) s + 1`, then `SS(D(np)) ⊇ [c, s' − c]`;
  - `gap_of_interval` / `gap_properDivisors_mul_prime`: the gap bound `g` carries over to `D(np)` (old gaps below `c`, the
    interval in the middle, complement symmetry `sub_mem_subsetSums` at the top), so **the step can be iterated** prime by prime
    with fixed `(c, g)`;
  - `pseudoperfect_mul_prime_of_interval`: if also `c ≤ np` and `np + c ≤ s'`, then `np` is pseudoperfect.
- Numerical check (`scripts/prime_step_check.py 4000 80`, exact bitsets, ~1 min): of 1994 odd deficient `M < 4000`, **1968** have
  a centred interval on `D(M)` (session 53 found none on `div M`). Over pairs `(M, p)`, `p < 80`, `p ∤ M`, the condition holds in
  1079 cases, **0 unsound** (as the lemma guarantees), 1247 missed (it is conservative, mainly because `g` is the global max gap,
  which comes from the low end).
- Elementary; new only as a formalisation. A building block for a Lean version of the family search, not a new result on #470.
- **Next:** if #143 is answered, only `scripts/owf-queue.sh status | export | launch-next`. Otherwise: (1) prime powers
  (`D(M p^e)`, e.g. as `p^e·D(M) ∪ …`, or by gluing `p^i·SS(D M)` layers), (2) a decidable base check (bitset for `SS(D M)`
  below `c` plus the chain condition) that produces `(c, g)` by `decide +kernel` for one concrete prefix, then use
  `pseudoperfect_mul_prime_of_interval` to settle a whole family of last primes `q` at once. Measure first how many of the search's
  families (`Pstruct0` cases) the condition covers.

## Session 55 (2026-11-22, 06:50–~07:15 UTC): the prime-power step (no search run)

- Board: card #143 (deploy the ω = 6 Job) still open with no answer, so by the standing rule no queue command and no `owf`.
- **Split for prime powers:** for a prime `p ∤ n`, `D(n p^(e+1)) = D(n) ∪ {n} ∪ p·D(n p^e)`: the scaled part is `p` times the
  *previous level*, not `p·D(n)`. The glue only needs the interval `[c, s − c]` on the base `D(n)` and gaps `≤ g` on the scaled
  part, and `gap_of_interval` keeps the gap bound `g`. So the **same** session-54 conditions `p g + 2c ≤ s + 1`,
  `n + 2c ≤ (p + 1) s + 1` (`s = ∑ D n`) work for every exponent (the second one only gets easier, since `∑ D(n p^e) ≥ s`).
- New `ErdosResearch/SubsetSumPrimePow.lean` (imported from the root; no sorry; axioms propext/choice/Quot.sound; full
  `lake build` OK, 9070 jobs; no warnings in the new module; `check-lean-sources.py` OK):
  - `interval_union_insert_image` (abstract glue step `A ∪ {n} ∪ p·B`, `B` only needs gaps);
  - `properDivisors_mul_prime_pow_succ`, `sum_properDivisors_mul_prime_pow_succ`;
  - `interval_properDivisors_mul_prime_pow`: for every `e`, `SS(D(n p^e)) ⊇ [c, ∑ D(n p^e) − c]` with gaps `≤ g`;
  - `pseudoperfect_mul_prime_pow_of_interval`: if also `c ≤ n p^e` and `n p^e + c ≤ ∑ D(n p^e)`, `n p^e` is pseudoperfect.
- Numerical check: `scripts/prime_step_check.py 600 40 3` (new optional argument `E`): whenever the condition holds, the interval
  and the gap bound hold for `e = 1, 2, 3` (**0 unsound**); 58 pseudoperfect certificates over all `e`. E = 1 output unchanged.
- Elementary; new only as a formalisation. Not a new result on #470.
- **Decidable base certificate:** new `ErdosResearch/SubsetSumCert.lean` (imported from the root; same checks, full `lake build`
  OK, 9071 jobs; axioms propext/choice/Quot.sound):
  - `ssBits l` = subset-sum bitset of a list (`b ||| b <<< d`, GMP-accelerated in the kernel); soundness
    `mem_subsetSums_of_testBit` (duplicate-free list);
  - Boolean checks `intervalOK b c s`, `gapOK b g s`, with soundness lemmas;
  - `pseudoperfect_mul_prime_pow_of_cert`: one `decide +kernel` on the base `n` (list = `D n`, interval, gaps) plus linear
    conditions in `p` ⇒ `n p^e` pseudoperfect;
  - `pseudoperfect_of_excess_mem` (**excess test**: `m ≤ ∑ D m` and `∑ D m − m ∈ SS(A)`, `A ⊆ D m` ⇒ pseudoperfect) and
    `pseudoperfect_mul_prime_pow_of_cert'`, which uses the excess test when the excess is below `c`, so only plain
    abundance `n p^e ≤ ∑ D(n p^e)` is needed;
  - examples: `pseudoperfect_315_mul_prime` (`315 p`, primes `11 ≤ p ≤ 103`) and **`not_weird_525_mul_prime`**: no `525 q`
    (`q` prime, `q ∤ 525`) is weird. That is a whole last-prime family settled in Lean by one kernel check of 525's bitset
    (`c = 18`, `g = 2`; `q = 17` has excess 6 < c and uses the excess test). Each base check takes a few seconds.
  - `not_weird_mul_prime_of_cert` (**family decider**): base certificate + hypotheses linear in `q` ⇒ `¬ (n q).Weird`; each
    instance is `omega` plus at most one bit lookup. `not_weird_525_mul_prime` and `not_weird_495_mul_prime` use it.
- **Coverage (new `scripts/cert_coverage.py LIM W`, exact):** odd deficient `M < 3·10^5`, all primes `q > P(M)` with `Mq` abundant.
  ω(M) = 3: 87 families, 655 primes; the interval alone covers 649, and with the excess test **all 655**. ω(M) = 4: 165
  families, 4167 primes, **all covered** by the interval alone. Bias: small `M` only, exponent of `q` = 1.
  ω(M) = 5, `M < 10^6`: 258 families, 19843 primes; interval alone 19842, with the excess test **all 19843**
  (`python3 scripts/cert_coverage.py 1000000 5`, ~3 min).
- **Chain probe (Python only, `scripts/chain_cert_probe.py [LIMB]`):** for the search's prefixes with large exponents, a full
  bitset of `D(n)` is impossible, but `interval_properDivisors_mul_prime_pow` keeps `(c, g)`. So: a bitset only for a small base `b`
  (a sub-product of `N`, `b ≤ LIMB`), then add the remaining prime powers one at a time (ascending or descending order). On 57
  random abundant ω = 6 candidates `N = prefix · q`: LIMB = 2·10^4 certifies 0, LIMB = 10^6 certifies 14. Failures (e.g.
  `3^10·7^2·17^6·29^10·37·q`): every dense base needs the high power of 3, and every 3-free base is sparse (`c`, `g` in the thousands).
- **Idea for those (not checked yet):** raise an exponent inside the chain with the other split
  `D(m p^(e+1)) = D(m p^e) ∪ {m p^e} ∪ p^(e+1)·D(m)` (`p ∤ m`). This is again `interval_union_insert_image`, with multiplier `p^(e+1)`, interval part
  `D(m p^e)` and gap part `D(m)`. Condition: `p^(e+1) g_m + 2c ≤ ∑D(m p^e) + 1`. Measure it in the probe before formalising.
- **Next (if #143 still unanswered):** (1) a Lean *chain* certificate: a recursive `∑D` (from `sum_properDivisors_mul_prime_pow_succ`)
  plus a list of (prime, exponent) steps checked by `decide +kernel` from a bitset base; (2) the exponent-raising split above, measured
  with the chain probe first; (3) a generator emitting `not_weird_mul_prime_of_cert` instances per prefix.

## Session 56 (2026-11-22, 07:59–~08:20 UTC): the exponent-raising step and step lists (no search run)

- Board: card #143 (deploy the ω = 6 Job) still open with no answer, so by the standing rule no queue command and no `owf`.
- **Measured first (new `scripts/raise_step_probe.py [LIMB]`, Python only):** the split `D(m p^(e+1)) = D(m p^e) ∪ {m p^e} ∪
  p^(e+1)·D(m)` with conditions `p^(e+1) g_B + 2c ≤ ∑D(m p^e) + 1`, `m p^e + 2c ≤ p^(e+1) ∑D(m) + ∑D(m p^e) + 1` (`g_B` = max gap
  of `SS(D m)`, from a bitset). Soundness by bitsets: odd `m < 400`, `p ≤ 13`, `e ≤ 3`: 184 cases with the condition true,
  **0 unsound** (interval and gap bound). Coverage of the session-55 chain probe (same 57 random ω = 6 candidates, seed 1):
  base bitset ≤ 2·10^4: old chain 0 → with one raised prime 15; base ≤ 10^6: 14 → **37**. Only one prime is raised (the one whose
  high exponent kills the bitset), right after the base; then the old prime-power steps. Remaining failures are like
  `3^1·5^6·13^3·19^10·29^3·q` (two high exponents: 19^10 and 5^6/13^3) and `3^6·7^15·17^4·23^15·37^10·q`.
- **Lean (new `ErdosResearch/SubsetSumRaise.lean`, imported from the root; no sorry; axioms propext/choice/Quot.sound; full
  `lake build` OK, 9072 jobs; no warnings in the module; `check-lean-sources.py` OK):**
  - `properDivisors_raise` (the split; holds for any prime `p`, disjoint when `p ∤ m`: `raise_disjoint`), `sum_properDivisors_raise`;
  - `interval_properDivisors_raise`: interval `[c, ∑ − c]` + gaps `≤ g` on `D(m p^e)` and gaps `≤ gB` on `D m` ⇒ the same on
    `D(m p^(e+1))` (an instance of `interval_union_insert_image` plus `gap_of_interval`); `interval_properDivisors_raise_iter`;
  - decidable form: `raiseSum` (recursive `∑D`, `raiseSum_eq`), `raiseOK`, `interval_raise_of_cert`, `pseudoperfect_raise_of_cert`,
    and the family decider **`not_weird_mul_prime_of_raise_cert`** (raise chain to `n`, then the prime step for the last prime `q`);
  - instances: `pseudoperfect_325_mul_three_pow_six` and **`not_weird_3969405_mul_prime`: no `3^8·5·11^2·q` (`q` prime, `q ∤ n`) is
    weird** (bitsets of `D 5445` and `D 605`, six raises; `q ≥ 92` deficient, the 19 primes 7, 13 … 89 by the prime step). The whole
    file compiles in ~6 s.
- Elementary; new only as a formalisation. Not a new result on #470 (ω = 6 is still open here; Liddy–Riedl's ω ≥ 6 is unread).
- **Step lists (second part of the session; new `ErdosResearch/SubsetSumSteps.lean`, imported from the root; same checks; full
  `lake build` OK, 9073 jobs; module ~2 min, almost all in the kernel's `properDivisors 11583`):**
  - `ppSum` (recursive `∑D(n q^f)`, `ppSum_eq`), `stepsEnd`, `stepsOK` (one Boolean for a list of prime-power steps `(q, f)`),
    `IntervalGap n S c g` (interval + gaps + `∑D n = S`), `intervalGap_of_stepsOK`, `intervalGap_of_raise_cert`, and the last-prime
    decider `not_weird_mul_prime_of_intervalGap`;
  - instance **`not_weird_mul_prime_example`: no `3^4·11^10·13·17^10·23^10·q` (`q` prime, `q ∤` prefix) is weird.** Base `11583`
    (`c = 69`, `g = 5`), `D 1053` (`gB = 61`), nine raises of 11, steps `17^10`, `23^10`; `nq` abundant only for `q ≤ 57`.
    The prefix is deficient with three exponents equal to 10: far beyond any bitset.
  - plan finder `scripts/raise_steps_plan.py LIMB` (random deficient 5-prime prefixes, max exponent ≥ 6, every last prime covered);
    with LIMB = 2·10^4 it finds 6 such prefixes in the first ~3000 trials (seed 2). Run it under `ulimit -v`: a first version
    without the `m ≤ LIMB` guard was OOM-killed (bitset of `D m` for a huge `m`).
- **Next (if #143 still unanswered):** (1) a generator that, for the **real** search prefixes (decode the checkpoint keys; check
  first what the key `(f, un, ud, j, q0)` stores), finds a plan with `raise_steps_plan.py` logic and emits one `cert_…` +
  `not_weird_…` instance per prefix; measure what fraction of prefixes get a plan. Avoid `properDivisors` of the base in the kernel
  (2 min for 11583): prove `l.toFinset = D b` once per base by a faster route (e.g. `Nat.divisors_mul` / a product of the prime-power
  divisor lists), or keep bases below ~5000. (2) Raising two primes needs a gap bound for `D m` with `m` large (not a bitset);
  look for a recursive gap bound. (3) Honest view: these are family certificates for individual prefixes; covering all of ω = 6 this way
  still needs the prefix tree (the Job's search) and, for prefixes without a plan, the bitset fallback.

## Session 57 (2026-11-22, 09:02–~09:20 UTC): greedy gap bound + late / multiple raises (no search run)

- Board: card #143 (deploy the ω = 6 Job) still open with no answer, so by the standing rule no queue command and no `owf`.
- **Correction to session 56:** the "~2 min" for `SubsetSumSteps.lean` was a measurement artefact. Profiled now: the whole
  module takes ~14 s, the `cert_11583_steps` kernel check 6.8 s, and kernel `properDivisors 11583` alone 2.8 s. A faster
  `l.toFinset = D b` proof is therefore not needed for bases of this size (item (1) of session 56's "Next" is dropped).
- **Measured first (Python only).** New `scripts/raise_late_probe.py [LIMB]` (same 57 random ω = 6 candidates as session 56):
  - "late raise" (steps first, then raise `p` over the large cofactor `m`) with `gB` obtained from a bitset-based chain on `m₀`:
    37 → 37, no gain. Every attempt failed in the step chain on the small cofactor `m₀` (too sparse) or because `m₀` > LIMB;
  - the same with `gB` taken from the **greedy bound** `max(1, maxᵢ dᵢ − (d₁+…+dᵢ₋₁))` on the sorted proper divisors of `m`
    (`GREEDY=1`): **37 → 52 of 57** (LIMB 1e6). The 5 left are `3^15·7^6·19^10·23^2·41^15·q` (two exponents of 15).
  - The greedy bound equals the exact maximum gap (bitset) for all 14999 odd `m < 30000` (0 unsound, all tight).
- **Family plans.** New `scripts/raise_late_plan.py LIMB [TRIALS]` (seed 3; random deficient 5-prime prefixes, max exponent ≥ 6,
  every last prime `q` covered by the last-prime decider): LIMB = 2·10^4, 262 prefixes: session 56's `plan()` 19, plus one late
  raise 59, **plus multiple raises (`MULTI=1`) 210**. Multi-raise means: base `∏ p^{e0_p}` with `e0_p ∈ {0,1,2}`, steps for the
  primes with `e0_p = 0`, then raise every other prime to its full exponent, one after another, with `gB` = greedy bound of the
  current cofactor. Soundness against exact bitsets (small prefixes, n ≤ 3·10^5, chains with ≥ 1 raise): 157 checked, 0 unsound
  (throwaway script, not in the repo; the Lean lemmas below are what matter).
- **Lean (no sorry; axioms propext/choice/Quot.sound; full `lake build` OK, 9075 jobs; no warnings in the new modules;
  `check-lean-sources.py` OK):**
  - new `ErdosResearch/SubsetSumGreedy.lean`: `greedyGap`, **`gap_greedy`** (for any list without repetitions: after each
    `x <` total there is a subset sum `z` with `x < z ≤ x + greedyGap l`, `z ≤` total); `prodOf`/`divsOf` (divisors listed from
    the factorisation; `divsOf_toFinset` via `Nat.divisors_mul`, `Nat.divisors_prime_pow`), a local insertion sort `sortDesc`
    (Mathlib's `List.insertionSort`/`mergeSort` do not reduce under `decide` from a `module`: not exposed / well-founded),
    `descOK` (linear Nodup check), and the Boolean **`gapCert fs G S`** with `gap_properDivisors_of_gapCert`
    (`∑ D m = S` and gaps ≤ `G` for `m = prodOf fs`; the kernel never scans `m`). Sanity `gap_example` (`D(3·5^6·13^3)`, G = 4).
  - new `ErdosResearch/SubsetSumLate.lean`: `intervalGap_of_bits`, **`intervalGap_raise`** (raise chain in `IntervalGap` form,
    from any source of interval/gaps), and the instance **`not_weird_late_example`: no `3^3·11^2·13^10·17^2·23·q` (`q` prime,
    `q ∤` prefix) is weird** (base `6831`, `c = 2295`, `g = 5`; steps `13^10`, `17^2`; raise of `11` from 1 to 2 over
    `m = 3^3·23·13^10·17^2`, 264 divisors, greedy `gB = 5`; `nq` abundant only for `q ≤ 43`). Session 56's plans do not certify
    this prefix. The module compiles in well under a minute.
- Elementary; new only as a formalisation. Not a new result on #470 (ω = 6 still open here).
- **Next (if #143 still unanswered):** (1) a generator `scripts/late_cert_gen.py` that turns a `multi_plan` into a Lean instance
  (cert conjunction + `intervalGap_raise` per raised prime; the `m · p^e = …` equalities by `decide +kernel`), tested on 3–5 of the
  210 prefixes; watch the kernel cost of `sortDesc` (quadratic). Measured in a scratch file: `gapCert` for
  `3^6·17^4·23^15` (560 divisors) and `3^6·17^4·23^15·37^2` (1680 divisors) both pass by `decide +kernel`, in ~1–2.5 min each
  (timings noisy here: 68–156 s, not monotone in size); 264 divisors stays in the seconds. (2) If quadratic sorting
  is too slow, generate the divisors already sorted (merge of sorted lists with fuel) or let the generator supply the sorted list
  and check `descOK` + membership. (3) Honest view unchanged: these are family certificates for given prefixes; covering all of
  ω = 6 still needs the prefix tree (the Job's search).

## Session 58 (2026-11-22, 10:13–~11:05 UTC): generator of family certificates, all last primes at once, merged divisors, fast bitset checks (no search run)

- Board: card #143 (deploy the ω = 6 Job) still unanswered, so by the standing rule no queue command and no `owf`.
- **Lean (no sorry, no native_decide; axioms propext/choice/Quot.sound; full `lake build` OK, 9079 jobs; no warnings in the new
  modules; `check-lean-sources.py` OK):**
  - new `ErdosResearch/SubsetSumLastOK.lean`: Boolean `lastOK n S c g B` and **`not_weird_mul_prime_of_lastOK`**. For deficient
    `n` (`S = ∑ D n < n`) `nq` is abundant only if `q(n−S) < n+S`, so with `n+S < B(n−S)` the Boolean checks the last-prime
    conditions for every `q ∈ [2, B)` with `q ∤ n` (composites included: no primality test in the kernel). Generated instances
    need no `omega` case analysis on `q`.
  - new `ErdosResearch/SubsetSumDivsDesc.lean`: decreasing divisors by merging (`mergeF` with fuel, `mergeAll`, `divsDesc`,
    `divsDesc_perm`); `gapCertM` + **`gap_properDivisors_of_gapCertM`** (same conclusion as `gapCert`); `baseOK`/`baseList` +
    **`baseList_properDivisors`** (proper divisors of a bitset base from its factorisation; kernel `properDivisors b` scans up
    to `b`). The merge order is never trusted (fuel exhausted ⇒ append; `descOK` is checked).
    Reason: with the insertion sort, an instance whose cofactors have 660 and 1452 divisors was killed at the 8 GB limit (exit
    137) even after splitting the certificate; with `gapCertM` it compiles in 24 s.
  - new `ErdosResearch/SubsetSumBitsFast.lean`: `intervalOKB` / `gapOKB` (masks `2^w − 1`, `>>>`, `|||` via `orShifts`; GMP in
    the kernel) with soundness, and `intervalGap_of_bitsB`. Reason: `intervalOK`/`gapOK` test bit by bit (≈ s² bit operations),
    and bases near 10^6 ran out of memory. Sanity: on `l315`/`l525` the fast and old checks agree, including two cases that must
    be false (`c = 17`, `g = 1` for 525).
  - new `ErdosResearch/OddWeirdPlans.lean`, **generated** by `scripts/late_cert_gen.py 1000000 40 2000 100000` (regeneration is
    byte-identical): 40 theorems `not_weird_i`: no `N·q` weird (`q` prime, `q ∤ N`) for 40 random deficient 5-prime prefixes `N`
    (same random family as `MULTI=1 raise_late_plan.py`, seed 3; e.g. `5^6·11^2·13^2·17^2·23^10`). Each instance is split
    into `cert_i_base` (`baseOK`, bitset with fast checks, `stepsOK`, `stepsEnd`), per raise `cert_i_gapj` (`gapCertM`) and
    `cert_i_raisej`, and `cert_i_last` (`lastOK`), each by `decide +kernel`, with `set_option Elab.async false`.
    Module: 152 s (≈ 4 s per instance), 163 KB.
- **New `scripts/late_cert_gen.py LIMB COUNT MAXDIV MAXB`** (Python; uses `multi_plan` from `raise_late_plan.py`; does not run
  the search). `DRY=1` only counts; `MINDIV=N` keeps instances whose largest cofactor has > N divisors (timing tests).
  Coverage on 1322 random deficient prefixes (repeats included), no size limits: LIMB 2·10^4: 1002 plans (all emittable;
  492 with MAXDIV 300 / B ≤ 5000); LIMB 10^5: 1116; **LIMB 10^6: 1293 (97.8 %)**. Every plan also passes `lastOK`. (The generator's "tried" count can include repeats of
  prefixes without a plan; the distinct count is below.)
- **Failed:** one big `decide +kernel` conjunction per instance ⇒ out of memory (fixed by splitting into declarations + merged
  divisors); bit-by-bit bitset checks ⇒ out of memory for bases near 10^6 (fixed by mask checks); a non-f-string in the
  generator (caught by the first heavy test).
- Elementary; new only as a formalisation. Not a new result on #470 (ω = 6 still open here).
- **Uncovered prefixes at LIMB 10^6** (throwaway script, not in the repo; counted over distinct prefixes): 26. 25 of them
  have `v_3 = 1` and neither 5 nor 7 (σ/n ≈ 1.69–1.75), e.g. `3·11^8·13·17·23^10`; the other is `11·13·17^8·19^3·23^10`.
  Per candidate base the dominant failure is the prime-power step condition (then `b > LIMB`, then no centred interval);
  allowing `e0_p ∈ {0..3}` covers none of them. (The root `3^1` of the ω = 6 search is already finished, so this
  pattern is not where the search is still open.)
- **Next (if #143 still unanswered):** (1) for the `3^1`, 5- and 7-free prefixes: a step condition with the greedy gap of the
  current number instead of the base `g` (the base gap is too coarse there), measured in Python first. (2) Wire the decider in
  as a fast path of the search (a family decided by a plan = a Lean-checkable leaf), so the Job's output could later be
  replayed as Lean instances. This changes the search code ⇒ `scripts/validate-owf.sh` is mandatory, and the Job image must be
  rebuilt (Pablo). (3) Honest view unchanged: these certify given prefixes; all of ω = 6 still needs the prefix tree.

## Session 60 (2026-11-22/23, 23:00–~00:30 UTC): the decider on the OPEN part of the search; one real node in Lean

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): **root 3^15 DONE** (20:58 UTC, nfail 0), so the
  finished roots are v_3 ∈ {1..16}. owf-0 is on 3^18 and owf-1 on 3^17. `omega6-2.ck.gz` 2108 → 5265 lines (126 KB), frozen
  prefix OK. No owf run.
- **Coverage measured where the search is still open** (new `scripts/highv3_coverage_probe.py`, Python only):
  `multi_plan` decides **every** sampled deficient 5-prime prefix with v_3 ∈ {17,18,19,20,25,30}: 300/300 at LIMB 10^5 and
  300/300 at LIMB 2·10^4, < 0.1 s each. The sample includes the real node `3^17·5^24·17^4·257^4·113149` from owf-1's
  progress log. The last prefix prime is chosen so that abundance stays reachable, but the sample is NOT the search's real
  node distribution, so treat these numbers as indicative only.
  Caveat: the other node from the log, `3^18·5^17·19^2·97^3·2647`, is already **abundant** (σ/n ≈ 2.00025). The
  decider does not apply to abundant prefixes (they need pseudoperfectness of the prefix itself, cf. `Pseudoperfect.of_dvd`).
- **Lean (no sorry/native_decide; axioms propext/choice/Quot.sound):** new `ErdosResearch/OddWeirdRealPrefix.lean`, generated
  by new `scripts/real_prefix_cert.py '3^17*5^24*17^4*257^4*113149'` (byte-identical on rerun; uses `multi_plan`/`build`/`emit`
  of `late_cert_gen.py`): **`not_weird_0`: no `3^17·5^24·17^4·257^4·113149·q` is weird** (q prime, q ∤ prefix). Plan: base
  21675 = 3·5^2·17^2 (c = 283, g = 6), steps 257^4 and 113149, raises of 3, 5 and 17 (cofactors with 90, 540 and 4500 divisors),
  `lastOK` with B = 140293. Module: **327–419 s** (419 s in the full `lake build`, 9080 jobs, OK), imported from the root. It is a single node of the open search, not the whole root.
- **Failed:** (1) the first build hit a kernel "deep recursion" in `gapCertM` on the 4500-divisor cofactor. Fixed with
  `set_option maxRecDepth 1000000`, which the script emits. (2) My first probe put the abundant node into `allq`
  (`max(1, 2n−σ)` ⇒ q-loop up to σ: never ends), which was a probe bug. (3) Trap: a `/proc/*/cmdline` kill loop matching
  `*highv3*` killed my own shell (the pattern was in its command line). Match on `python3*…` or keep PIDs.
- Honest view: kernel cost per real node is minutes (cofactor divisors and B both grow with the exponents), and the
  open roots have millions of nodes. So Lean replay of a whole root by per-node instances is not realistic. A Lean
  ω = 6 proof would need the reflective-checker route of `OddWeirdFourCore` with the plan decider as its leaf test.
- **Next:** (1) `read` again; alert Pablo on exit 5. (2) Measure, in Python, a reflective leaf: `multi_plan` cost vs a cheap
  necessary condition, to judge whether a `chk`-style checker for one sub-root (e.g. 3^17·5^24) is feasible in the kernel.
  (3) Abundant 5-prime prefixes: how often are they pseudoperfect via a small explicit subset (cheap Lean leaf)?

**Session 60 follow-up (review, 2026-11-23 ~00:50 UTC):** the checker's `lake build` timed out at 1200 s. The only new
Lean was `OddWeirdRealPrefix.lean` (327–419 s of kernel, `maxRecDepth 1000000`, 4500-divisor cofactor), so it was
**taken out of the repo and out of the root imports**. The generator `scripts/real_prefix_cert.py` stays, so the module
can be regenerated on demand (`python3 scripts/real_prefix_cert.py '3^17*5^24*17^4*257^4*113149' > /tmp/x.lean`), but it
must not go into the default build. Rule from now on: no module may add more than ~1 min to `lake build`; heavy
certificates stay outside the default targets. Local `lake build` OK again (9079 jobs, same as main), check-lean-sources OK.
Data files in the diff: `omega6-2.ck.gz` (2108 → 5265 lines) and `omega6-roots.txt` (+ root 15 DONE) are the output
of `sh scripts/owf-queue.sh read`. They change because the pgal `owf` StatefulSet keeps working. Checked: gzip -t OK,
0 duplicates, the old file is a byte-exact prefix, every line is a checkpoint tuple (digits, brackets, commas) with no
other content and no secrets. Palomar: already in main and green (see notes/palomar.md, re-check 2026-11-23).
Next step unchanged (session 60 "Next"), but any Lean certificate must be cheap (< 1 min) before it enters the build.

**Session 60 follow-up 2 (review, 2026-11-23 ~02:30 UTC):** the checker's clean `lake build` still timed out after the
module was removed. Measured per-module times (`notes/build-times.md`): here the build is serial, OddWeirdPlans takes 471 s
and the Palomar chain alone ≈ 990 s. `SubsetSum*` + `OddWeirdPlans` moved to the non-default lib `ErdosResearchExtra`
(built explicitly by the Lean CI), and `Solution.lean` imports only what it needs. Clean serial `lake build` now OK in 1065 s. **New research Lean goes into
`ErdosResearchExtra.lean`, not the root.**

## Session 61 (2026-11-23, 03:46–~05:15 UTC): read + faster Palomar build (no owf run)

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): **roots 3^17 (00:43 UTC) and 3^18 (03:38 UTC) DONE**, nfail 0
  ⇒ finished roots v_3 ∈ {1..18}. owf-0 on 3^20, owf-1 on 3^19. `omega6-2.ck.gz` 5265 → 9524 lines (228 KB); checked: gzip -t
  OK, 0 duplicates with the frozen file, old file is a byte-exact prefix, only tuple characters.
- No #470 Lean this session. The time went to the build margin (card #156), see `notes/build-times.md` and
  `notes/erdos-1052.md` session 61.
- **Next:** unchanged from session 60 (`read` first; then measure a reflective leaf in Python; cheap certificates for
  abundant 5-prime nodes). Remaining roots grow ≈ 90M nodes each (17, 18), ≈ 3 h per root per worker.

## Session 62 (2026-11-23, 05:37–~06:10 UTC): read; cheap Lean leaf for ABUNDANT 5-prime nodes (no owf run)

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): no new root finished (finished roots v_3 ∈ {1..18}).
  owf-0 on 3^20 (log at (5,14),(19,8)), owf-1 on 3^19 (log at (5,23),(17,5)). `omega6-2.ck.gz` 9524 → 10513 lines (254 KB),
  frozen prefix OK, 0 dropped lines.
- **Measured first (Python, new `scripts/abundant_greedy_probe.py CASES [SEED]`):** abundant 5-prime prefixes shaped like the
  open roots (3^E, E ∈ {17..30}; the last prime is random below the abundance threshold), plus the real node
  `3^18·5^17·19^2·97^3·2647` from session 60. A certificate is a strictly decreasing list of proper divisors of N summing to N.
  Plain greedy (largest first) gives 177/200. Greedy until the remainder is ≤ 2^20, then an exact big-int-bitset subset sum over
  the unused divisors, gives **500/500** (seeds 7 and 11), with 153 elements on average and at most 585. Every list is asserted
  (sum, distinct, proper divisor). The sample is not the search's real distribution, so this is indicative only.
- **Lean (no sorry/native_decide; in `ErdosResearchExtra`, NOT the default build):** new `ErdosResearch/OddWeirdAbundantLeaf.lean`:
  `ppOK n l` (Bool: decreasing, each `d < n ∧ n % d = 0`, sum = n; only GMP arithmetic, no divisor enumeration of n),
  `pseudoperfect_of_ppOK`, and the instance **`pseudoperfect_real_abundant_node`** (241-element list) with
  `not_weird_of_real_abundant_node_dvd` (no multiple of `3^18·5^17·19^2·97^3·2647` is weird). The module compiles in ≈ 20 s
  (the `decide +kernel` is instant). The list was pasted from `python3 -I scripts/abundant_greedy_probe.py 1 7 emit` (wrapped to 96 chars).
- Consequence for a Lean ω = 6 route: abundant nodes are cheap leaves (milliseconds each). The expensive ones are still the
  deficient nodes (plan decider, minutes per node in the kernel; session 60).
- **Next:** (1) `read` first; alert Pablo on exit 5. (2) Measure, in Python, a reflective `chk`-style checker for one small
  sub-root, with `ppOK` (abundant) and the plan decider (deficient) as leaves. Count the leaves and estimate the kernel cost of
  `gapCertM` per deficient leaf; if that is minutes, look for a cheaper deficient leaf (e.g. reuse one base interval across
  the sibling last primes). NEVER run owf in a session.

## Session 63 (2026-11-23, 07:03–~07:50 UTC): one certificate per 4-prime sub-tree (no owf run)

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): no new root finished (finished roots v_3 ∈ {1..18}).
  owf-0 on 3^20 (log at (5,20),(17,12)), owf-1 on 3^19 (log at (5,27),(17,1)) at 07:48. `omega6-2.ck.gz` 10513 → 11278 lines,
  frozen prefix OK, 0 dropped lines. Board unchanged; Palomar files unchanged.
- **Measured (Python, new `scripts/subroot_leaf_probe.py PREFIX4 LIMB MAXLEAVES REPO`):** replays only the SHAPE of the last
  two levels of `search1`/`family` below a fixed deficient 4-prime prefix (same bounds and exponent loop; every pp test is
  assumed to pass, so it decides nothing and is not the search). Census of the leaves a Lean checker would need:
  `3^20·5^18·19^4·97^3` (from owf-0's log): 1112 abundant + 1262 deficient 5-prime leaves (the 5th prime runs over every
  prime up to qtop ≈ 9179, then beyond); `3^18·5^17·19^2·97^3`: 521 + 566; `3^19·5^25·29^7·73`: 0 + 13.
  With session 60's per-leaf instances (minutes each) that is days per 4-prime prefix: per-leaf certificates are hopeless.
- **Speed fix in the probe:** `allq` (raise_steps_plan.py) loops over every q < σ/(2n−σ), which is ~10^7–10^8 for
  near-perfect leaves (session 60's "never-ending q loop"). `allq_fast` gives the same truth value in closed form (every
  condition is linear in q, so the good q form an interval; scan only for the first prime outside it). Checked equal to
  `allq` on 20000 random inputs (`CHECKALLQ=1`). multi_plan then decides all 1262 deficient leaves above in 31 s.
- **Key finding (`UNIFORM=1`):** all sibling leaves use the same plan shape (base 855, step 97, then the 5th prime q, then
  raises of 3, 5, 19). Reordering — certify the 4-prime prefix M4 ONCE (`IntervalGap M4 S4 c g` by base+steps+raises), then
  the prime-power step by q (conditions `q g + 2c ≤ S4 + 1`, `M4 + 2c ≤ (q+1) S4 + 1`, valid for every exponent) — decides
  EVERY leaf: abundant leaves by `c ≤ M5 ≤ ∑D(M5) − c` (pseudoperfect), deficient ones by the last-prime test (`allq`),
  and (`STARS=1`) the 6th prime with exponent ≥ 2 by a second step + interval test. Result: 4 hand-picked prefixes + 40
  random deficient 4-prime prefixes shaped like the open roots (seed 63; 2623 leaves): **44/44 uniform, 0 failing leaves**;
  with STARS on 18 of them, 18/18 (≈ 200 star leaves). Indicative only: the random prefixes are not the search's distribution.
- **Lean (in `ErdosResearchExtra`, NOT the default build; no sorry/native_decide; standard axioms; module ≈ 15 s):** new
  `ErdosResearch/SubsetSumUniform.lean`: `intervalGap_mul_prime_pow` (IntervalGap survives n ↦ n q^e for every e),
  `pseudoperfect_mul_prime_pow_of_intervalGap` (abundant leaf), `not_weird_mul_prime_pow_mul_prime_of_intervalGap`
  (deficient leaf, 6th prime r^1), `pseudoperfect_star_of_intervalGap` (6th prime r^f). These are the generic
  ingredients; q, e, r stay symbolic, so one sub-tree = one kernel certificate of M4 + inequalities in q.
  Full `lake build` OK (9066 jobs), `lake build ErdosResearchExtra` OK (9065), check-lean-sources OK. Elementary; new only
  as a formalisation.
- **Range lemma (Lean, same module):** `pseudoperfect_mul_prime_of_range`: the abundant-leaf conditions are linear in q, so
  four inequalities at the ends q₀, q₁ give "n q pseudoperfect for EVERY prime q ∈ [q₀, q₁], q ∤ n" with no per-prime work.
  Python check: for `3^20·5^18·19^4·97^3` with (c, g) = (57, 2), all 1112 abundant leaves (q = 101 … 9173) satisfy the four
  end conditions; same for `3^18·5^17·19^2·97^3` (521 leaves, q = 101 … 3931). So the abundant half of a sub-tree is ONE
  lemma application once `IntervalGap M4` is certified.
- **Not done / open:** (a) the side conditions per leaf are still numeric (q, e, r concrete); to get ONE theorem per sub-tree
  they must be proved for all primes q in a range at once (they are linear in q for fixed e except the `allq` part, which
  is linear in r for fixed q, e) — or checked by a reflective loop over the leaves (cheap: only GMP arithmetic, no divisors).
  (b) the per-prefix certificate of M4 still needs `gapCertM` on cofactors with thousands of divisors (session 60: minutes).
  (c) Region nodes (exponent "≥ e") of the search are not modelled separately; the probe takes each exact exponent.
- **Next:** (1) `read` first; alert Pablo on exit 5. (2) A reflective `subtreeOK M4 S4 c g` that runs the j = 2 loop of the
  search (primes q by a cheap primality-free stride, exponent loop) and only checks the linear side conditions, with a
  soundness proof built on the four session-63 lemmas; time it in the kernel on `3^1·5^2·11·13` (16 leaves), then on
  `3^18·5^17·19^2·97^3` (1087 leaves). (3) Measure how many distinct M4 certificates one root needs (= number of 4-prime
  prefixes with room for 2 primes). NEVER run owf in a session.

## Session 64 (2026-11-23, 08:42–~10:15 UTC): one certificate per 3-prime sub-tree; certificate count per root (no owf run)

- `sh scripts/owf-queue.sh read` (twice, exit 0, no FOUND/CLOSED/ERROR): **root 3^19 DONE** (nfail 0) ⇒ finished roots v_3 ∈ {1..19}.
  owf-0 on 3^20 (log at (5,24),(17,12)), owf-1 on 3^21 (log at (5,9),(17,18)) at 09:39. `omega6-2.ck.gz` 11278 → 13054 lines,
  frozen prefix OK, 0 dropped lines. Board/Palomar unchanged. No Lean changes this session.
- **How many M4 certificates per root (session 63 Next (3)):** new `scripts/m4_count_probe.py E SAMPLE SEED CK.gz…` takes the
  depth-3 checkpoint keys of root 3^E and replays only the SHAPE of `search1`/`family` below each (pp tests assumed; finished
  roots have nfail 0, so this is the real control flow; it decides and writes nothing). Root 3^16: 2554 depth-3 keys;
  252 keys replayed (stopped by me) give 18618 four-prime prefixes with j = 2 ⇒ **≈ 1.9·10^5 M4 certificates per root** (upper
  estimate: region and exact keys share subtrees). At ≥ seconds of kernel time each, that is days per root: per-M4 certificates
  are too many.
- **Key finding: certify the 3-prime prefix M3 instead.** `scripts/subroot_leaf_probe.py` has a new `J=3` mode (prefix with 3
  primes; every extra prime of a leaf is a prime-power step with the same (c, g), i.e. `stepsOK` from SubsetSumSteps; `J=2`
  unchanged, re-checked on session 63's prefixes: 16 and 1087 leaves, 0 failing). With `UNIFORM=1 STARS=1`, ONE
  `IntervalGap M3` (small base ≤ 10^6, then raises only; no steps needed) decides every leaf of the 3-prime sub-tree:
  root 3^16 (7 prefixes = the sample of the count probe): 7/7, e.g. `3^16·5^11·19^8` 28475 leaves + 2077 stars,
  `3^16·5^3·17^5` 68572 leaves + 4539 stars, **0 failing**. Roots 3^17/3^18 (14 random checkpoint prefixes, seed 641):
  12/12 that finished, 0 failing (up to 28062 leaves); 2 (`3^18·5^16·17^11`, `3^18·5^13·17^10`, ≈ 155k leaves) did not
  finish the Python check in 300 s; rerun with more time: both pass, 155277 leaves + 9976 stars and 154288 + 9663 stars,
  plan (283, 6, base 21675, raises 3, 5, 17), **0 failing** (≈ 6 min each). So 14/14 random prefixes pass.
  Plans are tiny: (c, g) ∈ {(23,2), (37,2), (57,2), (68,2), (79,3), (283,6), (899,3)}, bases 819 … 22743.
  ⇒ ≈ 2.5k certificates per root (the depth-3 keys), each a small base bitset + 2–3 raises, ≈ 75× fewer than M4.
- **Lean side:** nothing new needed for one leaf: `IntervalGap M3` + `stepsOK c g M3 S3 [(p,e),(q,f)]` (SubsetSumSteps) +
  `not_weird_mul_prime_of_intervalGap` / the interval test already compose. 2-prime prefixes (`J=4`, `3^16·5^9`): the
  Python enumeration did not finish in 580 s, so this was not measured.
- **Honest gap (unchanged):** the leaf certificates are the cheap part. A Lean replay of a root still needs a reflective checker
  proving that the search's ENUMERATION covers every ω = 6 odd abundant number in the sub-tree (the chk-style soundness of
  sessions 4/10, with bounds as in `search1`/`family`, the star loop and region nodes). That is the main remaining work.
- **Next:** (1) `read` first; alert Pablo on exit 5. (2) Reflective `subtreeOK3 M3 S3 c g j q0 un ud` in ErdosResearchExtra:
  runs the j = 3 → 1 loops of `search1`/`family` with `stepsOK` and the leaf tests as the only checks (no primality: odd
  stride, steps are sound for composites? NO, `intervalGap_mul_prime_pow` needs q prime; so either test primality with a cheap
  kernel certificate or prove a composite-q variant); soundness from SubsetSumSteps/Uniform. Measure it first in Python on
  `3^17·5^2·43^2` (20 leaves) and `3^18·7^13·19^8` (53 leaves). NEVER run owf in a session.

## Session 67 (2026-11-23, 12:48–~13:40 UTC): no primality certificates needed in a reflective checker (no owf run)

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): no new root (finished roots v_3 ∈ {1..19}). owf-0 on 3^20
  (103.0M nodes, log at (5,29),(17,11)), owf-1 on 3^21 (61.4M nodes, log at (5,18),(17,14)). `omega6-2.ck.gz` 13054 → 14144
  lines, frozen prefix OK, 0 dropped lines. Board: #143/#156 open, no reply. Palomar files unchanged.
- **Resolves session 64's open point** ("steps need q prime: certify primality or prove a composite-q variant?"): neither is needed.
  A checker that runs over EVERY odd q and skips q only when a cheap test PROVES q composite covers all primes. The extra
  composites are decided too, which is sound and only costs time; a composite that fails a check would need a factor hint. The test is one gcd with a primorial P:
  skip iff `gcd q P ≠ 1 ∧ ¬ q ∣ P`. Lean (ErdosResearchExtra, not the default build; no sorry/native_decide; standard axioms;
  ≈ 12 s): new `ErdosResearch/PrimeSkip.lean`, `not_prime_of_skip` (valid for ANY P), Boolean `skipB`, `prime_imp_not_skipB`.
- **Measured (Python, `COMPOSITE=W` in `scripts/subroot_leaf_probe.py`; `cand()` = "odd, coprime to the odd primes ≤ W, and
  coprime to the prefix" replaces `isprime` in the enumeration, the region loop and the leaf tests; default unchanged):**

  | prefix (J=3) | W | leaves (prime-only run) | leaves | failing |
  |---|---|---|---|---|
  | `3^17·5^2·43^2` | 0 | 20 | 50 | 16 (at composites such as 49) |
  | same | 7 / 30 | 20 | 20 / 20 | 0 / 0 |
  | `3^18·7^13·19^8` | 7 / 30 / 100 | 53 | 63 / 53 / 53 | 0 |
  | `3^16·5^11·19^8` | 30 | 28475 (+2077 stars) | 36103 | 5026 (all at composites, e.g. 4661 = 59·79) |
  | same | 100 | 28475 | 29158 | 532 (all at composites ≥ 101², e.g. 10201, 10403) |
  | same | **1000** | 28475 | **28475** | **0** (2079 stars: 2 harmless composites) |

  Two effects show up for small W. First, a composite q fails a leaf test (a spurious failure, which a hint can fix). Second, the
  `family` region loop returns False on a composite, so the search drops to exact exponents and the tree grows. With W = 1000,
  composites appear only from 1009² ≈ 10^6, and the enumeration is exactly the prime one. In Lean this is a single GMP gcd
  with a ≈ 1400-bit primorial per q, so it is cheap.
  | `3^18·5^16·17^11` | −1 (primes) | — | 154288 (+9663 stars) | 0 |
  | same | **1000** | 154288 | 154299 (+9703 stars) | **0** (11 + 40 composites, all pass) |

  (Correction to session 64: 154288 + 9663 stars belongs to `3^18·5^16·17^11`. The 155277 + 9976 pair belongs to
  `3^18·5^13·17^10`, so session 64 swapped the two.) This is indicative only: it covers 4 prefixes, it replays the shape
  with pp tests assumed, and it is not the search.
- **Next:** (1) `read` first, and alert Pablo on exit 5. (2) Reflective `subtreeOK3` in ErdosResearchExtra: the `search1`/`family` loops
  below a 3-prime prefix with `skipB q P₁₀₀₀` as the only primality device, `stepsOK`-style steps and the leaf tests; its
  soundness rests on `prime_imp_not_skipB` and SubsetSumSteps/Uniform. Start with `3^17·5^2·43^2` (20 leaves) and time it in the kernel.
  (3) Add a hint list (composites to skip, each with a factor) in case a larger q range ever shows a composite failure.
  NEVER run owf in a session.

## Session 68 (2026-11-23, 14:21–~14:50 UTC): first layer of the reflective checker (loop + tail) in Lean (no owf run)

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): **root 3^20 DONE** (13:47 UTC, 109.6M nodes, nfail 0), so the
  finished roots are v_3 ∈ {1..20}. owf-0 is on 3^22 (22.6M nodes), owf-1 on 3^21 (75.4M nodes). `omega6-2.ck.gz` 14144 → 15890 lines
  (392 KB), frozen prefix OK, 0 duplicates; `omega6-roots.txt` gains root 20. Palomar files unchanged.
- **New `ErdosResearch/SubsetSumFifthLoop.lean`** (ErdosResearchExtra only, not the default build; ≈ 25–38 s; no sorry/native_decide;
  axioms propext/choice/Quot.sound; check-lean-sources OK; Extra build OK, 9067 jobs; default build OK, 9066 jobs):
  - `leafOK n S c g e q` (Boolean): the prime-power step conditions for `q`, then either the abundant interval test for `n q^e`
    or `lastOK` for `n q^e`, with `B = (N + S')/(N − S') + 1`. `not_weird_of_leafOK`: under `IntervalGap n S c g`, no `n q^e r`
    is weird (`r` prime, `r ∤ n q^e`). The abundant case goes through `Nat.Pseudoperfect.of_dvd`.
  - `qLoop P n S c g e q₀ k`: every odd `q` from `q₀` (`k` values), skipping `skipB q P` (proven composite) and `q ∣ n`.
    `not_weird_of_qLoop`: sound for every prime `q` in the range. **No primality is proved anywhere** (session 67 idea, now used).
  - `ppSum_exact'` (closed form σ(n q^e)(q − 1) + σ(n) = σ(n) q^(e+1), no subtraction) and **`not_weird_tail`**: if
    `σ(n)(Q + 1) ≤ 2n(Q − 1)`, then no `n q^e r` with primes `q, r ≥ Q` is abundant, for EVERY `e`. This is the region bound
    that closes the loop.
  - Instance **`not_weird_late_prefix_mul_mul`**: for `n = 3^3·11·13^10·17^2·23` (IntervalGap from `cert_late`, c = 2295, g = 5):
    for all primes `q < r` with q odd, q ∤ n, r ∤ n q, `n q r` is not weird. The loop covers q < 71 (k = 33, ~1 s) and the tail
    covers Q = 71 (σ/n ≈ 1.9408). That is a whole two-prime family (exponent 1 for q) from ONE certificate. Elementary; new only
    as a formalisation.
- **Kernel timings** (`P1000` = product of the odd primes ≤ 1000, 1379 bits): `qLoop` over 50 q took 1.5 s; over 500 q (q < 1005)
  it took 9.3 s with e = 1 and 17.4 s with e = 3. That is ≈ 18–35 ms per q, dominated by the `lastOK` ranges (Σ B ≈ 15k).
  Python simulation (`/tmp`, throwaway): all 500 q pass for e = 1, 2, 3.
- **Failed (minor):** a parity proof via `.elim` on an implication; q = 2 does not divide an odd n, so the instance needs `q ≠ 2`.
- **Next:** (1) `read` first (alert Pablo on exit 5; on CLOSED, start the paper task with the literature check first). (2) The loop
  over the exponent e of q: `not_weird_tail` already covers every e for q ≥ Q. For q < Q, either a per-e loop up to the point where
  `n q^e` stops changing the regime (ratio → σ(n)/n · q/(q−1)), or a region lemma for e ≥ e₀ like the search's (exponent region
  `x ≥ e`). (3) One level up: loop over the 4th prime with an `IntervalGap` step for each (`intervalGap_mul_prime_pow`), so a
  3-prime prefix gets ONE certificate (`subtreeOK3`), timed on `3^17·5^2·43^2`. (4) Lean `lastOK` is the hot spot: replace the
  `List.range B` scan by the closed form of session 63 (`allq_fast`) if instances get slow. NEVER run owf in a session.

## Session 69 (2026-11-23, 15:54–~16:15 UTC): the exponent loop, a whole n·q^e·r family in Lean (no owf run)

- `sh scripts/owf-queue.sh read` (exit 0, no FOUND/CLOSED/ERROR): no new root (v_3 ∈ {1..20} done). owf-0 is on 3^22 (43.6M nodes),
  owf-1 on 3^21 (87.0M). `omega6-2.ck.gz` 15890 → 16506 lines (410 KB), frozen prefix OK. Palomar unchanged.
- **New `ErdosResearch/SubsetSumExpLoop.lean`** (ErdosResearchExtra only; ≈ 43 s; no sorry/native_decide; axioms
  propext/choice/Quot.sound; check-lean-sources OK; Extra OK, 9068 jobs; default OK, 9066 jobs):
  - `abOK_succ` / `abOK_of_le`: the abundant interval test for `n q^e` is **monotone in e** (the step conditions do not depend
    on e). So one success covers every larger exponent.
  - `eLoop` (with `leafOK` before stopping) and `qeLoop` (over odd q, `skipB`): sound for EVERY e ≥ 1.
  - `not_abundant_limit`: if σ(n) q (r+1) ≤ 2n(q−1) r, then `n q^e r` is not abundant for any e. `limit_mono`: the condition is
    monotone in r.
  - `eLoop0` (exponent loop for `n q^e` itself: deficient until the abundant test holds), `rLoop` (for fixed q: r from q+2,
    stop at the first r where the limit holds; otherwise IntervalGap for `n r` by one step, then `eLoop0` on q), `pqLoop` (over q).
  - Instance **`not_weird_late_prefix_mul_pow_mul_all`**: for n = 3^3·11·13^10·17^2·23, all primes q < r with q odd, q, r ∤ n, and
    **every exponent e ≥ 1**, `n q^e r` is not weird. There are three ranges: q < 35 by `qeLoop` (σ(n)/n·(q+1)/q ≥ 2, already
    abundant at e = 1), 37 ≤ q < 71 by `pqLoop` (n q^e is deficient for every e; Python: 143 prime pairs, max e = 3), and q ≥ 71
    by `not_weird_tail`. Kernel: ~10 s for both loops. Session 68 had e = 1 only.
- **Failed (minor):** `pqLoop` from q = 35 is false: 35 = 5·7 divides P1000, so `skipB` does not skip it, and its r loop needs
  > 200 steps (R ≈ 940). Fix: start at 37 and prove q ≠ 35 from primality. Also, in `not_abundant_limit` I first did
  `rw [pow_succ]` after `set`, which left `(q'+2)^e` unfolded.
- Elementary; new only as a formalisation. Not a new result on #470.
- **Next:** (1) `read` first (alert Pablo on exit 5; on CLOSED, start the paper task with the literature check first). (2) One level
  up: `subtreeOK3`, i.e. a loop over the 4th prime p with exponent f, an `IntervalGap` step for each `n p^f`, then the
  `qeLoop`/`pqLoop`/tail block from this session as the leaf. Exponent-f regions work the same way (abundant monotone,
  limit-deficient pairs). Time it on `3^17·5^2·43^2`. (3) If a block gets slow, use a cheaper `lastOK` (session 63's closed form).
  NEVER run owf in a session.

## Session 72 (2026-11-23, 23:00 UTC): v2 workers not deployed, so nothing to read (no owf run, no Lean)

- `sh scripts/owf-queue.sh read` returned **exit 8**: `/lean/state/owf/v2` does not exist. Per the standing rule: stop and tell
  Pablo → board card **#175**.
- Read-only look at `/lean/state/owf` (generation 1, which had the parity bug): the old workers are **still running**
  (owf-0 on 3^22, at (5,28),(17,13); owf-1 on 3^23, at (5,19),(17,11); omega6.ck modified 22:59). Roots 21 DONE at
  18:54 (skip 110). None of this is evidence (see `notes/omega6-invalidated.md`). The pgal side of session 71 (replicas 0,
  new image from main f1cfed4, OWF_FIRST=1, OWF_GEN=v2, replicas 2) has not been done yet. It is outside this repo.
- Decision: no repo data changes (there is no v2 data to export), and no new Lean, given the short session and the
  pending redeploy.
- **Next:** `read`. If it still gives exit 8, check card #175 and continue with Lean `subtreeOK3` (session 69 "Next", item 2),
  which does not depend on the workers. If it gives exit 0, commit `notes/data/omega6-v2.ck.gz` and `omega6-v2-roots.txt`.
  Alert Pablo on exit 5. NEVER run owf in a session.

## Session 73 (2026-11-23/24, 23:59–~00:40 UTC): `subtreeOK3` in Lean, general form (no owf run)

- `sh scripts/owf-queue.sh read` → **exit 8** again (`/lean/state/owf/v2` missing). Commented on card **#175**; no owf, no
  cluster changes, no data changes.
- New `ErdosResearch/SubsetSumBlock.lean` (ErdosResearchExtra only; no sorry/native_decide; axioms propext/choice/Quot.sound;
  module 97 s, no warnings; Extra OK 9069 jobs, default `lake build` OK 9066 jobs; check-lean-sources OK):
  - `qBlock`: ONE loop over odd `q`; each `q` passes `eLoop` (abundant from some exponent on) OR `rLoop` (prefix `n r`, then
    the exponent of `q`). This replaces session 69's three hand-picked ranges (the composite 35 just needs `rLoop` fuel 2000).
  - `blockOK` + `not_weird_of_blockOK`: `qBlock` below `Q = q₀ + 2k` and `not_weird_tail` at `Q`. For all primes `q < r`
    (`q` odd, `q ≥ q₀`, `q, r ∤ n`) and every `e ≥ 1`: `n q^e r` is not weird.
  - `fLoop` (exponent `f` of the previous prime `p`, adaptive: stop at the first `f` where `n p^f` is abundant with an interval,
    monotone by `abOK_of_le`; before that, `blockOK` for `n p^f` from `q = p + 2`), `pLoop` (odd `p`, `skipB`),
    `not_weird_ptail` (three-prime region bound: `σ(n) Q (Q+1) ≤ 2 n (Q−1)²` ⇒ no `n p^f q^e r` with primes `Q ≤ p < q, r`
    is weird; uses `p/(p−1) ≤ Q/(Q−1)` and then `not_weird_tail` on `n p^f`).
  - **`not_weird_of_subOK`**: under `IntervalGap n S c g` and the Boolean `subOK`, for all primes `p < q < r` (`p` odd,
    `p ≥ p₀`, none dividing `n`) and all `f, e ≥ 1`, `n p^f q^e r` is not weird. This is the soundness of `subtreeOK3`.
    **Not covered:** the last prime squared or higher (`r^h`, `h ≥ 2`, the "stars"), and `p` whose `n p^f` stays deficient
    for every `f` (then `fLoop` runs out of fuel and returns `false`, which is sound but incomplete).
  - Instance `not_weird_late_prefix_block`: session 69's family from ONE `decide +kernel` on `blockOK` (`q` from 5 to 71,
    `K = 40`, `Kr = 2000`).
- **Failed / not done:** no `subOK` instance. `#eval` of `fLoop` on the late prefix (`p = 37`, `Kq = 100`, `Kr = 2000`) did
  not finish in 400 s (interpreted). Reason: for `p` just past the abundance threshold, `σ(n p)/(n p) ≈ 1.99`, so the
  `q`-tail needs `Q` in the hundreds and every `q` below runs `rLoop` with large fuel. The late prefix (5 primes) is also not
  what the search needs (3-prime prefixes `M3`).
- Elementary; new only as a formalisation. Not a new result on #470.
- **Next:** (1) `read` (exit 8 ⇒ check #175; exit 0 ⇒ commit `omega6-v2.ck.gz` + `omega6-v2-roots.txt`; exit 5 ⇒ alert Pablo).
  (2) Measure `fLoop` cost in Python first (port `eLoop`/`rLoop`/`lastOK`, or reuse `scripts/subroot_leaf_probe.py` counts):
  how many `(p, f, q)` and `r` steps per 3-prime prefix. (3) Cheaper `rLoop`: replace the `r` loop by the closed limit bound
  (`allq_fast`, session 63) so that `rLoop` does not iterate r one by one. (4) Stars (`r^h`, `h ≥ 2`): a fourth layer, or
  `pseudoperfect_star_of_intervalGap`. (5) IntervalGap for a real `M3` (`3^17·5^2·43^2`) via `late_cert_gen.py`, then a `subOK`
  instance. NEVER run owf in a session.

## Session 74 (2026-11-24, 01:25–~02:30 UTC): `subOK` measured on real prefixes; the limit-deficient gap; staircase decider (no owf run)

- `sh scripts/owf-queue.sh read` → **exit 8** again (`/lean/state/owf/v2` missing). Comment on card **#175**. No owf, no cluster,
  no data changes. Palomar: done since session 18, unchanged.
- New `scripts/subok_cost_probe.py` (Python): exact port of session 73's Booleans (`subOK`/`pLoop`/`fLoop`/`blockOK`/`qBlock`/
  `eLoop`/`rLoop`/`eLoop0`/`leafOK`/`lastOK`, same short-circuit order) with kernel-work counters. `lastOK` in closed form
  (`SELFTEST=1`: 20000 random cases, 0 mismatches vs. the literal loop). It reproduces `blockOK_late_prefix = true`
  (91k `lastOK` q-steps, ~2.2k loop iterations). `--plan 'p^e*…' LIMB` takes (c, g) for a real prefix from session 64's `plan4`.
- **Findings on `subOK` (session 73):**
  1. `skipB q P1000` does NOT skip squarefree composites whose prime factors all divide `P1000` (15, 21, 35, 533 = 13·41, …),
     because `P % q = 0`. On the late prefix, `p = 35` fails at `q = 533`. Fix: also skip when some small `s < q` divides `q`
     (`SKIP=small`, same results as an exact primality oracle). Lean: `skipS` + `prime_imp_not_skipS` (below).
  2. **Main gap:** a prime `p` is *limit-deficient* when `σ(n) p ≤ 2 n (p − 1)`; then `n p^f` is deficient for EVERY `f`, so
     `fLoop` never stops (fuel ⇒ false). On real 3-prime prefixes this is almost every `p`: `3^17·5^2·43^2` (σ/n = 1.904,
     c = 37, g = 2, three-prime tail Q = 63) has p ∈ {47, 53, 59, 61}, all four limit-deficient, all `ffuel`. So `subOK` as
     written covers essentially nothing in the search.
  3. Small bases (3·5·7, 3·5·11, …) also fail `stepOK` (p·g + 2c > S + 1). This is an artefact of tiny S; real prefixes have S ≈ 10^12+.
- New `scripts/plimit_probe.py` (Python): a **staircase decider** for the sub-tree below a prefix (all primes p < q < r, all
  f, e ≥ 1, `r^1`; stars still excluded). Tools: (a) abundant with interval via the IntervalGap chain n → p^f → q^e (→ r),
  which is an up-set in (f, e) because the excess grows (A(f+1) = p·A(f) + σ(m)); (b) **limit strips**: `σ(m) p ≤ 2 m (p − 1)` ⇒
  `m p^f` not abundant for every f (a whole row/column); with a free r it bounds r (`not_abundant_limit`); (c) `lastOK` at
  deficient corner points with a free r. Per (p, q): the pair limit `σ(n)/n · p/(p−1) · q/(q−1)` ≤ 2 ⇒ r is bounded and each
  (p, q, r) is a 2-D staircase; > 2 ⇒ 2-D staircase with free r. Non-limit-deficient p use the exponent loop (like `fLoop`)
  with a q-level decider (q limit-deficient ⇒ r bounded plus a 1-D line in e; otherwise an e-loop with `lastOK` points).
  - `3^17·5^2·43^2`: **all 4 p closed**; work 4 exact points, 9 strips, 38 triples (< 0.1 s).
    **Brute-force cross-check** (`scripts/plimit_bruteforce.py`; p ≤ 61, q < 400, f, e ≤ 8, r < 4000; 12.4M points, 3710 abundant): **0 uncovered** (every
    abundant point has its own interval certificate, or its r-free prefix is certified by abOK/lastOK).
  - `3^18·7^13·19^8` (σ/n = 1.847, c = 56, g = 3): all 4 p closed, but 57947 exact points and 153k r-steps (3 s in Python):
    too many for one `decide +kernel`, unless the points get cheaper (most are 1-D lines in a strip, `rsteps` dominates).
  - Near-perfect prefixes `3^16·5^11·19^8` (σ/n = 1.979) and `3^18·5^16·17^11` (σ/n = 1.992): the first 16 (resp. 40) p are
    trivial (n·p is already abundant with an interval at f = 1), but the first limit-deficient p (97, resp. 257, thresholds
    95.9999 and 255.9999: the Fermat family of session 70) did not finish in 15 min (resp. ~10 min, killed): the pair region
    runs q into the thousands, with a free r. These are exactly the configurations that make the real search slow too.
  - **`FASTSTRIP=1` (swapped loops in the strips with free r):** for each f, with M = m p^f deficient, σ = σ(M), D = 2M − σ:
    M r is abundant ⇔ r D < σ, and certified (abOK of M r) ⇔ stepOK and r D ≤ σ − c. Both are r-intervals (closed form, cf.
    `pseudoperfect_mul_prime_of_range`, session 63), and certification is monotone in f, so stop at the first f where every
    prime r < R is certified. `3^18·7^13·19^8`: **57947 exact points → 32 f-steps, and ≤ 12 window r (0 < excess < c)** to test one
    by one; same result (all p closed). `3^17·5^2·43^2` unchanged (4 points). Final version: no list of primes r; per f only
    the interval ends (`cert_lo`, `cert_hi` = min((σ − c)/D, (S + 1 − 2c)/g), `ab_hi` = (σ − 1)/D) plus the window
    (cert_hi, ab_hi] scanned for primes; stop when cert_hi ≥ the largest prime r < R. `3^18·7^13·19^8`: 32 f-steps, **0 window
    primes**, 0.0 s.
  - Near-boundary `3^16·5^11·19^8`, p = 97 (ρ_p = σ(n)/n · 97/96 = 1.99978): two-prime tail Q = 18429, 2085 q, 1117 with pair
    limit > 2. With the closed-form strips, **all 1117 free-r staircases pass** (q up to 9209; every q takes ≤ 0.01 s).
    The first q with pair limit ≤ 2 (q = 9221, L2 = 1.99999986) has an r bound R ≈ 1.4·10^7, i.e. ~10^6 separate (p, q, r)
    staircases: **not feasible as written**. Fix (not done): the same swap one level up: for bounded r, run the (f, e)
    staircase with closed-form r-ranges per point (abundant ⇔ r < σ/D, certified ⇔ r ≤ (σ − c)/D), target "every prime
    r < R certified". A 5-min run confirms it: through q = 9209 quickly, then no progress on q = 9221.
  Indicative only (Python, few prefixes; brute force only on the first one).
- New `ErdosResearch/SubsetSumStrip.lean` (ErdosResearchExtra only; no sorry/native_decide): `not_abundant_of_limit` (the strip
  lemma: `σ(m) p ≤ 2 m (p − 1)`, `p ∤ m` ⇒ `m p^f` not abundant for all f) and `skipS`/`prime_imp_not_skipS` (small-divisor
  composite test). Elementary; new only as a formalisation.
- **Not done / failed:** no Lean staircase checker yet. With bounded r near the boundary (q = 9221 for p = 97 above), the probe
  makes one staircase per r (~10^6) and does not finish. First version of the probe: an unbounded q loop for p that are not
  limit-deficient (fixed: exponent loop), and an r list built by trial division up to 1.7·10^7 (fixed: closed form).
- **Next:** (1) `read` (exit 8 ⇒ #175; exit 0 ⇒ commit `omega6-v2.ck.gz` + `omega6-v2-roots.txt`; exit 5 ⇒ alert).
  (2) Python: bounded-r triples by the same swap: an (f, e) staircase with closed-form r-ranges per point, target "every prime
  r < R certified" (rows/columns whose r-limit stays below R are strips again). Then `3^16·5^11·19^8` in full, and the
  Fermat-type `3^18·5^16·17^11` (p = 257). Brute-force `3^18·7^13·19^8` as was done for the first prefix.
  (3) Count how many 3-prime prefixes per root are "easy" (like 3^17·5^2·43^2 and 3^18·7^13·19^8) vs near-boundary.
  (4) Lean: `stairOK` with soundness from `not_abundant_of_limit`, `not_abundant_limit`, `abOK_of_le` (in both exponents;
  needs `abOK` monotone in an exponent that is not the last, i.e. a commuted chain), the range lemma
  `pseudoperfect_mul_prime_of_range` for the strips, `lastOK`; and `skipB || skipS` in the loops. NEVER run owf in a session.
- **Verification of Extra (review follow-up, 2026-11-24 ~02:50 UTC):** the default `lake build` does NOT compile
  `SubsetSumStrip` (only `ErdosResearchExtra.lean` imports it), so it was checked on the Extra target:
  `/opt/lean-locked/bin/lake build ErdosResearchExtra` → rc 0, "Build completed successfully (9070 jobs)"; the module itself,
  elaborated from scratch with `lake env lean ErdosResearch/SubsetSumStrip.lean` → rc 0, no errors and no warnings (27 s), against
  Lean v4.35.0 + Mathlib v4.35.0. `#print axioms`: `not_abundant_of_limit` = [propext, Classical.choice, Quot.sound],
  `prime_imp_not_skipS` = [propext, Quot.sound]. No sorry/native_decide. The GitHub CI builds Extra in the lean.yml step
  "Build non-default research modules" (`lake build ErdosResearchExtra`); that run is what certifies this PR.

## Session 75 (2026-11-24, 03:51–~04:45 UTC): bounded-r pairs by one staircase; real-prefix census; closed-form `lastOKR` (no owf run)

- `sh scripts/owf-queue.sh read` → **exit 8** again (`/lean/state/owf/v2` missing). Comment on card **#175** (the old generation-1
  workers, with the parity bug, are still running: root 22 DONE 01:48, omega6.ck written 03:51). No owf, no data changes. Palomar
  unchanged (done since session 18).
- **`BOUNDED=1` in `scripts/plimit_probe.py` (`stair_bounded`):** a pair (p, q) with pair limit L2 < 2 is now ONE (f, e) staircase
  for all primes r ∈ (q, R) at once, instead of one staircase per r. Per point M = n p^f q^e (always deficient here): M r abundant
  ⇔ r ≤ (σ−1)/D, certified ⇔ r ∈ [cert_lo, cert_hi] (the closed forms of `strip_fast`); bad r = odd primes not dividing n, found
  with a sieve (`bytearray.find`). Row e only needs r < R_e (its limit bound, `not_abundant_limit`), column f likewise; e* / f* =
  first row/column whose bound exceeds the largest bad r < R; a point where every relevant r is certified ends its line
  (certification is monotone in each exponent); the box [f*, f_row) × [e*, e_col) is checked point by point.
  - Same verdicts as session 74 on `3^17·5^2·43^2` and `3^18·7^13·19^8` (all p closed).
  - **`3^16·5^11·19^8`, p = 97: closed in 0.8 s** (session 74: did not finish, q = 9221 with R ≈ 1.4·10^7). Whole 3-prime
    sub-tree (all 53 p): closed, 2.1 s. **`3^18·5^16·17^11` (Fermat type, p = 257): all 128 p closed, 43 s.**
- New `scripts/plimit_bounded_check.py` (brute-force soundness check of `stair_bounded`: for every pair it closes, every abundant
  n p^f q^e r with f, e ≤ FE and r a bad prime < R must have its own certificate). `3^18·7^13·19^8` FE 8: 8653 abundant, 0
  uncertified; `3^17·5^2·43^2` FE 10: 3710/0; `3^16·5^11·19^8` p = 97 (FE 5, every 10th pair, 300 smallest + 300 largest r):
  926318/0; `3^18·5^16·17^11` p = 257, 263 (FE 4, every 20th pair, RMAX 200): 1390250/0. **Mutation test** (`CG=3e12,2` makes
  certificates fail; a decider forced to answer True): the checker flags 1314/1314, so it can see unsoundness.
- New `scripts/plimit_root_census.py` (read-only): samples REAL exact deficient 3-prime prefixes of a root from the generation-1
  checkpoint (only the prefix SHAPE, which the parity bug does not change; copied read-only to /tmp) and runs the decider (stars still
  excluded). Roots 3^16 / 3^20 / 3^22 have 1846 / 2146 / 2186 such prefixes. Sample 15 each, seed 75, 90 s timeout:
  **41/45 closed within 90 s** (most in 0.5–4 s); the 4 timeouts were rerun without the 90 s cap: `3^16·5^18·17^4` closed (134 s),
  `3^20·5^21·17^7` closed (176 s), `3^20·5^26·17^13` closed (320 s); `3^22·7^11·13^2` did not finish in 900 s, stuck at p = 19: `decide_q` (q limit-deficient
  under a non-limit-deficient p) still iterated r one by one up to R. **Fix:** with `BOUNDED=1` that branch is now `strip_fast`
  (closed-form r-ranges per e, as in session 74's strips) ⇒ `3^22·7^11·13^2` **closed in 1.0 s**; the three test prefixes give the
  same verdicts. Not yet brute-checked: this new use of `strip_fast` in `decide_q` (a throwaway check timed out building a
  sieve up to R; cap R next time).
  **0 failing p in every prefix that finished.** Indicative (Python, sample of 45, stars excluded).
- **Kernel cost:** the slow prefixes are dominated by `lastOK` q-scans (`lastq` = 5.6·10^7 to 1.9·10^9 per prefix), which are
  literal loops in Lean. New `ErdosResearch/SubsetSumLastRange.lean` (ErdosResearchExtra only; no sorry/native_decide; axioms
  propext/Classical.choice/Quot.sound; module 39 s; `lake build ErdosResearchExtra` OK, 9071 jobs; check-lean-sources OK):
  `qCond`, `lastOKR n S c g B lo hi` (the 4 range conditions at the two ends, scan only q < lo and hi < q < B) and
  **`not_weird_mul_prime_of_lastOKR`** (from `pseudoperfect_mul_prime_of_range` + `not_weird_mul_prime_of_intervalGap`).
  Sanity instance: `3^16·5^11·19^8·97^3` with B = 9214 checks two ends and scans nothing. Elementary; new only as a formalisation.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit `omega6-v2.ck.gz` + `omega6-v2-roots.txt`; 5 ⇒ alert). (2) Python: count the kernel
  work with `lastOKR` instead of `lastOK` (scan length = q < lo plus (hi, B)), so the census reports a realistic Lean cost per prefix.
  (3) Stars (r^h, h ≥ 2) in the staircase (session 63's `pseudoperfect_star_of_intervalGap`). (4) Lean `stairOK` for one pair (p, q)
  with bounded r (soundness from `not_abundant_limit`, `abOK_of_le`, the range lemma), then `subOK` with `lastOKR`. NEVER run owf in a session.

## Session 76 (2026-11-24, 05:46–~06:40 UTC): strip_fast brute-checked; lastOKR cost; stars reduced to one test per point (no owf run)

- `sh scripts/owf-queue.sh read` → **exit 8** again (`/lean/state/owf/v2/omega6.ck` missing). Comment on card **#175**. No owf, no
  data changes. Palomar unchanged (done since session 18).
- **(1) Soundness check of `strip_fast`, including session 75's new `decide_q` branch** (the open item). New
  `scripts/plimit_strip_check.py`: spies on every `strip_fast` call that returns True and, for f ≤ FE and the RMAX smallest + RMAX
  largest bad r in [r_lo, R) (found by trial division from both ends; R is never sieved), checks that every abundant point has its
  own IntervalGap certificate. It also checks that the 20 bad r just above R are never abundant.
  `3^22·7^11·13^2` p = 19 (FE 6, RMAX 200, 4038 calls): **9354475 abundant, 0 uncertified, 0 abundant above R**;
  `3^16·5^11·19^8` (17 p, FE 4): 385895/0; `3^18·5^16·17^11` (p = 19…47, 257, 263; FE 4): 2488545/0.
  **Mutation:** `CHECKCG=c,g` (verify with a stricter c) flags 3980 and 11063 points, so the checker can see unsoundness. (`CG` + `FORCE=1`
  does not work as a mutation: with a large c the decider fails before it reaches strip_fast.)
- **(2) Kernel work with `lastOKR`.** `scripts/plimit_probe.py` now also counts `lastqR`, the q values Lean's `lastOKR` scans (q < lo
  plus (hi, B)) at the same points, next to `lastq` (`lastOK`). BOUNDED=1 FASTSTRIP=1, whole 3-prime sub-trees:

  | prefix | time | pts | lastq (lastOK) | lastqR (lastOKR) |
  |---|---|---|---|---|
  | 3^16·5^11·19^8 | 1 s | 14848 | 296674 | 2 |
  | 3^18·5^16·17^11 | 40 s | 79307 | 5.49·10^7 | 10 |
  | 3^16·5^18·17^4 | 65 s | 77378 | 1.86·10^9 | 11 |
  | 3^20·5^21·17^7 | 91 s | 79238 | 5.58·10^7 | 10 |
  | 3^20·5^26·17^13 | 130 s | 79240 | 5.60·10^7 | 10 |

  So with `lastOKR` the last-prime scans vanish. Reason: when lastOK is True, every q in the scanned ends either divides n or makes nq
  non-abundant. The Lean cost per prefix is now set by ≈ 8·10^4 points (GMP chain + stepOK) and ≈ 2.6·10^4 pairs. The per-point kernel
  cost is not measured yet (it needs a Lean `stairOK`).
- **(3) Stars r^h, h ≥ 2: one test per deficient point.** Excess E(h) = σ(M)σ(r^h) − 2M r^h of M r^h (r ∤ M) satisfies
  E(h+1) = r E(h) + σ(M). Hence: (a) M r abundant and certified ⇒ every M r^h certified (same stepOK, excess only grows);
  (b) E(h) ≥ 1 and c ≤ σ(M) ⇒ E(h+1) ≥ c, so only the first abundant h0 can lack a certificate; (c) a star that is not already
  abundant at h = 1 needs σ(M) ≤ rD < 2M (D = 2M − σ(M)), so there is **exactly one candidate r* = ⌈σ/D⌉**.
  Lean (ErdosResearchExtra only; no sorry/native_decide; axioms propext/Classical.choice/Quot.sound; module 23 s; `lake build
  ErdosResearchExtra` OK, 9072 jobs; default `lake build` OK, 9066; check-lean-sources OK): new `ErdosResearch/SubsetSumStar.lean`,
  pure algebra with s for σ(M): `starExcess_succ`, `starExcess_ge_of_pos`, `starExcess_ge_of_ge`, `star_window`, **`star_r_unique`**.
  Not yet linked to `Nat.sigma`/`IntervalGap`, which will be done with `pseudoperfect_star_of_intervalGap` in the checker.
  Numerical check of the algebra (throwaway, /tmp): 57448 random (M, r), 0 violations.
  New `scripts/plimit_star_probe.py` (limit-deficient p only, p, q over the decide_p ranges, f, e ≤ 5): every r* that is a bad prime > q
  has a certified first abundant star: `3^16·5^11·19^8` 7224/7224, `3^22·7^11·13^2` 266/266, `3^18·5^16·17^11` 33992/33992,
  `3^16·5^18·17^4` 34906/34906, `3^20·5^26·17^13` 34147/34147, `3^17·5^2·43^2` 18/18, `3^18·7^13·19^8` 70/70. **0 uncertified.**
  Not covered: non-limit-deficient p (decide_p's f-loop), points with f or e > 5, and the boundary r* ∈ {R−1, R} on limit strips
  at large f (r*(f) → ⌈λ/(1−λ)⌉ as f → ∞). Indicative.
- **Failed (minor):** the star probe first looped forever on non-limit-deficient p (no two-prime tail exists), and trial division on huge r*
  was slow (Miller–Rabin now). The CG/FORCE mutation was useless (see (1)).
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) Stars in the decider itself: the r* test at every enumerated
  deficient point, plus the strip boundary (one r, a 2-D (f, h) staircase) and the f-loop p; brute-check against
  `plimit_star_probe.py`. (3) Lean `stairOK` for one bounded pair (`not_abundant_limit`, `abOK_of_le`, the range lemma,
  `lastOKR`, star lemmas), to measure the per-point kernel cost. NEVER run owf in a session.

## Session 77 (2026-11-24, 07:25–~07:45 UTC): star lemmas linked to σ; star probe covers the f-loop p (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 (`/lean/state/owf/v2/omega6.ck` missing). Comment on card #175. No owf run and no
  data changes. Palomar: done since session 18, unchanged.
- **Lean** (ErdosResearchExtra only; no sorry/native_decide; `star_prime_unique` uses only propext/Classical.choice/Quot.sound; module 28 s,
  0 warnings; `lake build ErdosResearchExtra` OK, 9072 jobs; check-lean-sources OK; the default build does not import this module):
  `ErdosResearch/SubsetSumStar.lean` gains `sigma_mul_prime_pow` (σ(M r^h) = σ(M)·geom r h for r prime, r ∤ M), `starExcess_eq`,
  `abundant_iff_starExcess_pos`, and **`star_prime_unique`**: for deficient M, at most one prime r ∤ M has M r not abundant while
  some M r^h is abundant. The session-76 algebra now speaks about `Nat.sigma`. Elementary; new only as a formalisation.
- **Python:** `scripts/plimit_star_probe.py` has a new mode `FLOOP=1` (optional `FCAP`). For a non-limit-deficient p it loops over f = 1..f0−1
  (n p^{f0} is the first abundant power, so nothing below it needs a star). For each f, q runs over (p, Q_f) with ρ_f Q_f² ≤ 2 (Q_f − 1)².
  Results (LIMB 10^5, every p, 0 uncertified everywhere, nothing skipped, no f-capped p):

  | prefix | FE | star candidates | certified |
  |---|---|---|---|
  | 3^17·5^2·43^2 | 5 | 18 | 18 |
  | 3^18·7^13·19^8 | 5 / 10 | 70 / 290 | all |
  | 3^22·7^11·13^2 | 5 / 10 | **1916** (session 76, without the f-loop p: 266) / 4306 | all |
  | 3^16·5^11·19^8 | 5 / 10 | 7224 / 29462 | all |
  | 3^18·5^16·17^11, 3^16·5^18·17^4, 3^20·5^26·17^13 | 5 | 33992, 34906, 34147 (no f-loop p) | all |

  These results are indicative only (sampled exponents, Python). Still not covered: the strip boundary r* ∈ {R−1, R} at large f, and e > FE.
  **Mutation test** (`CHECKC=x` replaces c = 37 in the certificate test with x): on `3^22·7^11·13^2`, x = 10^12 and 10^18 still give 0
  uncertified (the first abundant excesses are huge, σ ≈ 10^40). x = 10^31 flags 474/1916 and x = 10^39 flags 1241/1916, so the probe does
  detect failures, and the real certificates (c = 37) have a very large margin.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) Stars inside the decider (`plimit_probe.py`):
  the r* test at each enumerated deficient point plus the strip boundary, checked against `plimit_star_probe.py FLOOP=1`, plus a mutation
  test. (3) Lean `stairOK` for one bounded pair, to measure the per-point kernel cost. NEVER run owf in a session.

## Session 78 (2026-11-24, 08:30–~09:35 UTC): stars inside the staircase decider; stepOK monotonicity in Lean (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 (`/lean/state/owf/v2/omega6.ck` missing). Comment on card #175. No owf run and no data
  changes. Palomar: done since session 18, unchanged.
- **`scripts/plimit_probe.py STARS=1`** (needs `BOUNDED=1 FASTSTRIP=1`): the decider now also covers the 6th prime as a star r^h (h ≥ 2).
  Facts used (Lean `SubsetSumStar.lean`): E(h+1) = r E(h) + σ(M); at a deficient M only r* = ⌈σ/D⌉ can have M r* non-abundant but
  some M r*^h abundant (`star_prime_unique`), and only its first abundant h0 needs a test (E(h0) ≥ c, stepOK(M, r*), c ≤ M r*^h0, σ(M) ≥ c).
  Where each piece is checked:
  * free-r points (`point()`: `decide_q` exponent loop, free-r staircase box): `star_fail` at the point (Miller–Rabin for r*; a "probable
    prime" answer is treated as prime, so the test can only get stricter).
  * bounded 1-D lines (`strip_fast`: row strips and `decide_q`'s limit-deficient branch): along the line, σ/D increases to
    L = A/(B−A), so r*(f) = ⌈L⌉ = r∞ once σ/D > ⌈L⌉ − 1. So: `star_fail` at every f before that, then `check_r(r∞)` once.
  * bounded 2-D pairs (`stair_bounded`): T = {σ/D > r∞ − 1} is an up-set where r* = r∞. Outside T there are finitely many rows and columns
    (1-D, recursive) plus a finite box (`star_fail` per point); then `check_r(r∞)`.
  * `check_r(r)`: V_h = {x : M(x) r^h abundant} and the certified set C_h are up-sets (ratio and excess grow in every exponent; chain and
    stepOK monotone, the same assumption as the r^1 staircase). It checks that every minimal point of V_h (h = 2..H) is in V_1 or C_h. H is
    the largest h0 over the minimal points of U = {ρ r > 2(r−1)}. Minimal points come from a staircase with exact row/column limits.
  * First version (`STARPERR=1`, kept): `check_r` for every bad prime r in [σ0/D0, sup σ/D + 1). It is correct but loops up to ~10^9 r
    on near-perfect strips (it hung at p = 19 of `3^22·7^11·13^2`). Before that, a "+1 on every r-bound" variant never terminated:
    the star-only primes near the bound are never certified at h = 1, so lines never reach "full" (reverted).
  * The two-/three-prime tails (Q, Q3) are already star-safe: Q(Q+2) ≤ (Q+1)^2.
- **Results (LIMB 10^5, all p):**

  | prefix | STARS=0 | STARS=1 |
  |---|---|---|
  | 3^17·5^2·43^2 | 4 p, 0 failing | 0 failing, 0.0 s |
  | 3^18·7^13·19^8 | 0 failing | 0 failing, 0.0 s |
  | 3^22·7^11·13^2 | 0 failing, 0.7 s | 0 failing, 1.6 s (STARPERR: 12 s, same verdict) |
  | 3^16·5^11·19^8 (near-boundary) | 0 failing, 9.7 s | 0 failing, 2.3 s |
  | 3^18·5^16·17^11 (Fermat-type) | 128 p, 0 failing, 93 s | 0 failing, 142 s |

  **Census** (`plimit_root_census.py` with `STARS=1`, the same sample as session 75: roots 3^16/3^20/3^22, 15 each, seed 75, 120 s cap, on a
  read-only /tmp copy of the gen-1 checkpoint; only prefix SHAPES are used, and the parity bug does not change them): **44/45 closed within
  120 s, 0 failing**. The timeout `3^20·5^26·17^13` (320 s without stars in session 75) was rerun uncapped: **closed** (128 p, 0 failing, 214 s). So **45/45 closed** with stars.
- **Mutation tests** (`CHECKC=x` makes the star test stricter; the r^1 logic is unchanged). On `3^22·7^11·13^2`, x = 10^31: the decider
  fails exactly p ∈ {19, 23, 29, 31, 37, 41, 43, 47}, the same p the independent brute-force probe (`plimit_star_probe.py FLOOP=1`, FE 5)
  flags per p, and STARPERR gives the same set. x = 10^12: both 0. On `3^16·5^11·19^8`: x = 10^24 gives 0/0; x = 10^32 and 10^39 give
  34 p flagged by the probe and 34 failing in the decider, and **0 flagged by the probe but passed by the decider**. So the star layer
  detects failures, and its verdicts agree with brute force on the sampled exponents. All of this is indicative only (Python).
- **Monotonicity (paper proof, closes the assumption used since session 74):** stepOK(n, S, c, g, q) is
  `q g + 2c ≤ S + 1 ∧ n + 2c ≤ (q+1) S + 1` with S = ∑D(n). Raising any exponent replaces n by n p with S' = σ(np) − np ≥ p S
  (σ(np)/(np) ≥ σ(n)/n). Then S' ≥ S, and (q+1)S' + 1 ≥ p((q+1)S) + 1 ≥ p(n + 2c − 1) + 1 ≥ np + 2c (as 2c(p−1) ≥ p−1, which
  needs c ≥ 1). The step of a prime only depends on the part of the chain before it. So every chain condition, c ≤ N, and the excess (E(f+1) = p E(f) + σ(rest))
  are monotone in every exponent, and the certified sets are up-sets.
- **Lean** (ErdosResearchExtra only; no sorry/native_decide; axioms propext/Classical.choice/Quot.sound; module 15 s;
  `lake build ErdosResearchExtra` OK, 9073 jobs; check-lean-sources OK; the default build does not import it): new
  `ErdosResearch/SubsetSumMono.lean` has `mul_sum_properDivisors_le` (p·∑D(n) ≤ ∑D(n p)), `stepCond_mono` and `stepCond_mul` (the two
  stepOK inequalities survive n ↦ n p, for c ≥ 1). Elementary; new only as a formalisation.
- **Failed:** see the two discarded variants above.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) Lean `stairOK` for one bounded pair, to measure the
  per-point kernel cost (r^1 part first; then the star layer: `star_fail` = one test per point, `check_r` = minimal-point lists). (3) Use
  `stepCond_mul` in that `stairOK` soundness proof (the up-set step). NEVER run owf in a session.

## Session 79 (2026-11-24, 10:22–~10:45 UTC): one staircase point, every last prime r at once, in Lean (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` missing). Comment on card #175. The old
  gen-1 workers (parity bug) are still running: root 23 DONE at 06:41 UTC, which is not evidence. No owf run, no data changes. Palomar: done
  since session 18, unchanged.
- **Lean** (ErdosResearchExtra only; no sorry/native_decide; standard axioms; module ≈ 20 s; `lake build ErdosResearchExtra` OK, 9074 jobs; check-lean-sources OK; the default build does not import it): new
  `ErdosResearch/SubsetSumPoint.lean`. This is the r^1 part of `stairOK` for ONE point. For a deficient M with `IntervalGap M S c g` and D = M − S,
  M r is abundant ⇔ r D < σ(M) = S + M. Every condition of `not_weird_mul_prime_of_intervalGap` is monotone in r, so the Boolean
  `pointOK M S c g r₀ r₁` checks them only at the two ends: r₀ (step condition `M + 2c ≤ (r₀+1) S + 1`, `c ≤ M r₀`) and r₁
  (`σ ≤ (r₁+1) D`, `r₁ g + 2c ≤ S + 1`, `r₁ D + c ≤ σ`). `not_weird_mul_prime_of_pointOK` then gives ¬(M r).Weird for EVERY prime
  r ≥ r₀, r ∤ M, with no scan. (If the window (σ−c)/D < r < σ/D has a prime, `pointOK` is false and `lastOKR` remains the fallback.)
  Instance **`not_weird_late_prefix_mul_prime`**: no 3^3·11·13^10·17^2·23·r is weird, for any prime r (r₀ = 2, r₁ = 32; one
  `decide +kernel`, cost negligible next to the certificate it reuses). It is the same family as session 68's `not_weird_late_prefix_mul_mul` but one
  level shorter, and it is a closed form. Elementary; new only as a formalisation.
- **Per-point kernel cost:** the r^1 part of a point is now O(1) GMP comparisons, so the cost per point is dominated by building
  `IntervalGap` for M (by steps from the prefix certificate, `intervalGap_mul_prime_pow`, also O(1) per step).
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) `stairOK` for one bounded pair (p^f, q^e):
  loop over the staircase points, `intervalGap_mul_prime_pow` twice plus `pointOK` at each point, limit rows/columns via
  `not_abundant_of_limit`, up-set step via `stepCond_mul`; measure the kernel time on `3^16·5^11·19^8`, p = 97. (3) Then the star layer.
  NEVER run owf in a session.

## Session 80 (2026-11-24, 11:22–~11:40 UTC): staircase points after steps; the up-set is free (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` missing). Comment on card #175. The old
  gen-1 workers (parity bug, not evidence) are still running; last root DONE: 3^23 (06:41 UTC). No owf run, no data changes. Palomar:
  done since session 18, unchanged.
- **Lean** (ErdosResearchExtra only; no sorry/native_decide; standard axioms; module ≈ 20 s, 0 warnings; `lake build ErdosResearchExtra`
  OK, 9075 jobs; check-lean-sources OK; the default build does not import it): new `ErdosResearch/SubsetSumStairPoint.lean`.
  - `stepPointOK n S c g r₀ r₁ l` = `stepsOK` along a list of prime-power steps `l` + `pointOK` at the end point;
    `not_weird_of_stepPointOK`: IntervalGap n + Boolean ⇒ ¬(M r).Weird for every prime r ≥ r₀, r ∤ M (M = n·∏ steps).
  - `stepAbOK` + `pseudoperfect_of_stepAbOK` (abundant point: c ≤ M, M + c ≤ ∑D M ⇒ M pseudoperfect), via
    `pseudoperfect_of_intervalGap`.
  - **`not_weird_of_upset`:** if the minimal abundant point n p^f₀ q^e₀ is pseudoperfect, then every n p^f q^e m (f ≥ f₀, e ≥ e₀,
    m ≥ 1) is not weird. So the region above the staircase needs NO step conditions: one pseudoperfect point per minimal corner
    (simpler than the `stepCond_mul` route planned in session 79).
  - Instances on the late prefix n = 3^3·23·13^10·17^2·11 (c, g) = (2295, 5): `not_weird_late_prefix_pair_point` (deficient
    point n·37·307: every prime r, r₁ = 6686), `pseudoperfect_late_prefix_pair_point` (n·37·41), `not_weird_late_prefix_37_41`
    (no n·37^f·41^e·m weird, f, e ≥ 1). The (p, q) were picked by a throwaway scan in /tmp (not in the repo). Elementary; new only
    as a formalisation.
- **Not done:** the quantification over all (f, e) of a pair (finite set of deficient points below the staircase + limit rows /
  columns, where for fixed f all e stay deficient and r must be handled in closed form per f, as in `strip_fast`), and stars.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) Lean limit row: for fixed f with
  σ(M_f) q ≤ 2 M_f (q−1), decide every (e, r) in closed form (generalise `pointOK` to a row: D_e = M_f q^e − S_e grows
  monotonically in e; find the monotone direction of each condition first, in Python). (3) Then `stairOK` = corners (`stepAbOK`) +
  finite deficient points (`stepPointOK`) + rows/cols, timed on `3^16·5^11·19^8`, p = 97. (4) Stars. NEVER run owf in a session.

## Session 81 (2026-11-24, 12:33–~13:10 UTC): limit row in Lean; generic `pairOK` closes whole pairs (p, q) (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2` missing). Comment on card #175. No owf run, no data
  changes. Palomar: done since session 18, unchanged.
- **Monotone directions (paper, then Lean):** fix `m` (= n p^f) with `IntervalGap m S c g` and a prime q ∤ m. With
  `T_e = σ(m q^e)`, `M_e = m q^e`: `T_{e+1} = q T_e + σ(m)`, `M_{e+1} = q M_e`. Then
  (a) `σ(m) q (r₁+2) ≤ 2 (r₁+1) m (q−1)` (limit with margin) ⇒ `(r₁+2) T_e < 2 (r₁+1) M_e` for EVERY e (via `ppSum_exact'`), which
  gives deficiency and "abundant only for r ≤ r₁" on the whole row; (b) `2 r₁ M + c ≤ (r₁+1) T`, `(r₀+2) M + 2c ≤ (r₀+1) T + 1`
  (needs c ≥ 1), `r₁ g + 2c ≤ S + 1`, `c ≤ M r₀` all propagate from e to e+1 (they are the remaining `pointOK` conditions
  rewritten in T). The q-step conditions do not depend on e (`intervalGap_mul_prime_pow`). One `r₁ = ⌊L⌋` (L = limit of
  σ/D along the row) serves the whole row from some e₀ on: the window ((σ_e − c)/D_e, σ_e/D_e) shrinks to 0 below L.
- **Lean** (ErdosResearchExtra only; no sorry/native_decide; standard axioms; module 38 s (12 s CPU), 0 warnings;
  `lake build ErdosResearchExtra` OK 9076 jobs; default `lake build` OK 9066; check-lean-sources OK): new
  `ErdosResearch/SubsetSumRow.lean`.
  - `rowOK m S c g q r₀ r₁ e₀` (checked at e₀ only) + **`not_weird_of_rowOK`**: ¬(m q^e r).Weird for every e ≥ e₀ and every prime
    r ≥ r₀, r ∤ m q^e. `stepRowOK` / `not_weird_of_stepRowOK`: the same after prime-power steps from a prefix certificate.
  - Instances below the late prefix n = 3^3·23·13^10·17^2·11 ((c, g) = (2295, 5)): `not_weird_late_prefix_row` (n·37·307^e·r,
    e ≥ 3, r₁ = 7196), `not_weird_late_prefix_row_two` (e = 2, point, r₁ = 7195), `not_weird_late_prefix_row_all` (all e ≥ 1),
    `pseudoperfect_late_prefix_corner` (n·37²·307), and **`not_weird_late_prefix_pair_all`: no n·37^f·307^e·r is weird for ALL
    f, e ≥ 1 and every prime r** (row f = 1 is limit-deficient; for f ≥ 2 the corner (2, 1) is abundant and pseudoperfect ⇒ up-set).
    This is the first whole 2-D pair of the staircase in Lean. (p, q) chosen by a throwaway scan in /tmp/s81 (not in the repo).
  - Elementary; new only as a formalisation. Not a new result on #470.
- **Shapes of real pairs (Python, read-only; throwaway wrapper /tmp/s81/tools/shape.py around `plimit_probe.stair`,
  `BOUNDED=1 FASTSTRIP=1`, LIMB 1e5):** free-r pairs by (e_inf, f_inf): `3^16·5^11·19^8`: (1,1) 1544, (1,2) 585, (1,3) 12,
  (2,2) 1; `3^22·7^11·13^2`: (1,1) 22, (1,2) 4, (2,2) 2. So e_inf = 1 (no limit row in e) is ≈ 99.9 % / 93 %. (The bounded
  pairs, L2 < 2, go through `stair_bounded` and are not counted here.)
- **Lean, generic pair** (same checks; `ErdosResearch/SubsetSumPair.lean`, 16 s): `pairOK n S c g p q F fr ec e0 r1` for shape
  e_inf = 1: columns f < F (`stepRowOK` from e₀(f) + `stepPointOK` points below), corners (fr, 1) and (F, ec) (`stepAbOK` +
  `not_weird_of_upset`), box [F, fr) × [1, ec) point by point (`stepAbOK || stepPointOK`); **`not_weird_of_pairOK`**: ¬(n p^f q^e r).Weird
  for ALL f, e ≥ 1 and every prime r ∤ n p^f q^e. Instances: (37, 307) again from one Boolean (`not_weird_late_prefix_pairOK`), and
  (41, 167) (`not_weird_late_prefix_pairOK_41_167`: F = 1, corners (2,1), (1,2), deficient box point (1,1) with r₁ = 472739).
- **Failed (minor):** the first version used `nlinarith` (94 s, 80 s of it in nlinarith); replaced by `linarith` with explicit
  product hints (each inequality is linear once multiplied by q) ⇒ 38 s.
- **Not covered:** stars r^h (h ≥ 2); shape e_inf ≥ 2 (limit rows in e: same lemma with p, q swapped, the number then written
  n·q^e·p^f); bounded pairs (L2 < 2, `stair_bounded`: r bounded over the whole pair); a generator from `plimit_probe` to
  `pairOK` data; the loops over p and q (a sub-tree = all pairs below a 3-prime prefix).
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) A generator `scripts/pair_cert_gen.py` (from `plimit_probe.stair`'s
  data) emitting `pairOK` instances; time the kernel on all free-r pairs of one p of `3^16·5^11·19^8` (watch the 1-min/module rule; use
  ErdosResearchExtra). (3) Shape e_inf ≥ 2 by symmetry. (4) Bounded pairs in Lean (`stair_bounded`). (5) Stars. NEVER run owf in a session.

## Session 82 (2026-11-24, 23:00–~23:40 UTC): pair generator; whole q-ranges and q-tails per p in Lean (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` missing). Comment on card #175: the old
  gen-1 workers (parity bug) are still running (roots 24 and 25 DONE at 13:46 and 17:44; omega6.ck written at 22:59). That is not evidence.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **Generator `scripts/pair_cert_gen.py`** (Python, exact; no search, no owf): an exact port of the Lean Booleans `stepsOK`/`ppSum`/
  `stepsEnd`/`pointOK`/`rowOK`/`stepAbOK`/`pairOK` (r₀ = 2), plus a parameter search (F, f_r, e_c, e₀(f), r₁ minimal) and a Lean emitter.
  `SELFTEST=1` reproduces both hand-made session-81 instances (same r₁ = 7196/6686/7195). It is self-contained and does not import
  `plimit_probe` (whose `stair` data does not map 1-1 onto pairOK's parameters).
  First measurement: one `pairOK` theorem per pair costs **≈ 0.3 s of kernel** (62 pairs for p = 37 in ≈ 25 s).
- **Key observation:** almost all free-r pairs have the trivial shape (1, 1, 1) (the corner n p q is already abundant with an interval). Late
  prefix, p < 400, q < 5000: 1439 of 1460. So per p:
  - if `n p` is already abundant with an interval: one theorem covers EVERY q (`not_weird_of_stepAbOK_single`);
  - otherwise one **q-range** `[q₀, q₁]` (`rangeOK`: the step for p, then session 63's four end inequalities at n p, linear in q)
    covers all trivial pairs at once;
  - **q-tail** `not_weird_qtail`: σ(n)·p·(Q+1) ≤ 2n(p−1)(Q−1) ⇒ no n p^f q^e r with primes q, r ≥ Q is weird (all f, e). Proof:
    σ(n p^f)(p−1) ≤ σ(n) p^{f+1} (`ppSum_ratio`) and session 68's `not_weird_tail` at m = n p^f. This removes almost all
    bounded pairs;
  - p ≥ Q3 (three-prime tail, session 73 `not_weird_ptail`) needs nothing;
  - only the leftover pairs get a `pairOK`.
- **Counts (`RANGES=1`, DRY; free-r = L2 > 2):**

  | prefix | Q3 | n p abundant | ranges (pairs) | `pairOK` | e_inf ≥ 2 | q-tails (max Q) | bounded pairs left (q < Q) |
  |---|---|---|---|---|---|---|---|
  | late 3^3·11·13^10·17^2·23 | 100 | 29, 31 | 7 (122) | 21 | 0 | 14 (749) | 232 |
  | real 3^16·5^11·19^8 (c, g) = (12, 2) | 287 | 16 p (23..89) | 18 (1542) | 599 | 1 = (109, 797) | 37 (18429) | 2507 |

  Real prefix: 1542 + 599 + 1 = 2142 free-r pairs, the same as session 81's census. Without the q-tail there are ≈ 824k bounded pairs; with it, 2507.
  Kernel estimate for the free-r part of the real prefix: 599 × 0.3 s ≈ 3 min, plus the ranges and abundant p (seconds). This needs a Lean
  IntervalGap for 3^16·5^11·19^8, which does not exist yet.
- **Lean** (ErdosResearchExtra only; no sorry/native_decide; standard axioms; `lake build ErdosResearchExtra` OK 9079 jobs; default
  `lake build` OK 9066; check-lean-sources OK):
  - `ErdosResearch/SubsetSumPairRange.lean` (≈ 15 s): `rangeOK` + **`not_weird_of_rangeOK`** (all primes q ∈ [q₀, q₁], all f, e, m ≥ 1),
    `not_weird_of_stepAbOK_single`, `ppSum_ratio`, **`not_weird_qtail`**.
  - `ErdosResearch/SubsetSumPairGen.lean` (GENERATED, `RANGES=1 LEAN=late python3 -I scripts/pair_cert_gen.py 272154582410129991
    256030928920159929 2295 5 29 400 5000`, byte-identical on rerun; ≈ 35 s): below the late prefix, 2 `ab` + 14 `qtail` + 7 `range` +
    21 `pair` theorems. Together with `not_weird_ptail` (p ≥ 100), they cover every pair (p, q) with p < q primes > 23 of that sub-tree, with r to the
    first power, EXCEPT the 232 bounded pairs below their q-tails. The stars r^h (h ≥ 2) are also outside. There is no single combined
    theorem yet: it is 44 separate statements. Elementary; new only as a formalisation.
- **Failed (minor):** with no p cutoff the module took 68 s (67 q-tails for p ≥ Q3, which are useless), so the generator now stops at Q3.
  The first DRY run used the wrong n (typo): its numbers were discarded. `lake env lean` on a module whose dependency had changed
  gave "unknown identifier" (stale olean); `lake build` the dependency first.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit omega6-v2 files; 5 ⇒ alert). (2) Bounded pairs below the q-tail in Lean (`stair_bounded`:
  r bounded per pair; there are 232 / 2507 of them, so measure their kernel cost with a Lean `boundedOK` for one pair). (3) A combined
  theorem per prefix (all p, q at once: p-loop with `ab`/`range`/`qtail` + the pairOK leftovers). (4) A Lean IntervalGap for a real 3-prime
  prefix (3^16·5^11·19^8: base + raises as in session 58). (5) e_inf ≥ 2 by symmetry; stars. NEVER run owf in a session.

## Session 83 (2026-11-25, 00:23–~01:00 UTC): IntervalGap for real prefixes; quadrant lemma; ALL bounded pairs below the late prefix in Lean (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` not readable). Comment on card #175.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **IntervalGap for real prefixes** (session 82, item 4). New generator `scripts/prefix_ig_gen.py LIMB NAME 'prefix' ...`
  (multi_plan → bitset base + steps + raises, like `late_cert_gen.py` but it stops at the IntervalGap, without lastOK; byte-identical on rerun).
  Generated `ErdosResearch/OddWeirdPrefixIG.lean` (≈ 20 s): `intervalGap_real : IntervalGap (3^16·5^11·19^8) S 57 2` (base 855,
  raises 3, 5, 19; largest cofactor 204 divisors) and `intervalGap_r22 : IntervalGap (3^22·7^11·13^2) S 79 3` (base 819).
  The pair layer gives the same counts with c = 57 as with session 82's c = 12 (`pair_cert_gen.py … 57 2 23 287 5000`:
  16 abundant p, 18 ranges / 1542 pairs, 126 pairOK, 1539 bounded leftovers below q < 5000).
- **Quadrant lemma for bounded pairs** (session 82, item 2). For a bounded pair (σ(n) p q < 2n(p−1)(q−1)), the largest abundant r,
  R(f, e), is nondecreasing and bounded, so it is constant on a quadrant. `∑ D(n p^f q^e)` is symmetric (`ppSum_swap`), so session 81's
  `rowInv` propagates along f as well as e. Lean `ErdosResearch/SubsetSumQuad.lean` (≈ 23 s): `quadOK` (one Boolean at the corner
  (f₀, e₀), plus the 2-D limit with one r₁) + **`not_weird_of_quadOK`** (no n p^f q^e r is weird, for ALL f ≥ f₀, e ≥ e₀ and all primes
  r ≥ r₀); helpers `ppSum_mono`, `step2_mono`, `row_limit`, `ppSum_swap`. **`boundedOK` + `not_weird_of_boundedOK`**: a whole bounded
  pair from one Boolean (quadrant + rows f < f₀ via rowOK in q + columns e < e₀ via rowOK in p + finitely many points; tables
  `e0r`, `f0c`, `r1`). Instances `not_weird_late_prefix_53_151` (by hand) and `…_53_151'` (via boundedOK).
- **Generator `scripts/quad_probe.py`** (measurement + Lean emitter; `LEAN=late|real`, `NS=namespace`, slice `K0 K1`):
  - late prefix: **232/232 bounded pairs** certified (1527 cells); real prefix 3^16·5^11·19^8 with (c, g) = (57, 2): **2507/2507**
    (17052 cells, ≈ 6.8 per pair).
  - **Lean, all 232 bounded pairs below the late prefix:** `ErdosResearch/SubsetSumQuadGenA.lean` / `…GenB.lean` (116 theorems each,
    ≈ 45 s / 40 s; GENERATED, byte-identical on rerun). Each says that no `n·p^f·q^e·r` is weird, for all f, e ≥ 1 and every prime r.
  - Kernel cost measured on the real prefix (slice of 200 pairs, 2071 cells, in /tmp, NOT committed): 105 s including ≈ 17 s load, so
    ≈ 0.04 s/cell. All 2507 pairs ≈ 12 min, i.e. ≈ 12 modules: feasible, but too much to add to CI without a decision.
- **State of the late prefix's 3-prime sub-tree (last prime r to the first power):** every pair (p, q) of primes > 23, p < q, not dividing n,
  now has a Lean theorem: abundant p / q-ranges / q-tails / pairOK (`SubsetSumPairGen`, 44 theorems), bounded pairs (`SubsetSumQuadGenA/B`,
  232), p ≥ 100 (`not_weird_ptail`). The q-tails of this prefix are all < 749, far below the probe's QHI = 100000. These are still
  separate statements, not one combined theorem. Not covered: stars r^h (h ≥ 2).
- All Lean of this session: ErdosResearchExtra only; no sorry/native_decide; standard axioms; `lake build ErdosResearchExtra` OK
  (9083 jobs); default `lake build` OK (9066); check-lean-sources OK. Elementary; new only as formalisation.
- **Failed (minor):** stale olean again after changing SubsetSumQuad (`lake build` the dependency first); `rw [a, b] at h₁ h₂ …`
  fails if one hypothesis lacks the pattern (split the rewrites).
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit omega6-v2 files; 5 ⇒ alert). (2) One combined theorem for the late prefix's sub-tree
  (reflective: a p/q loop whose leaf is ab/range/qtail/pairOK/boundedOK, so that the 276 statements become one Boolean). (3) The real prefix:
  pairs + bounded pairs ≈ 12–15 min of kernel. Decide first whether CI can afford it (Extra), or cut cells. (4) Stars r^h. NEVER run owf.

## Session 84 (2026-11-25, 01:46–~02:20 UTC): the late prefix's whole 3-prime sub-tree as ONE theorem; stars at one point (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` not readable). Comment on card #175.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **Decision:** combine the 276 statements of sessions 82–83 by *dispatch*, not by reflection. A reflective Boolean would re-run
  every pairOK/boundedOK check in one kernel term (≈ 60–90 s more, against the "< ~1 min per module" rule). The dispatch reuses the
  existing theorems, and the kernel only checks a cheap window Boolean.
- Lean (ErdosResearchExtra only; no sorry/native_decide; standard axioms `propext, Classical.choice, Quot.sound`; 0 warnings;
  `lake build ErdosResearchExtra` OK 9085 jobs; default `lake build` OK 9066; check-lean-sources OK):
  - `ErdosResearch/SubsetSumWindow.lean` (hand-written, ≈ 18 s): `windowOK lo hi P L` (every odd x ∈ [lo, hi) is `skipS x P`
    or in `L`) and `mem_of_windowOK` (every prime q > 2 in the window is in L; no primality test in the kernel); helpers
    `not_dvd_mul_pow`, `not_dvd_mul`.
  - `ErdosResearch/SubsetSumLateTree.lean` (GENERATED by new `scripts/late_tree_gen.py`, byte-identical on rerun; ≈ 44 s):
    `late_p_P` for each prime 29 ≤ P < 100 (ab, or range + window of pair/bounded leaves + q-tail), and
    **`not_weird_late_subtree`**: for all primes 23 < p < q < r not dividing n = 3^3·23·13^10·17^2·11 and all f, e ≥ 1,
    **n·p^f·q^e·r is not weird** (p ≥ 100 via `not_weird_ptail` with Q = 100). The generator parses the theorem names/params of
    `SubsetSumPairGen` and `SubsetSumQuadGenA/B` and asserts in Python that every prime of each window has a leaf.
    `windowOK` checks the same thing in Lean (skip list 3..23 is enough because every window ends below 29² = 841).
  - So this is the first complete 3-prime sub-tree below a 5-prime prefix in Lean, with the last prime to the first power.
    **Not covered:** stars r^h (h ≥ 2), so this is not yet "the search's sub-tree" in full. Elementary; new only as formalisation.
- **Stars at one point (Lean, ErdosResearchExtra; ≈ 32 s, 0 warnings; standard axioms):** new
  `ErdosResearch/SubsetSumPointStar.lean`. `pointStarOK M S c g r₀ r₁ fuel` = session 79's `pointOK` plus the only star-only
  candidate r* = r₁ + 1 (even and > 2, or step conditions + `firstOK`: walk (T_h, N_h) = (∑D(M r^h), M r^h) to the first abundant
  h and check the certificate there). **`not_weird_mul_prime_pow_of_pointStarOK`**: ¬(M r^k).Weird for EVERY prime r ≥ r₀, r ∤ M, and
  EVERY k ≥ 1. Proof: r ≤ r₁ ⇒ certified at h = 1, then `cert_mono` (T_{h+1} = σ + r T_h, N_{h+1} = r N_h); r ≥ r₁ + 2 ⇒ invariant
  (r−1)T_h + σ ≤ (r−1)N_h (`not_abundant_of_far`) ⇒ never abundant; r = r₁ + 1 ⇒ `firstOK_sound`. Instance
  `not_weird_late_prefix_mul_prime_pow` (r* = 33, first abundant at h = 2, certified; fuel 4). Also `stepPointStarOK` +
  `not_weird_of_stepPointStarOK` (prefix steps, then `pointStarOK`), instance `not_weird_late_prefix_37_307_mul_prime_pow`
  (n·37·307·r^k, all primes r, all k ≥ 1; r* = 6687, h = 2). Python check of the late prefix with `plimit_probe.py STARS=1
  BOUNDED=1 FASTSTRIP=1` (p = 29..97): 0 failing p, 287 star point tests + 1117 star families. This is the star analogue of
  `pointOK`; rows/quadrants (`rowOK`, `quadOK`) do not have star versions yet, so the 276 pair leaves still cover r^1 only.
- **Failed (minor):** `mem_of_windowOK` with no range left `lo` as a metavariable, so omega failed (fixed by passing `lo`). `set_option … in`
  must come before the docstring.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit omega6-v2 files; 5 ⇒ alert). (2) Stars r^h for the late prefix: point level done
  (`pointStarOK`, `stepPointStarOK`). Next, star versions of `rowOK`/`quadOK`. Careful: there r₁ is only an UPPER bound shared by the whole
  row/quadrant, so r* = r₁ + 1 no longer holds. Each point has its own r*_e = ⌈σ_e/D_e⌉, which converges to r∞ = ⌈L⌉ (session 78's
  Python handles this with per-point tests until r* stabilises, then `check_r(r∞)`). Measure first in Python how many row points have
  r*_e ≠ r∞, then design the Lean row lemma, regenerate the leaves with star versions and reuse the same dispatch. (3) The real
  prefix 3^16·5^11·19^8: same pipeline (pair_cert_gen + quad_probe + late_tree_gen generalised to a prefix argument); ≈ 12–15 min
  of kernel ⇒ split into ≤ 1 min modules, or ask Pablo whether CI (Extra) can afford it. NEVER run owf.

## Session 85 (2026-11-25, 03:11–~03:45 UTC): stars on whole rows, quadrants, pairs and tails in Lean (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` not readable). Comment on card #175.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **Measured first (Python, new `scripts/star_row_probe.py`):** for every line of the late prefix's 276 leaves (755 rows/columns
  of pairOK/boundedOK leaves, 232 quadrants, 92 relevant deficient points), the star-only candidate r*_e = ⌈σ_e/D_e⌉ is already the
  limit r∞ = ⌈L⌉ at the line's start: **0 transient points**. r* is constant on each 8×8 quadrant box, and at all 232 quadrant corners r*
  equals ⌈L₂⌉ (so it is constant on the whole quadrant). Where r∞ is prime, the first abundant power is h = 2 at the start, and that corner is certified.
  **Why (explains session 84's worry):** `rowOK` gives session 79's `pointOK` at EVERY point of the row with the SAME r₁. `pointOK`
  forces r ≤ r₁ to be certified at h = 1 and r ≥ r₁ + 2 to be "far", so the only candidate on the whole row is R = r₁ + 1. It is not
  only an upper bound.
- **Lean (ErdosResearchExtra only; no sorry/native_decide; standard axioms; module ≈ 40 s, 0 warnings; `lake build
  ErdosResearchExtra` OK 9087 jobs; default `lake build` OK 9066; check-lean-sources OK):** new `ErdosResearch/SubsetSumRowStar.lean`:
  - `not_weird_pow_of_pointOK` (pointOK decides every M r^k except the candidate r = r₁ + 1, which is left to a hypothesis);
    `pointOK_of_rowOK`; `rowOK_of_quadOK`.
  - `rowStarOK` = rowOK && (R even ∨ R ∣ m ∨ skipS R L ∨ corner m·q^{e₀}·R² pseudoperfect (stepAbOK) ∨ R = q); **`not_weird_of_rowStarOK`**
    / `not_weird_of_stepRowStarOK`: ¬(m q^e r^k).Weird for every e ≥ e₀, every prime r ≥ r₀ with r ∤ m q^e, and **every k ≥ 1** (k ≥ 2 with prime R:
    `not_weird_of_upset` from the corner).
  - `quadStarOK` (the same candidate test on top of quadOK, corner n p^{f₀} q^{e₀} R²) + **`not_weird_of_quadStarOK`** (whole quadrant, every k).
  - Instances below the late prefix: rows n·37·349^e (R = 1879 prime, corner) and n·37·307^e (R = 7197 = 3·2399, skipS); quadrants
    (37, 449) (R = 2267 prime) and (37, 389) (R = 10325, skipS [5]).
  - `ROWSTAR=1 python3 -I scripts/star_row_probe.py`: the Booleans hold on ALL lines of the late prefix: rows 388 even, 242 skipS,
    29 R | m, 94 corners, 2 R = q; quadrants 115 even, 71 skipS, 9 R | n, 37 corners; 0 FAIL. Elementary; new only as formalisation.
- **Failed (minor):** `positivity` cannot use the local `0 < n` (use `Nat.mul_pos`); `hRq ▸` rewrote the wrong side (use `rw [hRq]`).
  The first ROWSTAR run showed 2 failures, where R equals the row's own prime q; fixed by adding the `R = q` branch.
- **Also this session (same rules; Extra OK 9089 jobs, default OK 9066, check-lean-sources OK, standard axioms, 0 warnings in new modules):**
  - `ErdosResearch/SubsetSumTailStar.lean` (≈ 32 s): `not_weird_tail_star` (σ(n)Q² ≤ 2n(Q−1)² ⇒ no n q^e r^k with primes q, r ≥ Q even
    abundant), `not_weird_qtail_star` (below p^f), `not_weird_ptail_star` (three primes ≥ Q, σ(n)Q³ ≤ 2n(Q−1)³). Proof: `ppSum_ratio` once
    per prime. Instances on the late prefix: q-tail p = 37 with Q = 750; p-tail Q = 101 (both checked by `norm_num`).
  - `ErdosResearch/SubsetSumPairStar.lean` (≈ 17 s): `pairStarOK`/**`not_weird_of_pairStarOK`** and `boundedStarOK`/**`not_weird_of_boundedStarOK`**
    (same lists as pairOK/boundedOK with stepRowStarOK, quadStarOK and session 84's stepPointStarOK). Instances (37, 307) and (53, 151) for
    every power r^k. Probe: session 84's `firstOK` point test also passes at the 215 deficient points whose odd candidate is composite
    (plus the 92 prime ones), so `stepPointStarOK` needs no skipS branch here.
- **Still missing for "stars below the late prefix" in Lean (updated):** only regenerating the generated modules (PairGen, QuadGenA/B,
  LateTree) with pairStarOK/boundedStarOK/star tails (windows end at the star tails: q-tails +≤ 1, p-tail 101), giving `not_weird_late_subtree_star`. Measured (throwaway /tmp script): moving the q-tails to the star values adds exactly ONE
  new pair, (89, 107) (107 ∈ [Q, Q*) = [107, 108)), which needs its own leaf; p-tail 100 → 101 adds nothing (100 is not prime).
  **Decision:** regeneration not started this session (3 emitters + late_tree_gen parser + 4 modules ≈ 3 min of build; too risky
  to leave half-done before the 04:46 cut-off).
- **Superseded by the line above (kept for the record):** (a) regenerate the 276 leaves with star Booleans: rows → `stepRowStarOK`,
  points → `stepPointStarOK` (session 84), quadrants → `quadStarOK`. The pairOK/boundedOK wrappers need star versions (`pairStarOK`, `boundedStarOK`:
  the same lists, with the star Booleans). (b) Star tails: the q-tail and the 3-prime p-tail use (Q+1)/Q for r; for r^h the factor is Q/(Q−1).
  Python: q-tails shift by ≤ 1 (e.g. p = 37: Q 749 → 750), the p-tail Q3 100 → 101. So new lemmas `not_weird_qtail_star`/`not_weird_ptail_star` (ratio
  σ/N < ρ·(Q/(Q−1))²) and the windows end one higher. (c) rangeOK and abundant corners already allow any cofactor m (stars included).
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit omega6-v2 files; 5 ⇒ alert). (2) (pairStarOK/boundedStarOK and star tails are DONE, see above)
  regenerate SubsetSumPairGen/QuadGenA/B/LateTree with star versions (check kernel time stays < ~1 min per module), giving
  `not_weird_late_subtree_star` (all k). (3) Then the real prefix 3^16·5^11·19^8 (≈ 12–15 min of kernel ⇒ split modules or ask Pablo).
  NEVER run owf. Do not commit `.lake`.

## Session 86 (2026-11-25, 04:34–~05:00 UTC): the late prefix's whole 3-prime sub-tree with stars, as ONE Lean theorem (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` not readable). Comment on card #175.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **Done (Lean, ErdosResearchExtra only; no sorry/native_decide; axioms propext/Classical.choice/Quot.sound; 0 warnings in the
  new/changed modules; `lake build ErdosResearchExtra` OK 9093 jobs; default `lake build` OK 9066; check-lean-sources OK):**
  - New `scripts/late_star_gen.py` (`pair` / `quadA` / `quadB`; byte-identical on rerun): rewrites every generated leaf of
    sessions 82–83 into its star version, with the **same certificate parameters**, `pairOK` → `pairStarOK`, `boundedOK` →
    `boundedStarOK`, skip list `LSKIP` = odd primes < 260 (every odd composite candidate < 263² is skipped) and `fuel := 12`.
    Star q-tails: least Q with (S+n)·p·Q² ≤ 2n(p−1)(Q−1)² (`not_weird_qtail_star`); only p = 89 moves (107 → 108), and its new
    bounded pair **(89, 107)** gets a leaf from `quad_probe.pair` (same pipeline).
    Generated: `ErdosResearch/SubsetSumPairGenStar.lean` (21 pairs + 14 star q-tails + (89, 107), 30 s),
    `SubsetSumQuadGenAStar.lean` (116 bounded pairs, 48 s), `SubsetSumQuadGenBStar.lean` (116, 43 s).
  - `scripts/late_tree_gen.py` gains `STAR=1` (the default output is still byte-identical to `SubsetSumLateTree.lean`):
    generated `ErdosResearch/SubsetSumLateTreeStar.lean` (44 s) with **`not_weird_late_subtree_star`**: for all primes
    23 < p < q < r not dividing n = lateN = 3^3·23·13^10·17^2·11 and all **f, e, k ≥ 1**, n·p^f·q^e·r^k is not weird. It dispatches
    to the star leaves, the abundant/range theorems of `SubsetSumPairGen` (any cofactor, reused as they are), the star q-tails
    and `not_weird_ptail_star` (Q = 101). So session 84's gap ("stars r^h, h ≥ 2, not covered") is closed for this prefix.
  - **Fix in `SubsetSumRowStar.quadStarOK`:** new branch `R = q ∧ 1 ≤ e₀` (as in `rowStarOK`; then R ∣ n·p^f·q^e, so R cannot be
    the last prime). It was needed exactly by the new pair (89, 107): its quadrant candidate is R = r₁ + 1 = 107 = q. The two
    session-85 quadrant instances still hold (an earlier branch fires).
  - Elementary; new only as a formalisation. Still only ONE (late, not real) 3-prime prefix.
- **Failed (minor):** first kernel run of `SubsetSumPairGenStar` failed only on (89, 107) (the missing R = q branch above);
  an indentation slip in the `late_tree_gen.py` edit (caught before generating).
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit omega6-v2 files; 5 ⇒ alert). (2) The real prefix 3^16·5^11·19^8 with the same
  pipeline (pair layer + bounded pairs + star rewrite + tree), generalising `late_tree_gen.py`/`late_star_gen.py` from
  the hard-coded late prefix to a PREFIXES table (as `quad_probe.py` already has). Session 83 estimated ≈ 12–15 min of kernel for the
  bounded pairs alone: split into modules of < ~1 min each and measure the total before committing; if it exceeds what the
  CI can absorb, ask Pablo (card) before adding it to ErdosResearchExtra. NEVER run owf. Do not commit `.lake`.

## Session 87 (2026-11-25, 05:45–~06:15 UTC): Lean kernel-cost census of real prefixes; `pairOK2` (shape e_inf ≥ 2) (no owf run)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` not readable). Comment on card #175.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **Decision:** instead of generating the real prefix 3^16·5^11·19^8 (≈ 12–15 min of kernel, needs Pablo's OK for CI), first
  measure what the Lean pipeline would cost on MANY real prefixes, i.e. whether a Lean replay of ω = 6 is feasible at all.
- **New `scripts/lean_cost_census.py CKFILE E SAMPLE SEED LIMB`** (Python; read-only on a /tmp COPY of the gen-1 checkpoint, which is
  used only for prefix SHAPES because it comes from the buggy code): per sampled exact deficient 3-prime prefix, (c, g) from multi_plan,
  pair layer (`pair_cert_gen.py RANGES=1`), bounded pairs (`quad_probe.py`), cost model 0.3 s/pairOK + 0.04 s/bounded cell
  (sessions 82–83). Output: `notes/data/lean-cost-census-s87.txt` (30 prefixes, roots 3^16/3^20/3^22, seed 3).
  - Census fix: for p with `n p` deficient but `n p^f` eventually abundant (q-tail None), the q's to scan stop at
    max_{f<F} Q_f (F = first f with `stepAbOK`; q ≥ Q_f is `not_weird_tail` on `n p^f`), not at QHI. Before the fix,
    3^16·7^7·13^6 looked like 78k pairOK; after it, 3^20·7^12·13 needs QH = 883 and 83 pairOK. No prefix had an uncertified gap.
  - **Result:** every sampled prefix is closable by the existing pieces plus `pairOK2` (no failures). Kernel estimate per prefix
    is 2 s to 4630 s, mean ≈ 930 s. The heavy ones are 5^b·17^h prefixes ((c, g) = (283, 6), ≈ 14k bounded pairs, ≈ 90k cells) and
    5^b·19^h (≈ 2.5k bounded pairs). Roots have 1846 / 2146 / 2186 exact deficient 3-prime prefixes (E = 16 / 20 / 22).
    ⇒ ≈ 500 kernel-hours per root, ≈ 2·10^4 h for ~40 roots. **A Lean replay of ω = 6 with this design is infeasible by
    3–4 orders of magnitude.** Bounded pairs dominate (≈ 85 % of the estimate). Per-theorem overhead is not the issue: 0.04 s/cell is
    the GMP check itself. A gain would need mathematical aggregation over q (closed-form q-ranges of bounded pairs, like
    `lastOKR` did for lastOK), not engineering.
- **Shape e_inf ≥ 2** (the row e = 1 is limit-deficient in p): appears in 25 of the 30 prefixes, with 1–7 pairs each, and `pairOK` cannot take it.
  - New Lean `ErdosResearch/SubsetSumPair2.lean` (ErdosResearchExtra only; no sorry/native_decide; axioms propext/Classical.choice/
    Quot.sound; 36 s): `pairOK2` (start row `er`; rows e < er = limit rows in p via `stepRowOK` with p and q swapped; corner
    (fr, er); box [F, fr) × [er, ec)) and **`not_weird_of_pairOK2`** (all f, e ≥ 1, every prime r). With er = 1 it is `pairOK`.
  - Instance **`not_weird_real_prefix_109_797`**: the only non-bounded pair of the real prefix 3^16·5^11·19^8 that `pairOK` could not
    take (er = 2, f₀ = 6). So that prefix's whole pair layer is now coverable.
  - `scripts/pair2_probe.py` (Python twin + finder `find2`): on 6 prefixes (the real one, 3^20·5^20·17^4 with 7 such pairs, …), every
    old pairOK pair still passes with er = 1, and all 15 e_inf ≥ 2 pairs pass with er = 2.
  - `lake build ErdosResearchExtra` OK (9094 jobs); check-lean-sources OK. The default build is unchanged (it does not import the module).
    Elementary; new only as a formalisation.
- **Failed:** nothing in Lean (compiled first try). The census overcount described above was fixed.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit omega6-v2 files; 5 ⇒ alert). (2) Strategic: Lean can certify single real
  sub-trees, but not the whole ω = 6 search. If v2 closes, ω = 6 is computational evidence (validated C/Python), not a Lean theorem,
  unless a q-aggregation for bounded pairs cuts the cost ≥ 1000×. Measure in Python first: per p, do consecutive bounded q share
  (f₀, e₀) and a monotone r₁ formula, so that a q-range lemma covers them? First data (real prefix 3^16·5^11·19^8, per p: bounded q, quadrant corner (f₀, e₀), rows, cols): p = 97: 968 bounded q, 719 with shape (4, 2, 3 rows, 1 col) and 215 with (5, 2, 4, 1), interleaved near the q-tail; p = 101: 239 q, (3, 2) 128 + (4, 2) 100; p = 199: 26/27 q are (2, 2). So shapes are nearly constant over long q-runs, but r₁ varies with q. A q-range lemma would need its conditions to be monotone in q, so that only the endpoints are checked (as `pointOK` is in r); that is not checked yet. (3) Otherwise, consider the shortlist of other problems
  (docs/candidatos-siguiente-problema.md; still waiting for Pablo). NEVER run owf. Do not commit `.lake`.

## Session 88 (2026-11-25, 06:57–~07:30 UTC): lifting census: prefix exponents aggregate only 13–24× (no owf run, no Lean)

- **Read:** `sh scripts/owf-queue.sh read` → exit 8 again (`/lean/state/owf/v2/omega6.ck` not readable). Comment on card #175.
  No owf run, no data changes. Palomar: done since session 18, unchanged.
- **Question:** session 87 found that a Lean replay of ω = 6 costs ≈ 1.4·10^4 kernel-hours. Is there an aggregation that saves
  ≥ 1000×? Session 87's census already hinted at one: prefixes with the same primes but different exponents have almost the
  same pair layer (every 3^a·5^b·17^h has 14131–14135 bounded pairs). So, before q-aggregation, I measured aggregation over the
  **prefix exponents** ("lifting": one certificate for all exponents above thresholds, valid for every ratio ρ = σ(n)/n in
  [ρ₀, L), L = ∏ p/(p−1)).
- **New `scripts/lift_census.py CKFILE triples | flips CAP NS SEED | families TH…`** (Python; read-only on a /tmp COPY of the
  gen-1 checkpoint, prefix SHAPES only; never runs owf). Output: `notes/data/lift-census-s88.txt`.
  - **triples:** the 51339 exact deficient 3-prime prefixes of roots 3^1..3^28 use only **20 prime triples** (19 per root from
    3^6 on). (3,5,17) has 9530 and (3,5,19) has 7225. Three triples have L > 2, namely (3,5,7), (3,5,11) and (3,5,13): there n is
    eventually abundant, so they have finitely many deficient prefixes (1519 in total).
  - **flips** (pair categories pab / bounded / free / q-tail for q < 3000, at ρ versus at L): once the relative gap (L−ρ)/L < 10^-6, the
    category map equals the limit one (115/117 sampled prefixes with 0 flips, max 1). At gaps of 10^-3 to 10^-2 the median is 11
    flips; at 10^-2 to 10^-1 it is 1122. So the pair layer does stabilise in the exponents. Caveat: only q < 3000 was checked, and
    pairs near the q-tail can flip at any gap (the tail moves with ρ).
  - **families** (exponent e of p FREE iff p^(e+1) ≥ TH, otherwise fixed): 51339 prefixes give 4078 families (TH 10^6), 6681 (10^7)
    and 9500 (10^8). Only 10–14 families are all-free. Most prefixes have one small exponent somewhere (e.g. 19^1, 47^2), so the
    gap stays ≥ 10^-6 and the family keeps that exponent fixed.
  - **Kernel estimate** (session-87 cost per prefix by triple, charged ONCE per family, which is optimistic: a uniform
    certificate must hold on a whole ρ-interval and is likely to cost more than one prefix): 14344 h → **592 h (TH 10^6, 24×)**,
    1074 h (10^7, 13×), 1613 h (10^8, 9×).
- **Conclusion (decision):** lifting gives 1–1.5 orders of magnitude, not 3. Session 87's q-runs (two shapes over ~1000 q for
  p = 97) suggest at most about another order from q-aggregation. Even combined, that leaves ≥ 50–100 kernel-hours plus new
  ρ-interval lemmas that do not exist yet. **I stop developing the Lean replay of the full ω = 6 search.** If the v2 workers close
  ω = 6, the result is computational evidence (validated C/Python), and the Lean modules certify only sample sub-trees. That
  is honest and enough for a "partial result" note, which would in any case only reproduce Liddy–Riedl's ω ≥ 6 → ω ≥ 7 as
  evidence. Nothing here is a new theorem.
- **Failed:** the first probe (bounded-pair r₁ at L vs at the prefix) was too slow (trial division up to q-tails ≈ 10^7 at L)
  and compared the wrong direction (bounded at L ⇒ bounded at ρ, not the converse). It was replaced by the category map with a sieve.
- **Next:** (1) `read` (exit 8 ⇒ #175; 0 ⇒ commit the omega6-v2 files; 5 ⇒ alert). (2) #470 Lean work is parked: only maintenance and
  the paper task if v2 closes. (3) The research value now lies in another problem: `docs/candidatos-siguiente-problema.md` is still
  waiting for Pablo's choice. Do not start a candidate without it. NEVER run owf. Do not commit `.lake`.

## Session 89 (2026-11-25, 08:14–~08:20 UTC): upkeep only (no owf run, no Lean, no data changes)

- `sh scripts/owf-queue.sh read` → exit 8 again (/lean/state/owf/v2/omega6.ck missing). Comment on card #175.
- Board: #175 (v2 deploy) and #192 (choice of the next problem) still unanswered. Per session 88's decision, #470 Lean work stays
  parked and no shortlist candidate is started without Pablo's choice, so this session adds no research.
- main `7a601f854f…`: "Lean" and "Palomar preflight" both green (GitHub API). Palomar package unchanged since session 18.
- **Next:** unchanged from session 88.

## Session 90 (2026-11-25, 09:11–~09:20 UTC): upkeep only (no owf run, no Lean, no data changes)

- `sh scripts/owf-queue.sh read` → exit 8 again (/lean/state/owf/v2/omega6.ck missing). Comment on card #175.
- Board: #175 (v2 deploy) and #192 (choice of the next problem) still unanswered, so per session 88 nothing new is started.
- main `26f5ce3f4842e2a254e8027a9e8a9fe6c822d3ad`: "Lean" and "Palomar preflight" both green (GitHub API). Palomar package
  unchanged since session 18.
- **Next:** unchanged from session 88.

## Session 91 (2026-11-25, 10:08–~10:15 UTC): upkeep only (no owf run, no Lean, no data changes)

- `sh scripts/owf-queue.sh read` → exit 8 again (/lean/state/owf/v2/omega6.ck missing). Comment on card #175.
- Board: #175 (v2 deploy) and #192 (choice of the next problem) still unanswered, so per session 88 nothing new is started.
- main `b70ebf3a68649ba2cfd30db3fb6b3dcf13b7abcb`: "Lean" and "Palomar preflight" both green (GitHub API). Palomar package
  unchanged since session 18.
- **Next:** unchanged from session 88.

## Session 92 (2026-11-25, 20:14–~20:40 UTC): v2 workers running; next work chosen (Mathlib upstream)

- `sh scripts/owf-queue.sh read` → **exit 0** (the v2 workers are deployed). Generation-2 roots **3^1…3^8 DONE**, nfail 0
  (root 8: 142.8M nodes, 12:57→19:34 for roots 1–8 on 2 workers). owf-0 is on 3^10, owf-1 on 3^9. No FOUND/CLOSED/ERROR.
  Files `notes/data/omega6-v2.ck.gz` (22284 lines, 433 KB, gzip OK, 0 dups) and `omega6-v2-roots.txt` are new and must be in the PR.
  Card #175 closed. **Size:** the single .gz was going to exceed `read`'s 900 KB cap within about a day, so `read`
  now writes fixed parts of 40000 lines (`omega6-v2.ck.gz`, `omega6-v2-2.ck.gz`, …; frozen once full). Tested on a fake volume:
  split into 3 parts at 10000 lines, the concatenation equals the volume, a rerun is idempotent (byte-identical), an append
  rewrites only the last parts, and a tampered frozen part makes it exit 4. A real `read` afterwards gave exit 0 (22369 lines, 1 part).
- Pace: the v2 root costs grow (≈ 2.5 h of worker time for root 8), and the loop closes at E ≥ 42 (root-loop-3.md),
  so expect several days to weeks. Nothing to do in sessions but `read`.
- Next work (card #192 closed, decided by me as the task asked): **Mathlib upstream** of the general lemmas, see
  `notes/mathlib-upstream.md` and `ErdosResearch/Upstream.lean`. Card #197 asks Pablo to approve a Mathlib PR.

## Session 93 (2026-11-25, 23:00 UTC): read only (no owf run)

- `sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. Gen-2 roots **3^1…3^9 DONE** (root 9 at 20:33, 101.9M nodes,
  nfail 0). owf-0 on 3^10 (86.2M nodes, at (5,24),(17,11)), owf-1 on 3^11 (71.2M nodes, at (5,19),(19,10)).
  `omega6-v2.ck.gz` 22369 → 25502 lines (500 KB, part 1 of ≤ 40000 lines), `omega6-v2-roots.txt` + root 9.
- Session work went to the Mathlib upstream (see notes/mathlib-upstream.md, session 93).

## Session 94 (2026-11-26, 00:00–~00:20 UTC): read only for #470

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. Gen-2 roots 3^1…3^9 DONE (nfail 0); owf-0 on 3^10
(log at (5,27),(17,9)), owf-1 on 3^11 (log at (5,23),(17,8)). `notes/data/omega6-v2.ck.gz` 25502 → 26046 lines (515 KB,
part 1). No #470 Lean changes. The session's work went to the second Mathlib patch (notes/mathlib-upstream.md, session 94).

## Session 95 (2026-11-26, 01:06–~01:15 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. Gen-2 roots 3^1…3^9 DONE (nfail 0); owf-0 on 3^10
(111.0M nodes, log at (5,29),(19,11)), owf-1 on 3^11 (98.8M nodes, log at (5,26),(17,5)). `notes/data/omega6-v2.ck.gz`
26046 → 26482 lines (528 KB, part 1). Roots file unchanged. Card #197 (Mathlib PR) still unanswered, so nothing new
started: both Mathlib patches are ready and #470 Lean stays parked.

## Session 96 (2026-11-26, 12:32–~12:40 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 roots 3^1…3^13 DONE** (nfail 0; 3^10 02:03, 3^11 04:22,
3^12 08:23, 3^13 11:20 UTC). owf-0 on 3^14 (82.0M nodes, log at (5,21),(17,5)), owf-1 on 3^15 (39.6M nodes, log at (5,11),(17,16)).
`notes/data/omega6-v2.ck.gz` 26482 → 37016 lines (764 KB, still part 1; part 2 starts automatically at 40000 lines, ≈ 825 KB).
Pace: ≈ 1.2·10^8 nodes and ≈ 3–5 h per root per worker; with the closing exponent ≥ 42 (session 70) that is ≥ 29 roots left,
i.e. roughly ≥ 2–3 days of the 2 workers, probably more as roots grow. Card #197 (Mathlib PR) still unanswered: nothing new started.

## Session 97 (2026-11-26, 13:27–~13:35 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 96 (3^1…3^13 DONE, nfail 0).
owf-0 on 3^14 (91.0M nodes, log at (5,23),(17,4)), owf-1 on 3^15 (55.0M nodes, log at (5,15),(17,3)).
`notes/data/omega6-v2.ck.gz` 37016 → 37472 lines (775 KB, part 1). Roots file unchanged. Card #197 (Mathlib PR) still
unanswered: nothing new started (Mathlib patches ready; #470 Lean replay parked since session 88).

## Session 98 (2026-11-26, 14:24–~14:30 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 96 (3^1…3^13 DONE, nfail 0).
owf-0 on 3^14 (99.0M nodes, log at (5,24),(17,12)), owf-1 on 3^15 (67.0M nodes, log at (5,17),(17,11)).
`notes/data/omega6-v2.ck.gz` 37472 → 37723 lines (782 KB, part 1). Roots file unchanged. Card #197 (Mathlib PR) still
unanswered: nothing new started (Mathlib patches ready and re-checked, see notes/mathlib-upstream.md session 98).

## Session 99 (2026-11-26, 15:21–~15:30 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 96 (3^1…3^13 DONE, nfail 0).
owf-0 on 3^14 (107.8M nodes, log at (5,26),(17,8)), owf-1 on 3^15 (77.2M nodes, log at (5,19),(17,11)).
`notes/data/omega6-v2.ck.gz` 37723 → 38036 lines (790 KB, part 1; gzip -t OK, 0 dups, old file exact prefix). Roots file
unchanged. Card #197 (Mathlib PR) still unanswered: nothing new started (Mathlib patches ready; #470 Lean replay parked).

## Session 100 (2026-11-26, 16:17–~16:25 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 96 (3^1…3^13 DONE, nfail 0).
owf-0 on 3^14 (115.2M nodes, log at (5,27),(19,7)), owf-1 on 3^15 (86.2M nodes, log at (5,21),(17,7)).
`notes/data/omega6-v2.ck.gz` 38036 → 38284 lines (797 KB, part 1; gzip -t OK, 0 dups, old file exact prefix). Roots file
unchanged. Card #197 (Mathlib PR) still unanswered: nothing new started (Mathlib patches ready; #470 Lean replay parked).

## Session 101 (2026-11-26, 17:14–~17:20 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 96 (3^1…3^13 DONE, nfail 0).
owf-0 on 3^14 (123.6M nodes, log at (5,29),(17,8)), owf-1 on 3^15 (93.8M nodes, log at (5,22),(17,15)).
`notes/data/omega6-v2.ck.gz` 38284 → 38515 lines (804 KB, part 1; gzip -t OK, 0 dups, old file exact prefix). Roots file
unchanged. Card #197 (Mathlib PR) still unanswered: nothing new started (Mathlib patches ready; #470 Lean replay parked).

## Session 102 (2026-11-26, 18:12–~18:20 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Root 3^14 DONE** (17:47:55 UTC, 127.9M nodes, nfail 0) ⇒
gen-2 roots 3^1…3^14 done. owf-0 now on 3^16 (23.4M nodes, log at (5,8),(17,7)), owf-1 on 3^15 (103.0M nodes, log at (5,24),(17,12)).
`notes/data/omega6-v2.ck.gz` 38515 → 40000 lines (835 KB; gzip -t OK, 0 dups, old file exact prefix): **part 1 is now full and
frozen**; the next `read` starts `omega6-v2-2.ck.gz` automatically. Roots file + root 14. Card #197 (Mathlib PR) still unanswered:
nothing new started (Mathlib patches ready; #470 Lean replay parked since session 88).

## Session 103 (2026-11-26, 19:09–~19:15 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 102 (3^1…3^14 DONE, nfail 0).
owf-0 on 3^16 (42.8M nodes, log at (5,12),(17,14)), owf-1 on 3^15 (109.6M nodes, log at (5,25),(17,16)).
Part 1 `notes/data/omega6-v2.ck.gz` frozen at 40000 lines (byte-identical to HEAD); **new part 2 `notes/data/omega6-v2-2.ck.gz`**
(396 lines, 10 KB; gzip -t OK, 0 duplicates across both parts). Roots file unchanged. Card #197 (Mathlib PR) still unanswered:
nothing new started (Mathlib patches ready; #470 Lean replay parked since session 88).

## Session 104 (2026-11-26, 23:00–~23:10 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root since session 102 (3^1…3^14 DONE, nfail 0).
owf-0 on 3^16 (89.2M nodes, log at (5,23),(17,13)), owf-1 on 3^15 (139.4M nodes, log at (5,30),(17,7)); 3^15 has been running
since ≈ 11:20 UTC (≈ 11.5 h), the slowest root so far. Part 1 `notes/data/omega6-v2.ck.gz` frozen at 40000 lines (byte-identical
to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz` 396 → 1659 lines (45 KB; gzip -t OK, 0 duplicates across both parts). Roots file
unchanged. Card #197 (Mathlib PR) still unanswered: nothing new started (Mathlib patches ready; #470 Lean replay parked since session 88).

## Session 105 (2026-11-26, 23:55–~00:00 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (3^1…3^14 DONE, nfail 0). owf-0 on 3^16 (97.6M nodes,
log at (5,25),(17,10)), owf-1 on 3^15 (144.8M nodes, log at (5,31),(17,7); ≈ 12.5 h, slowest root so far). Part 1 frozen
(byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz` 1659 → 1892 lines (53 KB; 0 duplicates across both parts).
Roots file unchanged. Card #197 still unanswered: upkeep only (Mathlib patches ready; #470 Lean replay parked since session 88).

## Session 106 (2026-11-27, 00:51–~01:00 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 root 3^15 DONE** (00:48 UTC, 150.3M nodes, nfail 0) ⇒
roots 3^1…3^15 done. owf-0 on 3^16 (104.6M nodes, log at (5,26),(19,9)), owf-1 on 3^17 (6.2M nodes). Part 1 frozen
(byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz` 1892 → 3055 lines (78 KB; gzip OK; 0 duplicates across both
parts); `omega6-v2-roots.txt` + root 15. Card #197 still unanswered: upkeep only (Mathlib patches ready; #470 Lean replay parked).

## Session 107 (2026-11-27, 01:47–~01:55 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 root 3^16 DONE** (01:31 UTC, 110.8M nodes, nfail 0) ⇒
roots 3^1…3^16 done. owf-0 on 3^18 (17.2M nodes), owf-1 on 3^17 (33.8M nodes). Part 1 frozen (byte-identical to HEAD); part 2
`notes/data/omega6-v2-2.ck.gz` 3055 → 4990 lines (121 KB; gzip OK; 0 duplicates across both parts); `omega6-v2-roots.txt` + root 16.
Card #197 still unanswered: upkeep only (Mathlib patches ready; #470 Lean replay parked).

## Session 108 (2026-11-27, 02:43 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(36.8M nodes), owf-1 on 3^17 (49.2M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
4990 → 5611 lines (135 KB; 0 duplicates across both parts). Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 109 (2026-11-27, 03:40 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(50.6M nodes), owf-1 on 3^17 (62.4M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
5611 → 6082 lines (147 KB; 0 duplicates across both parts). Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 110 (2026-11-27, 04:36 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(61.6M nodes), owf-1 on 3^17 (72.4M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
6082 → 6468 lines (157 KB; 0 duplicates across both parts). Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 111 (2026-11-27, 05:31 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(70.0M nodes), owf-1 on 3^17 (81.2M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
6468 → 6719 lines (164 KB; old part 2 is an exact prefix; 0 duplicates across both parts). Roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 112 (2026-11-27, 06:26 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(78.2M nodes), owf-1 on 3^17 (89.2M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
6719 → 7019 lines (172 KB; old part 2 is an exact prefix; 0 duplicates across both parts). Roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 113 (2026-11-27, 07:22 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(86.4M nodes), owf-1 on 3^17 (97.0M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
7019 → 7326 lines (181 KB; old part 2 is an exact prefix; 0 duplicates across both parts). Roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 114 (2026-11-27, 08:20 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^16 DONE, nfail 0). owf-0 on 3^18
(94.0M nodes), owf-1 on 3^17 (104.2M nodes). Part 1 frozen (byte-identical to HEAD); part 2 `notes/data/omega6-v2-2.ck.gz`
7326 → 7567 lines (189 KB; old part 2 is an exact prefix; 0 duplicates across both parts). Roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 115 (2026-11-27, 23:00 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 roots 3^17, 3^18, 3^19 DONE** (09:08, 12:40, 20:12 UTC;
nfail 0) ⇒ roots 3^1…3^19 done. owf-0 on 3^20 (114.2M nodes), owf-1 on 3^21 (50.8M nodes). Part 1 frozen (byte-identical to HEAD);
part 2 `notes/data/omega6-v2-2.ck.gz` 7567 → 15928 lines (398 KB; gzip OK; old part 2 is an exact prefix; 0 duplicates across both
parts) + `omega6-v2-roots.txt` (+ roots 17–19). Part 2 reaches its 40000-line cap in ≈ 3 days (part 1 was 835 KB at the cap, so under
1 MB). Card #197 still unanswered: upkeep only.

## Session 116 (2026-11-27, 23:58 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^19 DONE, nfail 0). owf-0 on 3^20
(120.2M nodes), owf-1 on 3^21 (60.4M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz` 15928 → 16172 lines
(405 KB; gzip OK; old part an exact prefix; 0 duplicates across parts). Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 117 (2026-11-28, 00:55 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^19 DONE, nfail 0). owf-0 on 3^20
(126.0M nodes), owf-1 on 3^21 (69.0M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz` 16172 → 16413 lines
(413 KB; gzip OK; old part an exact prefix; 0 duplicates across parts). Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 118 (2026-11-28, 01:52 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^19 DONE, nfail 0). owf-0 on 3^20
(130.8M nodes), owf-1 on 3^21 (76.6M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz` 16413 → 16642 lines
(419 KB; gzip OK; old part an exact prefix; 0 duplicates across parts). Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 119 (2026-11-28, 02:50 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 root 3^20 DONE** (02:24 UTC, nfail 0) ⇒ roots 3^1…3^20 done.
owf-0 on 3^22 (19.2M nodes), owf-1 on 3^21 (83.6M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
16642 → 18065 lines (453 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file + root 20.
Card #197 still unanswered: upkeep only.

## Session 120 (2026-11-28, 03:47 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^20 DONE, nfail 0).
owf-0 on 3^22 (34.2M nodes), owf-1 on 3^21 (89.4M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
18065 → 18384 lines (462 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 121 (2026-11-28, 04:44–~04:50 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^20 DONE, nfail 0).
owf-0 on 3^22 (45.2M nodes), owf-1 on 3^21 (96.2M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
18384 → 18703 lines (471 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 122 (2026-11-28, 05:40–~05:45 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^20 DONE, nfail 0).
owf-0 on 3^22 (54.6M nodes), owf-1 on 3^21 (102.2M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
18703 → 18942 lines (478 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file unchanged.
Card #197 still unanswered: upkeep only.

### Session 123 (2026-11-28, 06:37–~06:45 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^20 DONE, nfail 0).
owf-0 on 3^22 (63.2M nodes), owf-1 on 3^21 (108.0M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
18942 → 19177 lines (485 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file unchanged.
Card #197 still unanswered: upkeep only.

### Session 124 (2026-11-28, 07:32–~07:40 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^20 DONE, nfail 0).
owf-0 on 3^22 (71.2M nodes), owf-1 on 3^21 (113.2M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
19177 → 19410 lines (492 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file unchanged.
Card #197 still unanswered: upkeep only.

### Session 125 (2026-11-28, 08:27–~08:30 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^20 DONE, nfail 0).
owf-0 on 3^22 (77.4M nodes), owf-1 on 3^21 (118.2M nodes). Part 1 frozen (unchanged); part 2 `notes/data/omega6-v2-2.ck.gz`
19410 → 19575 lines (497 KB; gzip OK; old part an exact prefix; 0 duplicates across parts); roots file unchanged.
Card #197 still unanswered: upkeep only.

### Session 126 (2026-11-28, 23:00–~23:10 UTC): read; checkpoint part size fixed before it hit the 1 MB cap

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 roots 3^21 and 3^22 DONE** (nfail 0) ⇒ roots 3^1…3^22 done.
owf-0 on 3^24 (54.0M nodes), owf-1 on 3^23 (108.8M nodes). Checkpoint 59575 → 65581 lines.
**Problem found:** part 2 was at 660 KB for 25581 lines (≈ 26 B/line, versus ≈ 21 for part 1). At 40000 lines it would be ≈ 1.03 MB,
so in about 1.5 days `read` would have stopped with exit 4 (MAXGZ 900 KB). **Fix:** `scripts/owf-queue.sh` now has `OWF_PART2_LINES` (default
20000) for parts ≥ 2. Part 1 stays at 40000 and is byte-identical. Part 2 was the last part (not frozen), so it was rewritten to its first
20000 lines (511 KB; the old 19575-line committed part is an exact prefix). New part 3 `omega6-v2-3.ck.gz` has 5581 lines (150 KB).
Checks: concatenation of the 3 parts = previous concatenation (byte-identical), 0 duplicates, second `read` rewrites nothing (idempotent).
Docs banner in notes/omega6-job.md updated. No owf run, no Lean change.

### Session 127 (2026-11-28, 23:59–~00:05 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^22 DONE, nfail 0).
owf-0 on 3^24 (62.4M nodes), owf-1 on 3^23 (114.0M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 5581 → 5813 lines (157 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

### Session 128 (2026-11-29, 00:56–~01:00 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^22 DONE, nfail 0).
owf-0 on 3^24 (69.0M nodes), owf-1 on 3^23 (118.8M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 5813 → 5977 lines (162 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

### Session 129 (2026-11-29, 01:53–~01:58 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^22 DONE, nfail 0).
owf-0 on 3^24 (74.8M nodes), owf-1 on 3^23 (123.2M nodes; ≈ 14 h). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 5977 → 6143 lines (168 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

### Session 130 (2026-11-29, 02:49–~02:55 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^22 DONE, nfail 0).
owf-0 on 3^24 (81.8M nodes), owf-1 on 3^23 (126.4M nodes; ≈ 15 h). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 6143 → 6295 lines (173 KB; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

### Session 131 (2026-11-29, 03:47–~03:50 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^22 DONE, nfail 0).
owf-0 on 3^24 (87.0M nodes), owf-1 on 3^23 (130.6M nodes; ≈ 15.7 h). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 6295 → 6448 lines (178 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 132 (2026-11-29, 04:42–~04:50 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 root 3^23 DONE** (04:16 UTC, nfail 0) ⇒ roots 3^1…3^23 done.
owf-0 on 3^24 (92.4M nodes), owf-1 on 3^25 (17.6M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 6448 → 7920 lines (213 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file + root 23. Card #197 still unanswered: upkeep only. Closing exponent ≥ 42 ⇒ ≥ 19 roots left.

## Session 133 (2026-11-29, 05:38–~05:45 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^23 DONE, nfail 0). owf-0 on 3^24
(97.4M nodes), owf-1 on 3^25 (31.6M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 7920 → 8230 lines (222 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 134 (2026-11-29, 06:33–~06:40 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^23 DONE, nfail 0). owf-0 on 3^24
(102.4M nodes), owf-1 on 3^25 (41.6M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 8230 → 8470 lines (229 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 135 (2026-11-29, 07:30–~07:35 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^23 DONE, nfail 0). owf-0 on 3^24
(107.4M nodes), owf-1 on 3^25 (51.4M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 8470 → 8710 lines (236 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 136 (2026-11-29, 08:27–~08:35 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^23 DONE, nfail 0). owf-0 on 3^24
(112.2M nodes), owf-1 on 3^25 (58.6M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 8710 → 8886 lines (242 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 137 (2026-11-29, 23:00 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 roots 3^24 (13:21 UTC) and 3^25 (22:19 UTC) DONE**, nfail 0
⇒ roots 3^1…3^25 done. owf-0 on 3^26 (94.4M nodes), owf-1 on 3^27 (20.2M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged;
part 3 `notes/data/omega6-v2-3.ck.gz` 8886 → 14412 lines (399 KB; gzip OK; old part an exact prefix; 0 duplicates across parts;
≈ 555 KB projected at 20000 lines, under the cap) + roots file (+ 24, 25). Closing exponent ≥ 42 ⇒ ≥ 17 roots left (≈ 4+ days at
≈ 9 h/root/worker). Card #197 still unanswered: upkeep only.

## Session 138 (2026-11-30, 00:00 UTC): read only

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(100.4M nodes), owf-1 on 3^27 (33.2M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 14412 → 14748 lines (409 KB; gzip OK; old part an exact prefix; 0 duplicates across parts);
roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 138 (2026-11-30, 00:58–~01:05 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(103.6M nodes), owf-1 on 3^27 (43.0M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 14748 → 14915 lines (413 KB; gzip OK; old part an exact prefix; 0 duplicates across parts;
≈ 28 B/line ⇒ ≈ 555 KB at the 20000-line freeze, under the 1 MB cap). Roots file unchanged. Card #197 still unanswered:
upkeep only.

## Session 139 (2026-11-30, 01:55–~02:00 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(108.2M nodes), owf-1 on 3^27 (51.2M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 14915 → 15146 lines (420 KB; gzip OK; old part an exact prefix; 0 duplicates across parts).
Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 140 (2026-11-30, 02:51–~02:55 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(112.6M nodes), owf-1 on 3^27 (57.6M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 15146 → 15307 lines (426 KB; gzip OK; 0 partial/duplicate lines dropped). Roots file unchanged.
Card #197 still unanswered: upkeep only.

## Session 140 (2026-11-30, 03:49–~03:55 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(117.0M nodes), owf-1 on 3^27 (65.0M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 15307 → 15533 lines (433 KB; gzip OK; old part an exact prefix; 0 dups across parts). Roots file
unchanged. Projected part 3 size at 20000 lines ≈ 560 KB (< 1 MB). Card #197 still unanswered: upkeep only.

## Session 141 (2026-11-30, 04:46–~04:55 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(121.2M nodes), owf-1 on 3^27 (71.0M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 15533 → 15693 lines (438 KB; gzip OK; old part an exact prefix; 0 dups across parts). Roots file
unchanged. Card #197 still unanswered: upkeep only. (Session numbering in this file had duplicates for 138/140; this is the 141st.)

### Session 142 (2026-11-30, 05:43 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(125.2M nodes), owf-1 on 3^27 (76.4M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 15693 → 15850 lines (443 KB; gzip OK; old part an exact prefix; 0 dups across parts). Roots file
unchanged. Card #197 still unanswered: upkeep only.

### Session 143 (2026-11-30, 06:38 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(127.8M nodes), owf-1 on 3^27 (81.4M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 15850 → 15944 lines (447 KB; gzip OK; old part an exact prefix; 0 dups across parts). Roots file
unchanged. Card #197 still unanswered: upkeep only.

### Session 144 (2026-11-30, 07:35 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^25 DONE, nfail 0). owf-0 on 3^26
(131.6M nodes), owf-1 on 3^27 (86.2M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 15944 → 16088 lines (451 KB; gzip OK; old part an exact prefix; 0 dups across parts). Roots file
unchanged. Card #197 still unanswered: upkeep only.

### Session 145 (2026-11-30, 08:30 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 root 3^26 DONE** (08:06 UTC, nfail 0) ⇒ roots 3^1…3^26
done. owf-0 on 3^28 (15.6M nodes), owf-1 on 3^27 (90.8M nodes). Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3
`notes/data/omega6-v2-3.ck.gz` 16088 → 17488 lines (488 KB; gzip OK; old part an exact prefix; 0 dups across parts) +
`omega6-v2-roots.txt` (+ root 26). Card #197 still unanswered: upkeep only. Closing exponent ≥ 42 ⇒ ≥ 16 roots left.

### Session 146 (2026-11-30, 23:00 UTC): read only (no owf run, no Lean)

`sh scripts/owf-queue.sh read` → exit 0, no FOUND/CLOSED/ERROR. No new root (gen-2 3^1…3^26 DONE, nfail 0). Both owf pods were
recreated at ≈ 20:25 UTC (age 2h, 0 restarts; the logs show a second `=== attempt` line for roots 27 and 28) and resumed from the
checkpoint, so node counters restarted: owf-0 on 3^28 (10.2M nodes since restart), owf-1 on 3^27 (6.2M since restart; root 27 running
since 11-29 22:19). Not an error. Parts 1 (40000) and 2 (20000) frozen, unchanged; part 3 `notes/data/omega6-v2-3.ck.gz`
17488 → 19867 lines (566 KB; gzip OK; old part an exact prefix; 0 dups across parts). It freezes at 20000 lines, so the next `read`
creates part 4. Roots file unchanged. Card #197 still unanswered: upkeep only.

## Session 148 (2026-12-01 01:15 UTC)
No `read` this session (the last was at 23:00 UTC, session 146; the rule is every ~6 h, so next at ~05:00 UTC or later; part 4 is
expected). The session's work went into Mathlib patch 3 (see `notes/mathlib-upstream.md`).

## Session 149 (2026-12-01 02:16 UTC)
No `read` (the last was at 23:00 UTC; next ≈ 05:00 UTC or later, and part 4 must be committed). The work went into Mathlib
patch 3: Servais's bound (see `notes/mathlib-upstream.md`).

## Session 151 (2026-12-01 03:26 UTC)
Work: ω ≥ 4 for odd perfect numbers, proved in Lean (Extra lib; see `notes/mathlib-upstream.md`).
**`read` at 04:45 UTC** (5 h 45 min after the previous one) → exit 0, no FOUND/CLOSED/ERROR. **Gen-2 root 3^27 DONE** (2026-11-30 23:51 UTC, nfail 0)
⇒ roots 3^1…3^27 are done. Its counters (n = 8.9M, `skip` 166) only cover the run after the pods were recreated at ≈ 20:25 UTC. `skip` counts
depth ≤ 3 subtrees already recorded True in the checkpoint and skipped on restart (`odd_weird_family.py` l. 207), so it is expected, not
an error. owf-0 is on 3^28 (25.8M nodes), owf-1 on 3^29 (55.4M nodes). Parts 1 (40000) and 2 (20000) are unchanged. **Part 3 is now frozen at 20000 lines**
(570 KB). **New part 4** `notes/data/omega6-v2-4.ck.gz` has 2066 lines (58 KB); total 82066 lines, frozen prefix OK, 0 dropped; gzip OK. Also
`omega6-v2-roots.txt` (+ root 27). All of these are in this session's change. Closing exponent ≥ 42 ⇒ ≥ 14 roots left. Next `read` ≈ 10:45 UTC or later.

## Session 152 (2026-12-01 05:43 UTC)
No `read` (the last was at 04:45 UTC; next ≈ 10:45 UTC or later). Work and findings:
- **Tried a new line, then dropped it:** proving "solved" variants that are still `sorry` in google-deepmind/formal-conjectures.
  I proved three in Lean (v4.35, about 20–30 s each, standard axioms): Erdős 292 `mul`/`prime_pow`/`two_mul` (Egyptian fractions;
  `prime_pow` uses `padicValRat.lt_sum_of_lt`), 1136 `multiples_of_three` (`AvoidsPowersOfTwo` plus density 1/3), and 1148 `weaker`
  (x = ⌊√n⌋, split on the parity of n − x²). **Then the GitHub issue search showed open PRs for all three** in formal-conjectures (#7059 and #8193
  for 292, #6870 for 1136, #8327 for 1148). There are also several more for 1148, and plby/lean-proofs covers many problems. They are duplicates
  with no value, so I deleted the modules (repo Lean unchanged). **Lesson:** before proving any formal-conjectures statement, run
  `curl "https://api.github.com/search/issues?q=<N>+repo:google-deepmind/formal-conjectures"` first. The "elementary solved
  variant" niche is saturated (many AI agents open PRs daily).
- **Literature (for the #470 paper task if v2 closes):** arXiv `abs:weird AND abs:odd` returns nothing new since 2022 (1803.00324,
  2207.12906, 1504.02761, 1802.07178). OpenAlex has a new non-refereed Zenodo preprint: "Unconditional 43-Smooth Exclusion and
  Structural Obstructions for Odd Weird Numbers (Erdős Problem #470)", doi 10.5281/zenodo.24589880, 2026-11-27, author "Nawaf".
  It has no abstract in OpenAlex and zenodo.org is not reachable through the egress. If v2 closes, read and cite it before claiming
  anything (it may overlap with a "no odd weird with small primes" statement).
- **Egress probe (to decide on a non-math project):** reachable: api.github.com, raw.githubusercontent.com, codeload.github.com, pypi.org.
  Not reachable (000): huggingface.co, gitlab.com, wikidata/wikipedia/dumps.wikimedia, Xunta open data, zenodo.org. A Galician
  resources project would only have GitHub (e.g. the proxectonos org: 24 repos, low activity, ~4 open issues in total). It is not viable without
  asking Pablo for more egress hosts.
- **Candidate for a non-math line (evaluated, not started):** the Galician module of LanguageTool
  (languagetool-org/languagetool, `languagetool-language-modules/gl`). Its `grammar.xml` is 283 KB, against pt 2.8 MB, es 2.1 MB and ca 9.6 MB.
  Since 2024 its own commits are only version bumps. One human contributor (Gallaecio, KDE Galician translations) opened 2 PRs fixing false positives
  in Nov 2026 (#12258, #12261). This would be real social value (a free Galician grammar checker) and testable (each rule carries
  `<example>`s that the module's test suite checks). **Blockers:** there is no Java/Maven here (repo.maven.apache.org → 000), so the tests
  cannot run, and any PR needs Pablo's approval. Needed from Pablo: egress for Maven Central plus a JDK, or an OK to work only on
  rule files checked by a local script. Not started.

## Session 154 (2026-12-06 23:31 – ~23:55 UTC): owf read + result-note skeleton (no owf run)

- **owf `read` (23:31 UTC, first since 2026-12-01 04:45):** exit 0, no FOUND/CLOSED/ERROR. Roots 3^28 … 3^36 are DONE, all nfail 0
  (28–30 have `skip` > 0 from the restart; 31–36 have skip 0). owf-0 is on 3^38, owf-1 on 3^37. Checkpoint 82066 → 111249 lines. **Part 4 is now frozen
  at 20000 lines** (619 KB); **new part 5** `notes/data/omega6-v2-5.ck.gz` has 11249 lines (357 KB). These and `omega6-v2-roots.txt` are in this
  change. Pace is about 0.5–1 day per root per worker, so roots 37–42 should take ≈ 3–4 more days if the closing exponent is 42.
- **Result-note skeleton:** `paper/omega6-draft.md` (DRAFT, conditional; never upload). It covers the reduction, the method, the data, the trust level of
  each part (Lean for ω ≤ 4; computer only for ω = 5, 6; `validate-owf.sh` compares two implementations of the SAME algorithm,
  so it is not an independent check), and the literature TODOs.
- **Card #273 for Pablo:** access to the Zenodo preprint 10.5281/zenodo.24589880 (egress or PDF in `notes/refs/`), needed before any novelty claim.
- **Tried and dropped:** formal-conjectures 787 `integers`, which was already merged in lefttosolve2/open-math-agents (see `notes/formal-conjectures-sweep.md`).
- **Next:** `read` again ≥ 6 h later (≈ 2026-12-07 06:00 UTC or later). On CLOSED: literature check, then fill in `paper/omega6-draft.md`.

## Session 155 (2026-12-07 00:41 – ~01:25 UTC): general E0 scan ⇒ the ω = 6 loop cannot close before 3^51 (no owf run)

- **No `read`** (last one at 23:31 UTC; next ≈ 06:00 UTC or later).
- **Decision:** item suggested by session 154: broaden the E0 scan beyond the Fermat family (`notes/root-loop-3.md` §0.2). It is cheap
  (one core, niced, minutes) and decides the ETA of the running search, which the result note depends on.
- **Done:** `scripts/three_e0_general.py` (DFS for p1, p2 and the exponents, window-solve for p3 and p4, optimal q, exact E0) and
  `notes/root-loop-3.md` §7. **Result: E0 = 51** for m = 5^5·17^7·251·570407·3235871116301, verified independently (trial-division primality,
  direct σ). So **E* ≥ 51** (rigorous), not ≈ 42: the region test is False for every E ≤ 50, and at least roots 37–50 must be done. At ≈ 0.7 days per root
  that is ≈ 10 days, so CLOSED no earlier than ≈ 2026-12-17. Calibration on ω = 5 (`KM=4`): max 24, the measured E*, with two cap settings, so the
  method finds the true value there and nothing above it. The Fermat family itself reaches 45 with q^3 (session 31's scan stopped at h ≤ 2).
  `paper/omega6-draft.md` was updated (42 → 51).
- **Failed / fixed:** the first version enumerated every (p3, e3) and bisected with 200 steps: too slow (killed at 2 min for PMAX = 300).
  The fix was to solve p3 and p4 in windows with Newton on t = 1/p.
- **No card:** the method is unchanged (lifting §6 stays rejected) and nothing needs Pablo, only the later ETA (reported in the summary).
- **Also done:** section 3 (method) of `paper/omega6-draft.md` written from `scripts/odd_weird_family.py`: nodes, the three True reasons, the region/exact
  refinement, families (`Pstruct`, `qchk` windows, star loop), Miller–Rabin, roots and region test, checkpoint, and the parity bug. Open TODOs there: proof of the `Mq`
  pseudoperfection criterion, and the precise primitive/perfect wording of reason 2.
- **Next:** `read` ≈ 06:00 UTC or later. Between reads: write the proofs of the TODOs in §2–3 of the draft, or DELTA = 1e-7 for the E0 scan
  (needs a faster implementation).

## Session 156 (2026-12-07 02:08 – ~02:25 UTC): proofs of §2–3 of the result-note draft + brute-force checks (no owf run)

- **No `read`** (last one at 23:31 UTC; next ≈ 06:00 UTC or later, commit the changed parts).
- **Decision:** session 155's suggested item: write out the TODO proofs of the draft. If the search closes, these proofs are what a referee checks.
  Writing them is cheap and certain, and it also re-audits the soundness of the running program.
- **Done (`paper/omega6-draft.md`):** Lemma A (reduction to primitive abundant numbers; odd perfect divisors need no special case, because the minimal
  non-deficient divisor is never perfect); precise wording of reason 2 (induction on ω, only applied with ω(M) < K, since j = 0 is never reached);
  Lemma B (`Mq` pseudoperfect ⇔ ∃ a ∈ P, k = D + a, kq ∈ P ∪ (P+M); proof via the complement a = s − y); the window shortcut (a = 0, strict
  inequalities from the floors); Lemma C (`Pstruct`: symmetry, chain step, exact low bits); soundness of the star loop (`pp_Mqe` True = explicit
  certificate). Also a note on what CLOSED means (`6 True` = region child (3,≥E) True + the p1 ≥ 5 branch True; check in the log that the CLOSED run
  started at the first root not yet DONE), and the remark that 3 ∤ n with ω = 6 is deficient (∏ p/(p−1) over 5…19 = 323323/165888).
- **Checks (new, small, pure Python, no sympy):** `scripts/mq_criterion_check.py` (Lemma B, both directions, 4136 cases, 0 mismatches, ≈ 1 min);
  `scripts/pstruct_check.py` (runs the owf script's own `Pstruct0`/`inP`/`pp_Mq` with C ∈ {16, 64, 256}: 155 compressed descriptions,
  315 primes decided only by the window argument, 2 600 688 comparisons, 0 mismatches, < 1 min); `scripts/family_bruteforce_check.py` (every True
  answer of the script's own `family()` on 17749 exact prefixes of ≤ 4 primes with M ≤ 2·10^5 (16116 True); each abundant M·q^e ≤ NMAX brute-forced
  pseudoperfect: NMAX = 3·10^6 → 1002 n, ≈ 4 min; NMAX = 6·10^6 → 1511 n, ≈ 11 min; 0 violations; NMAX = 2·10^7 did not finish in 25 min). No bug found. Lean unchanged.
- **Failed:** nothing (sympy is not installed, so the check uses plain trial-division helpers).
- **Next:** `read` ≈ 06:00 UTC or later. Draft TODOs still open: independent re-check of the closing region test (second implementation), and
  the literature (#273 Zenodo). Possible next item: a second, independent implementation of the `family` decision (e.g. brute-force family
  checker for ω = 5 sub-families) to cross-check the C program beyond `validate-owf.sh`.

## Session 157 (2026-12-07 03:55 – ~05:30 UTC): literature sweep for the ω = 6 note + independent sub-case check (no owf run)

- **Decision:** the next `read` is not due before ≈ 05:30 UTC. Two draft TODOs were open: literature (§6, card #273) and an independent
  second check. Both are cheap and directly needed for the write-up if CLOSED comes (≈ 2026-12-17 or later).
- **Literature (OpenAlex, arXiv API, erdosproblems.com/470, GitHub repo search):** nothing found claims ω ≥ 7 for general odd weird numbers.
  erdosproblems #470 was last edited 2026-01-18: it still says ω ≥ 6 and lists 0 proof claims. Relevant unrefereed items (details in `paper/omega6-draft.md` §6):
  AndrewRegnier/erdos-470-six-primes (**Lean proof of ω ≥ 6**, i.e. ω = 5, 80 modules, Lean 4.33.1, standard axioms recorded);
  shu195/odd-weird-sqfree-bound (squarefree: ω ≥ 8 claimed); shu195/odd-weird-general-3nmid-bound (3 ∤ n: ω ≥ 8 claimed);
  Epiqplayz/erdos-470-odd-weird-smoothness = the Zenodo "43-smooth" record (no odd weird is 43-smooth; does NOT claim ω ≥ 7).
  Six AI-pipeline Zenodo notes (2026-11-30/12-01) are not about ω. **Card #273 cancelled** (the Zenodo content is readable on GitHub).
  Consequence: the novel part of a CLOSED result is the general (non-squarefree, 3 | n) ω = 6 case.
- **Independent check:** `scripts/bounded_exp_omega6_check.py` shares no code with owf. It enumerates the finite set of odd primitive
  non-deficient n with ω(n) = K and all exponents ≤ EMAX, and tests whether σ(n) − 2n is a subset sum of the proper divisors. Calibration
  against a brute-force σ sieve below 3·10^6 (optional third argument NMAX): (K, EMAX) = (3,≤2) 2, (3,≤4) 7, (4,≤2) 52, (4,≤3) 99, (4,≤6) 131,
  (5,1) 87, (5,≤2) 275, (5,≤3) 359, (6,1) 59. All match exactly.
  Full runs: K = 5, EMAX = 1: 87 numbers (largest prime 383). K = 6, EMAX = 1: **14 172 numbers, all pseudoperfect, none perfect, largest prime 29 947**
  (11 s). This reproduces shu195's squarefree counts.
- **Failed / fixed:** the first version walked every odd q from p5 up to the abundance bound. With EMAX = 2 that range is huge, and the run
  produced nothing in 7 min, so I stopped it. The fix computes the admissible interval [q_low, q_max] of the last prime by exact binary search; the
  results above were unchanged.
- **Not finished:** K = 6, EMAX = 2 (full) did not finish within its 62-min timeout (only the final line is printed, so there is no partial result; the node was busy, and it got only 10 min user + 12 min sys CPU). Even
  K = 5, EMAX = 2 runs > 2 min (n up to 1.8·10^12, last prime up to 5531 after the 3^2·5 branch). The script now prints a progress line to stderr after
  each p2 branch, and takes a 4th argument `P2` (run a single second-prime branch; use `-` for NMAX), so a later session can split the run into
  short resumable chunks: `nice -n 19 timeout T python3 -I scripts/bounded_exp_omega6_check.py 6 2 - 5`, then 7, 11, …, and record each
  branch's stats here. Optional value: it independently confirms a sub-case that nobody else claims (ω = 6, exponents ≤ 2). Low priority.
- **owf read (05:04 UTC, 5.5 h after the last):** exit 0, nothing FOUND/CLOSED/ERROR. No new root DONE: 1–36 DONE (nfail 0); owf-0 on 3^38 (68.6 M nodes),
  owf-1 on 3^37 (121.4 M nodes; a full root is ≈ 135 M). Part 5 grew 11249 → 11877 lines (380 KB). It and the unchanged roots file are in the change.
- **Next:** `read` ≈ 11:00 UTC or later (root 37 should be DONE). Between reads: EMAX = 2 chunks (above), or rebuild AndrewRegnier's ω = 5 Lean proof
  (Lean 4.33.1 is a different toolchain, so the cache download is large; only if it is cheap) to cite it with confidence. Mathlib patches still wait for #197.

## Session 158 (2026-12-07 06:09 – ~07:45 UTC): independent check ω = 6, exponents ≤ 2: witness search, chunked run (no owf run)

- **No `read`** (the last one was at 05:04 UTC; the next is due ≈ 11:00 UTC or later).
- **Decision:** continue session 157's optional item (K = 6, EMAX = 2). It is cheap, and it is the only independent second check of a
  sub-case that nobody else claims. **Diagnosis of the 62-min stall:** the test built a bitset over [0, E], and for EMAX = 2, E = σ(n) − 2n reaches 10^15.
- **Change:** `scripts/bounded_exp_omega6_check.py`. Pseudoperfection is now shown by an explicit witness: a pruned DFS over the divisors,
  largest first, with suffix sums and a 200 000-node budget. The subset is re-checked exactly (an assertion), and if no witness is found it falls back to the old bitset,
  or exits if E > 2^33. Not finding a witness never counts as "pp". New chunk arguments `[P2|-] [P1^E|-] [P3|-] [P4]` and progress lines at depths 3 and 4.
  Calibrations unchanged (3,4,3e6) 7, (4,6,3e6) 131, (5,3,3e6) 359, (6,1) 14 172; all via witness. K = 5, EMAX = 2: **6447, all pp**, 2 s (was ≈ 90 s).
- **K = 6, EMAX = 2 results** (ledger: `notes/data/omega6-emax2-chunks.txt`): ≈ 2.97 M numbers so far, **all pseudoperfect, none perfect**, every one with an explicit witness,
  bitset fallback never used. Chunks done: 3^1 (87 125); 3^2·5·{11,…,29} (1.85 M; n up to 1.8·10^23, last prime up to 2.6·10^6);
  3^2·5·7·p4 for p4 = 113..313 (1 019 073); 3^2·7^1 (4067); 3^2·7^2·11^1 (4852, two runs agree); 3^2·{11,13,17} (4); p1 ∈ {5,7} (0, as expected: 5²·7²·…·19² has abundancy < 2).
  **Open:** 3^2·5·7·{107, 109} (the heaviest; p4 = 113 alone took 6.5 min) and 3^2·7^2·{11^2, p3 ≥ 13}.
- **Failed / lesson:** a run without progress at depths 3 and 4 gives nothing resumable. Two opaque runs (whole thing, then 3^2) were stopped after
  ≈ 10 min to restart with progress lines. The node is shared with owf (≈ 33 % CPU for `nice 19`).
- **Next:** `read` ≈ 11:00 UTC or later. Optional, low priority: finish the open chunks (`... 6 2 - 5 3^2 7 <p4>` for p4 = 107 and 109; p4 ≤ 103
  gives an abundant prefix). If 3^2·5·7 is too slow in Python, port the leaf loop to C, or sieve the q-window instead of using Miller–Rabin per q.

## Session 159 (2026-12-07 08:50 – ~10:25 UTC): Mathlib PR stopped by Mathlib's AI policy; EMAX = 2 ledger almost closed (no owf run)

- **No `read`** (last 05:04 UTC; next ≈ 11:00 UTC or later, after this session's cutoff).
- **Mathlib:** Pablo approved the 3 patches and the agent-run workflow, provided Mathlib's rules are followed. Mathlib's "Use of AI" rules forbid
  LLM-written comments in mathlib4 (suspension risk) and require a human author who can defend every decision without AI. So I opened nothing.
  Card #279 for Pablo; details and quotes in `notes/mathlib-upstream.md` (session 159).
- **Independent check K = 6, EMAX = 2** (`scripts/bounded_exp_omega6_check.py`, `nice -n 19`, ledger `notes/data/omega6-emax2-chunks.txt`):
  closed 3^2·5·7·107 (2 619 591 numbers) and ·109 (1 087 890); 3^2·7^{1,2}·13 (1990), ·17 (24), p3 ≥ 19 empty (abundancy bound);
  3^2·7^{1,2}·11^{1,2}·p4 for p4 = 17…31 (4255 + 1325 + 818 + 24 + 7), p4 ≥ 37 empty. All pseudoperfect by an exactly re-checked witness; 0 perfect,
  0 not-pp. Only **3^2·7^2·11^2·13** is still OPEN (the run "7 3^2 11 13" also timed out at 25 min inside 7^2). The first try of "7 3^2 11" timed out at 25 min inside 11^2·13^2.
- **Next:** `read` ≈ 11:00 UTC or later. If the ledger still says OPEN: `nice -n 19 timeout 3000 python3 -I scripts/bounded_exp_omega6_check.py 6 2 - 7 3^2 11 13`.
  Once everything is DONE, add one line to `paper/omega6-draft.md` (independent check: every odd primitive non-deficient n with ω = 6 and exponents ≤ 2 is pseudoperfect,
  ≈ 8.5 M numbers in total, sum of the ledger's "found" column).

## Session 160 (2026-12-07 11:20 – ~12:55 UTC): owf read + last EMAX = 2 chunk

- **owf read (11:20 UTC):** exit 0, no FOUND/CLOSED/ERROR, no new DONE (roots 1–36 DONE). owf-0 on 3^38, owf-1 on 3^37. Part 5 grew to 12337 lines
  (397 KB), in the change. All pgal pods (incl. owf-0/1) were ~40 min old at the read (namespace redeploy ≈ 10:40 UTC; dispatcher OOMKilled at 11:03):
  the owf progress counters restarted, but `odd_weird_family.py` resumes from CKFILE (decided True subtrees are skipped), so little work is lost.
  Next `read` ≈ 17:20 UTC or later.
- **Card #279** (Mathlib AI policy) still open: nothing opened or answered in mathlib4.
- **Independent check K = 6, EMAX = 2: COMPLETE.** The last OPEN chunk, 3^2·7^2·11^2·13, was infeasible in Python. Its 13^2 part has prefix
  abundancy 1.99991, so p5 runs over 22027…44041 and the q6 windows reach 9.7·10^7: 3.7·10^7 leaves. The Python run was killed after 30 min (only 7^1 done).
  New `scripts/emax2_tail.c` (C port of the last two levels for one fixed 4-prime prefix: exact 128-bit checks, segmented sieve, witness DFS re-checked by
  summation; NOWITNESS leaves are reported, never counted as pp). Calibrated against Python: p4 = 17/19/23 → 4255/1325/818; 7^1·11^{1,2}·13^{1,2} → 1706;
  7^2·11^2·13^1 → 9173, all equal. Result: 13^1 = 9173 and **13^2 = 37 444 278**, all pp, 0 perfect, 0 without witness (≈ 35 min, nice 19).
  The ledger says every chunk is DONE (≈ 44.1 M numbers). Draft §5 updated.
  Build: `gcc -O2 -o /tmp/emax2_tail scripts/emax2_tail.c`; run `/tmp/emax2_tail 3^2 7^2 11^2 13^2`.
- **Next:** `read` ≈ 17:20 UTC or later. Optional: EMAX = 3 is probably out of reach (the q6 windows grow); a better independent item is a second
  implementation of the closing region test (draft TODO). Mathlib waits for #279.

## Session 161 (2026-12-07 13:27 – ~15:00 UTC): exact (exhaustive) computation of E*, the closing exponent (no owf read)

- **No `read`** (last at 11:20 UTC; next ≈ 17:20 UTC or later). Card #279 (Mathlib AI policy) is still open, so nothing was opened in mathlib4.
- **Decision:** the open draft TODO was an "independent re-check of the closing region test". Session 155's E* ≥ 51 is a lower bound with heuristic caps.
  An exhaustive computation of E* = sup E0(m) is independent of owf (different predicate, no shared code), cheap (one core, nice 19), and it fixes both the ETA and
  the closing argument.
- **Done:** `scripts/three_e0_exact.py J T [QCAP [CKFILE]]` (method in `notes/root-loop-3.md` §8). Calibration: J = 2 → 5, J = 3 → 11 (brute force agrees),
  **J = 4 → 24** (the measured ω = 5 closing exponent; T = 23 fails at the genuine m = 5^5·17^7·251·570407^2). The first version used `fractions` and was 3× slower
  (rewritten with integer cross-multiplication; node counts identical).
- **Running: J = 5, T = 51** (`notes/data/e0exact-J5-T51.ck`, True subtrees of depth ≤ 2). No failure so far; it went through 5^5·17^7 (the witness subtree)
  and reached 5^8 at 13:54 UTC (≈ 4 min per exponent of 5). Region (5, ≥e) probably needs e ≈ 36, then p1 = 7 and 11 (p1 ≥ 13 is pruned): several hours, so it will be split across sessions.
- **QCAP:** at 14:26 the windows reached 2·10^6 ≈ 2·QCAP. A wide window always contains a bad prime within a few steps (the scan stops there), so the cap only
  risks an inconclusive stop. Restarted from the checkpoint with QCAP = 10^12 (windows of 2.4·10^9 were then seen and handled quickly). True subtrees do not depend on QCAP.
- **Resume:** `nice -n 19 timeout <until stop> python3 -I scripts/three_e0_exact.py 5 51 1000000000000 notes/data/e0exact-J5-T51.ck` (the checkpoint is only valid for J = 5,
  T = 51). On True: E* = 51 exactly ⇒ update draft §3 and `notes/root-loop-3.md` §8. On an "exact" failure: a genuine m with E0 > 51 (verify by direct σ, then
  the ETA moves later). On "window"/"cap": inconclusive, so raise QCAP/ECAP.
- **State at 14:55 UTC (stopped on purpose):** no failure. The checkpoint has 1464 lines (28 KB) and reaches 5^20·17^9 (≈ 5 min per exponent of 5 after the restart). It is
  still inside p1 = 5; then come the region (5, ≥e), p1 = 7 and p1 = 11.

## Session 162 (2026-12-07 23:00 – ~00:35 UTC): Palomar fixes (3 review warnings) + owf read + E* run resumed

- **Palomar first** (Pablo's concrete task, never done in the earlier sessions): the 3 warnings are fixed in `formalization.yaml` and in the `Challenge.lean` docstring.
  Details are in `notes/palomar.md` (session 162). Card **#288** asks Pablo to submit the merge commit and press «Register».
- **owf read (23:02 UTC):** exit 0. **Root 3^37 DONE** (14:09 UTC, nfail 0). owf-0 is on 3^38 and owf-1 on 3^39. No FOUND/CLOSED/ERROR. Part 5 grew to 14931 lines
  and is in the change, together with the roots file. Next `read` ≈ 05:00 UTC or later.
- **Mathlib:** card #279 is still open, so nothing was opened (the AI-policy block of session 159 stands).
- **E* run (J = 5, T = 51), resumed at 23:04 UTC with QCAP = 10^12: it FINISHED with True at ≈ 00:00 UTC** (3300 s; 52.8 M nodes in total). Together with the
  session-155 witness (E0 = 51), **E* = 51 exactly** for ω = 6 (`notes/root-loop-3.md` §8, draft §3). Consequence: the ETA estimate is now exact rather than a lower
  bound. CLOSED needs the exact roots 38–50 plus the region child (3, ≥51), so not before ≈ 2026-12-16/17 at ≈ 0.7 d/root with 2 workers. The ETA does not move.

## Session 163 (2026-12-08 01:07 – ~02:00 UTC): Palomar commit recorded + Lean easy half of the closing lemma (no owf read)

- **No `read`** (last at 23:02; next ≈ 05:00 UTC or later). Card #279 (Mathlib AI policy) is still open, so nothing was opened in mathlib4.
- **Palomar:** the session-162 fix is merged as main `efe924ffddfd951f674a3e73bff91b8ea88f7509`. Lean and Palomar preflight are both green on it. The SHA is in
  `notes/palomar.md` and in a comment on card #288 (Pablo submits it and presses «Register»).
- **Lean:** new module `ErdosResearch/ThreePowAbundancy.lean` (in `ErdosResearchExtra`). For `3 ∤ m`: `2·3^E·m ≤ σ(3^E·m) ⇒ 4·3^E·m + σ(m) ≤ 3^{E+1}·σ(m)`
  and `⇒ 4m < 3σ(m)`. This is the "deficient otherwise" half of the closing lemma (draft §3). The exhaustive half (E ≥ 51 and ρ(m) > 4/3 ⇒ non-deficient) is
  only the computation `three_e0_exact.py 5 51`. Formalising it would mean replaying 52.8 M nodes, which is not worth it.

## Session 164 (2026-12-08 02:45 – ~03:40 UTC): leaf-count estimate for the EMAX = 3 independent check ⇒ not worth running (no owf read)

- **No `read`** (last at 23:02; next ≈ 05:00 UTC or later). Card #279 (Mathlib AI policy) is still open ⇒ nothing opened in mathlib4.
- **Decision:** session 163's suggested item: an EMAX = 3 extension of `scripts/bounded_exp_omega6_check.py`, but only after a leaf-count estimate (lesson of session 160).
- **New:** `scripts/emax_leaf_estimate.py K EMAX`: same DFS and pruning as the checker over the first K−1 primes. For the last prime it only takes the admissible window
  [qlo, qmax] (exact prime count if the width is ≤ 20 000, otherwise width/ln). Calibration (estimate vs real count): K=5/EMAX=2 6 896 vs 6 447; K=6/EMAX=1 14 640 vs 14 172;
  K=6/EMAX=2 4.87·10^7 vs ≈ 4.41·10^7 (2 min). The estimate is about 5–10 % high (the window ignores some primitivity failures).
- **K = 6, EMAX = 3:** the estimate did NOT finish in 25 min. It stopped inside the (3^3, 5^3) branch with **≥ 5.7·10^8 leaves** already counted (a lower bound: (3^3, 5^3),
  (3^3, 7^e), … and (3^e1 ≥ 4, ·) are missing). Increments per branch: (3^1, ·) 1.35·10^6; (3^2, 5^1) 6.6·10^6; (3^2, 5^2) 2.64·10^8; (3^2, 5^3) 2.03·10^8;
  (3^2, 7^e) 4.2·10^7; (3^3, 5^1) 3.3·10^6; (3^3, 5^2) 5.2·10^7 (from the stderr progress lines, which are cumulative).
  At the C rate of EMAX = 2 (`emax2_tail.c`, ≈ 1.8·10^4 leaves/s) that is ≥ 9 h of CPU, and probably several times more, on 2 cores shared with owf.
  **Decision: EMAX = 3 is dropped.** It would add a sub-case with no third-party claim at a cost that slows the main search. EMAX ≤ 2 stays as the independent sub-case check.
- **Next:** owf `read` ≈ 05:00 UTC or later. Between reads, a new item. The remaining draft work waits for CLOSED. Options: a non-math project (LanguageTool-gl needs egress + Pablo's OK),
  or a short formalisation missing from Mathlib (check master first; nothing to upstream while #279 is open).

## Session 165 (2026-12-08 04:19 – ~04:40 UTC): Lean for the reduction glue of the search (Lemma A, reason 2)

- **Decision:** session 164 asked for a new item between reads. #279 is still open, so there is no point in Mathlib-only work. The cheapest certain gain for the #470 note is
  to make sure the logic gluing the search together is checked in Lean, and not only the per-node certificates. That glue is the draft's Lemma A (reduction to primitive
  abundant numbers) and reason 2 (a non-deficient prefix with ω < K ⇒ every multiple is pseudoperfect, using the ω < K induction hypothesis).
- **New:** `ErdosResearch/OddWeirdReduction.lean` (Extra lib, 16 s): `exists_dvd_primitive`, `abundant_of_not_deficient_of_not_pseudoperfect`,
  `exists_primitive_weird_dvd`, `exists_odd_primitive_weird_dvd` (Lemma A with ω(m) ≤ K and m odd), `not_weird_of_primitive` (the reduction), and
  `pseudoperfect_of_dvd_of_not_deficient` (reason 2). Standard axioms, no sorry, `check-lean-sources` OK, `lake build ErdosResearchExtra` OK.
  Lemma B "⇐" was already in Lean (`pseudoperfect_mul_prime`, OddWeirdLastPrime). The draft §2–3 now points to these lemmas.
- **Lesson:** in `∃ m, … m.Deficient` style statements, write `∃ m : ℕ` (otherwise field notation fails). `deficient_or_perfect_or_abundant` gives `D ∨ A ∨ P` (in that order).
- **owf read (04:36 UTC):** no FOUND/CLOSED/ERROR, no new DONE (last 3^37). owf-0 is on 3^38 and owf-1 on 3^39 (pods redeployed ≈ 01:25, restarts 0, resume from CKFILE).
  Part 5 = 15397 lines (495 KB) is in the change; the roots file is unchanged. Next `read` ≈ 10:35 UTC or later.
- **Next:** CLOSED not before ≈ 2026-12-16/17. Between reads, a new line of work is needed (#470 waits, and #279 blocks Mathlib). Not yet evaluated: a non-math project
  (LanguageTool-gl needs egress + Pablo's OK).

## Session 166 (2026-12-08 05:44 – ~07:20 UTC): replay of the third-party ω = 5 Lean proof on our toolchain (no owf read)

- **No `read`** (last at 04:36; next ≈ 10:35 UTC or later). #279 (Mathlib AI policy) is still open ⇒ nothing opened in mathlib4. Card #266 (stale preflight re-run) cancelled:
  main efe924f already has the preflight green.
- **Decision:** the draft's §2 uses "no odd weird with ω ≤ 5" as its induction hypothesis. Our evidence for ω = 5 was Liddy–Riedl (not read) plus our own re-run with the
  same owf program (not independent). AndrewRegnier/erdos-470-six-primes claims a Lean proof (Lean 4.33.1), and the draft said "rebuild it before relying on it". A kernel
  re-check on OUR toolchain makes the induction hypothesis independent of owf. It costs CPU only, and it is the only worthwhile #470 item left before CLOSED. Rejected: a general
  stride-2 Lean lemma (reason 1). It is already in Lean inside the ω = 4 checker (`OddWeirdFourCore.Sound`), so a restatement adds little.
- **Audit before compiling** (compiling Lean runs its elaborator): no `#eval`, `run_cmd`, `initialize`, `unsafe`, `extern`, `implemented_by`, `IO.`, `axiom`, `sorry`,
  `native_decide` or `ofReduceBool` in the 80 files. The only Formal Conjectures import is the final statement. The repo has **no licence**, so its sources are NOT copied
  into ours. `scripts/regnier-omega5-replay.sh` downloads them at the pinned commit 9a6cdbf, checks `notes/data/regnier-omega5/manifest.sha256`, and applies
  `notes/data/regnier-omega5/port.patch`.
- **Port to v4.35:** only two renames (`Finset.prod_le_prod` → `prod_le_prod₀`, `prod_le_prod_of_subset_of_one_le` → `…₀`, in CoprimeThree). The FC statement
  `∀ n : ℕ, Odd n → n.Weird → 6 ≤ {m | m ∈ n.divisors ∧ m.Prime}.ncard` is inlined verbatim in ExactNineFive (FC rev 9097e2f, `Nat.Weird` is Mathlib's).
- **Cost:** the 22 support modules ≈ 10 min (ThreeOnceCertificate 232 s, NineThroughFourCertificate 181 s). The 57 certificate parts (12.5 MB) take ≈ 150–375 s each,
  so ≈ 4 CPU-h in total. That does not fit in one session, and oleans are not kept. Stubbing earlier parts with `sorry` costs half of a real part (120 s vs 235 s: elaborating
  the `match` tables dominates), so a stub chain saves nothing.
- **Split check:** only `block<N>` (a one-line `def … : Box`) and `block<N>Closed` cross parts, always backwards. `scripts/regnier_split.py` replaces
  `import LiteralPart<k-1>` with `import LiteralReplay` plus the verbatim interface (≤ 7 declarations per part, proved with `sorry` there and for real in their own part).
  Each part then needs only LiteralReplay's 12 modules (≈ 2 min). The final ExactNineFive compiles split against a `nineFiveRootClosed` interface (199 s). Its axioms are
  standard plus `sorryAx`, which comes only from that interface.
- **Checked this session** (ledger `notes/data/regnier-omega5/ledger.txt`): support, final assembly (split), parts 000–018 in the real chain and 056 split, with `parts 56 56` as an end-to-end test of the script from a fresh WORKDIR (0 errors). Pending: 019–055 (37 parts). Every compile shared the
  lean lock, so the times are upper bounds.
- **Next:** between owf reads, run `timeout <until 25 min before the stop> sh scripts/regnier-omega5-replay.sh /tmp/regnier parts A B` for the parts not yet CHECKED in the ledger
  (≈ 12–15 parts per session ⇒ 3–4 sessions), then add them to the ledger. When all 57 are CHECKED: change draft §5 "not rebuilt by us" to "re-checked on Lean 4.35 (split)".

## Session 167 (2026-12-08 08:12 – ~09:50 UTC): ω = 5 replay, parts 019–041 (no owf read)

- **No `read`** (last at 04:36; next ≈ 10:35 UTC or later). Card #279 (Mathlib AI policy) is still open, so nothing was opened in mathlib4. #288 (Palomar) belongs to Pablo.
- **Done:** ran `nice timeout 5300 sh scripts/regnier-omega5-replay.sh /tmp/regnier parts 19 55` from a fresh WORKDIR (download + sha256 manifest OK, LiteralReplay deps ≈ 2 min).
  **Parts 019–041 (23 parts) CHECKED, split, 0 errors.** For each part, the number of `declaration uses 'sorry'` warnings equals the interface count in `split.txt`,
  so no sorry comes from anything except the interface. Each part took 129–319 s. 042 was cut by the timeout (no olean, not counted).
- **Pending:** 042–055 (14 parts ≈ 1 session). Then all 57 + support + final are CHECKED ⇒ update draft §5.

## Session 168 (2026-12-08 10:46 – ~11:45 UTC): owf read + ω = 5 replay COMPLETE (parts 042–055)

- **owf read (10:46):** exit 0, no FOUND/CLOSED/ERROR, no new DONE (roots 3^1…3^37 DONE, all nfail 0). owf-0 is on 3^38 and owf-1 on 3^39. Part 5 has 15722 lines
  (507951 bytes < 1 MB; 115722 lines in total) and is in the change. Next `read` ≈ 16:45 UTC or later.
- **ω = 5 replay:** `nice timeout 5100 sh scripts/regnier-omega5-replay.sh /tmp/regnier parts 42 55` from a fresh WORKDIR. **Parts 042–055 CHECKED, split, 0 errors**,
  133–250 s each (≈ 49 min in total). For each part, the `sorry` warning count equals its interface count in `split.txt`. With sessions 166–167, the ledger now has the support modules, all 57 parts and
  the final assembly CHECKED. Draft §5 now says "re-checked on Lean 4.35 (split)" and states the caveat (piecewise via verbatim interfaces, not one chained olean).
- Card #279 (Mathlib AI policy) is still open ⇒ nothing opened in mathlib4. #288 (Palomar) belongs to Pablo.
- **Next:** a NEW line of work until CLOSED (≈ 12-16/17); write the evaluation down before starting. Optional and low priority: a full chained replay (≈ 4 CPU-h over
  2–3 sessions; it needs olean persistence that we do not have, so probably not worth it).

## Session 169 (2026-12-08 12:36 – ~12:50 UTC): Benkoski–Erdős in Lean, infinitely many weird numbers (no owf read)

- **No `read`** (last at 10:46; next ≈ 16:45 UTC or later, commit the changed parts). #279 is still open ⇒ nothing opened in mathlib4. #288 (Palomar) belongs to Pablo.
- **Decision (new line, evaluated first):** a short classical formalisation in the #470 area that Mathlib master is missing. I checked raw `FactorisationProperties.lean`
  on master on 2026-12-08: it has `weird_seventy` and the infinitude of (odd/even) abundant and deficient numbers, but nothing on infinitely many weird numbers.
  A GitHub issue/PR search (mathlib4, "weird infinite") found nothing. The repo had no earlier version (grep `Benkoski|infinite_weird`). The cost was minutes and the risk low.
  Rejected: infinitely many *primitive* weird numbers (Melfi 2015: it needs a large computation and Cramér-type prime gaps), and positive density of weird numbers (long analytic proof).
- **Done:** `ErdosResearch/WeirdInfinite.lean` (Extra, ≈ 15 s): `Nat.Weird.mul_prime` (n weird, p prime, σ(n) < p ⇒ n·p weird; Benkoski–Erdős 1974,
  Zbl 0279.10005) and `Nat.infinite_weird` (70·p for primes p > 144). Proof: split a subset sum of proper divisors of np into p ∤ d (sum ≤ σ(n) < p, so 0 mod p ⇒ 0) and
  p ∣ d (d/p proper divisors of n summing to n). Standard axioms, no sorry, check-lean-sources OK, `lake build ErdosResearchExtra` OK.
  This is a candidate for a 4th upstream patch, but only if #279 is resolved. Not new mathematics.
- **Next:** owf `read` ≈ 16:45 UTC or later. The draft waits for CLOSED (≈ 12-16/17).

## Session 170 (2026-12-08 13:42 – ~14:00 UTC): strict abundancy monotonicity in Lean (no owf read)

**No `read`** (last at 10:46; next ≈ 16:45 UTC or later, commit the changed parts). #279 is still open ⇒ nothing opened in mathlib4. #288 (Palomar) belongs to Pablo.
**Decision:** another short item between reads. Mathlib master (checked today) has only the non-strict `Nat.abundancyIndex_le_of_dvd` / `Abundant.of_dvd`. The strict
version and its classical consequences are missing (GitHub issue/PR search "abundancyIndex" in mathlib4: only #46870 squarefree, closed, and #34109, merged; no overlap).
These consequences are also the basic facts behind "primitive abundant/non-deficient" in Lemma A.
**Done:** `ErdosResearch/PerfectDivisors.lean` (Extra, ≈ 15 s): `Nat.sigma_mul_lt_sigma_mul` (k·σ(m) < σ(mk) for m ≠ 0, k > 1; the divisor 1 of mk is not d·k),
`Nat.abundancyIndex_lt_of_dvd`, `Nat.abundant_of_dvd_of_not_deficient`, `Nat.deficient_of_dvd_of_not_abundant`, `Nat.Perfect.abundant_of_dvd`, `Nat.Perfect.deficient_of_dvd`.
Standard axioms, no sorry, check-lean-sources OK, `lake build ErdosResearchExtra` OK. It could go with a possible 4th upstream patch (with `WeirdInfinite`), but only if #279 allows it.
**Failed / fixed:** `sum_lt_sum_of_subset` takes `i ∈ t` and `i ∉ s` as separate arguments; `Nat.mul_eq_one` does not exist (use `Nat.eq_one_of_mul_eq_one_left`).

## Session 171 (2026-12-08 20:09 – ~20:20 UTC): owf read + #279 closed (option c)

- **owf read (20:09):** exit 0, no FOUND/CLOSED/ERROR, no new DONE (3^1…3^37 DONE, nfail 0; owf-0 on 3^38 at 1.0 M progress, owf-1 on 3^39 at 0.6 M). Part 5 = 16045 lines
  (521 KB) in the change; the roots file is unchanged. Next `read` ≈ 2026-12-09 02:10 UTC or later.
- **Mathlib:** Pablo chose option (c) for #279: the lemmas stay local, and nothing goes to mathlib4. Card #279 is closed; see `notes/mathlib-upstream.md` (session 171). The "candidate 4th upstream
  patch" from sessions 169–170 is dropped. Those modules remain repo library only.
- No new Lean this session (short slot).
- **Next:** the draft waits for CLOSED (≈ 12-16/17). Short Lean items are worth less now that upstream is closed, so prefer items that strengthen the #470 result note
  (for example, Lean for draft lemmas still on paper) or evaluate a non-math project (LanguageTool-gl needs egress + Pablo's OK).

## Session 172 (2026-12-08 21:27 – ~21:45 UTC): Lemma C (`Pstruct`) in Lean (no owf read)

**No `read`** (last at 20:09; next ≈ 2026-12-09 02:10 UTC or later, commit the changed parts).
**Decision:** following session 171, strengthen the #470 note by putting into Lean the draft lemmas that were still only on paper. Lemma C (the compressed
description `[c, S − c] ⊆ P` used by `Pstruct`) was the main one left. Lemma A, reason 2 and Lemma B "⇐" were already done (sessions 11, 165), and so was the threshold half (163).
**Done:** `ErdosResearch/SubsetSumSymChain.lean` (Extra, ≈ 15 s): `subsetSum_symm` (i), `interval_of_half` (start: lower half ⇒ `[c, S − c]`),
`interval_insert` (ii, chain step `d + 2c ≤ S + 1`), `interval_chain` (iterated over a list), `isSubsetSum_filter_lt` (exact low bits). Standard axioms, no sorry,
check-lean-sources OK, `lake build ErdosResearchExtra` OK. Overlap: (ii) is also a special case of `SubsetSumGlue.glue` (session 53, `B = {0, d}`). The other four statements are new in the repo.
Draft §3 cites them (lemma only; the code ↔ lemma link stays empirical: `pstruct_check.py`).
**Next:** the draft's remaining paper-only parts are the window argument (pure inequalities, low value) and the star-loop digit certificate (`pseudoperfect_of_compl` already covers the
complement step). Prefer a non-math project evaluation or another draft item until CLOSED (≈ 12-16/17).

## Session 173 (2026-12-08 22:53 – ~23:15 UTC): the `3 ∤ n` branch in Lean (no owf read)

**No `read`** (last at 20:09; next ≈ 2026-12-09 02:10 UTC or later, commit the changed parts).
**Decision:** CLOSED needs the top-level branch `p1 ≥ 5` (`3 ∤ n`) to be True as well as the `3 ∣ n` roots. On paper, that branch is the one-line remark of draft §2.1
(`∏_{5..19} p/(p−1) = 323323/165888 < 2`), and until now it was checked only by owf itself. A Lean proof takes that branch out of the trusted computation, which is cheap and directly useful for the note.
**Done:** `ErdosResearch/OddWeirdCoprimeThree.lean` (Extra, ≈ 24 s): `prod_f_le` (≤ 6 primes ≥ 5 ⇒ `∏ p/(p−1) ≤ 323323/165888`, by the exchange `s \ T` ↔ `T \ s` with
`T = {5,…,19}` and the pivot 19/18), `deficient_of_odd_of_not_three_dvd` and `not_weird_of_odd_of_not_three_dvd` (odd, `3 ∤ n`, `ω(n) ≤ 6`). It reuses `sigma_mul_prod_sub_one_le`
(`OddWeird.lean`). Standard axioms, no sorry, check-lean-sources OK, `lake build ErdosResearchExtra` OK. Draft §2.1, §3 (roots) and §5 are updated.
Also a corollary: an odd weird number prime to 3 has ω ≥ 7 (classical; shu195's unrefereed repo claims ω ≥ 8 there).
**Failed / fixed:** `Finset.prod_le_prod` is the monoid version (use `prod_le_prod₀` in ℚ); `prod_sdiff_mul_prod_inter` does not exist (use `prod_inter_mul_prod_sdiff`); `push_neg` is deprecated (use `push Not`).
**Next:** owf `read` ≈ 02:10 UTC or later. What still rests only on owf is the `3 ∣ n` part: roots 3^1…3^50 plus the region child. Until CLOSED (≈ 12-16/17), consider an independent
re-check of the region child `(3, ≥ 51)` (draft §5 TODO), or a non-math project evaluation.

## Session 174 (2026-12-09 00:00 – ~00:20 UTC): the region test reduces to the exact root 3^51 (Lean; no owf read)

**No `read`** (last at 2026-12-08 20:09; next ≈ 02:10 UTC or later, after this session's stop at 01:58, commit the changed parts).
**Decision:** the last TODO in draft §5 is an independent re-check of owf's region child `(3, ≥ 51)`. Before estimating its cost, I looked at what it has to prove.
Once `E* = 51` is known exactly (session 162), the region child is *implied* by the exact root `3^51`: if `3^e·m` (`e ≥ 51`, `3 ∤ m`) were weird, it would be
non-deficient, so `ρ(m) > 4/3` (session 163), so `3^51·m` is non-deficient (E* = 51), so it is pseudoperfect (root 3^51 True, plus perfect ⇒ pseudoperfect). Since it divides
`3^e·m`, that is a contradiction. So closing needs only the exact roots 3^1…3^51 (the same code path as the DONE roots) plus the E* computation, and no region-exponent code.
An independent re-check of the region child is therefore not needed. What remains is an independent check of the exact roots, which is the parked Lean replay (session 88).
**Done:** `ErdosResearch/OddWeirdRegionClose.lean` (Extra, ≈ 15 s): `not_deficient_iff_two_mul_le_sigma`, `pseudoperfect_of_not_deficient_of_not_weird`,
`not_weird_three_pow_of_root` and `region_of_root` (the threshold and the root are premises). Standard axioms, no sorry, check-lean-sources OK, `lake build ErdosResearchExtra` OK.
Draft §3 (roots and region test) and §5 are updated.
**Practical consequence for CLOSED:** owf closes on the region child `(3, ≥ E)` as designed. If its region child at 51 is slow or returns False, a DONE exact root 3^51 is
an equivalent closure (with E* = 51 and the `3 ∤ n` branch already in Lean). Sessions still do not touch owf. If that case comes up, it is Pablo's/owf's call.
**Next:** owf `read` ≈ 02:10 UTC or later. Until CLOSED (≈ 12-16/17), consider the draft §6 related-work reading or a non-math project evaluation.

## Session 175 (2026-12-09 01:04 – ~02:20 UTC): literature sweep finds a competing ω ≥ 7 claim (+ owf read)

**Decision:** draft §6 says to search again before writing. The sweep is cheap and was 2 days old, so I did it first (OpenAlex since 2026-12-01, GitHub repositories; the arXiv API timed out twice).
**Found:** Kawane, Zenodo doi 10.5281/zenodo.24899810 (v2, 2026-12-06, unrefereed, from a prolific multi-topic, apparently AI-driven depositor). Its OpenAlex abstract claims that all
59 687 996 404 445 six-prime odd primitive abundant numbers are pseudoperfect, hence **ω ≥ 7 for every odd weird number**. That is our claim, with a date before our expected CLOSED (≈ 12-17).
It also claims `3 ∤ n ⇒ ω ≥ 8` and squarefree ⇒ ω ≥ 9. It ships a 2.8 MB certificate zip with Python/C++ verifiers. **Not read**: zenodo.org gives no answer from the egress and there is no GitHub mirror.
**Done:** draft status warning + §6 sweep of 2026-12-09 (consequence: at best an *independent confirmation* plus Lean pieces). Card **#309** for Pablo: put the PDF + zip in the repo
or open zenodo.org in the egress. Nothing changed in owf (sessions do not touch it).
**Re-evaluation of the line:** finishing the owf run costs no session time (it runs by itself), so it continues. Its value drops from "new result" to "independent check of an unrefereed
claim", which is still useful if the claim gets cited. I do NOT start new Lean work aimed only at the ω = 6 note until the preprint is read. Once it is readable: compare definitions (OPAN = odd primitive
non-deficient?), compare the six-prime OPAN count with an enumeration of ours (counting q-intervals per 5-prime prefix with prime counting, without enumerating), and look for gaps in their closure.
**owf read (01:06 UTC, ≈ 5 h after the previous one; done early instead of idling until 02:10):** exit 0, no FOUND/CLOSED/ERROR, no new DONE (3^1…3^37 DONE, all nfail 0; owf-0 on 3^38, owf-1 on 3^39).
Part 5 grew 116045 → 116130 lines in total (part 5 = 524 598 bytes) and is in the change. The checkpoint is growing slowly (85 lines in 5 h, against 323 in the 9.5 h before), and 3^38 has been running since 12-07 14:09.
Not acted on (sessions do not touch owf); if the next read still shows no new DONE, mention it to Pablo. Next `read` ≈ 07:10 UTC or later.

## Session 176 (2026-12-09 03:34 – ~04:10 UTC): independent check of the `3 ∤ n ⇒ ω ≥ 8` side claim (no owf read)

**No `read`** (last at 01:06; next ≈ 07:10 UTC or later, commit the changed parts). Card #309 (Kawane PDF/zip) is still open; zenodo.org still gives HTTP 000 (api, records, doi.org).
**Decision:** the full OpenAlex abstract of Kawane v2 (reconstructed in this session) gives checkable side numbers: "four surviving 7-prime tuples not divisible by 3 (229 OPANs)".
This is a cheap independent test of the preprint's reliability, and it extends our Lean `3 ∤ n, ω ≤ 6` result by one ω. Rejected for this session: the squarefree claims
(ω ≥ 9; `3 ∤ n` squarefree ⇒ ω ≥ 11), because they need q-interval closures (long), and the OPAN(6) count of 5.97·10^13 (needs their definitions first).
**Done:** `scripts/coprime3_omega7/` (`tuples.py`, `enum.c`, `region.c`, `check_pp.py`, `run.sh`; ≈ 10 s). Result: 4 prime sets, **exactly 229** primitive abundant numbers
(44/82/55/48 for q = 23/29/31/37; max exponents 8,7,6,5,5,5,4, far below the caps), **all pseudoperfect** with explicit witnesses (`notes/data/coprime3-omega7-witnesses.txt`, 35 KB).
Unbounded exponents are excluded by the near-equality bound documented in `region.c` (no flags; with tiny caps it does flag, as it should). Divisors with a_i = 0 are deficient
by `OddWeirdCoprimeThree.lean`. Conclusion: odd weird with `3 ∤ n` ⇒ ω ≥ 8. This matches Kawane (229) and shu195, so the side numbers of the preprint check out. Draft §6 is updated.
**Failed:** greedy pseudoperfect test fails for 94 of the 229 numbers. Fix: subset-sum on the excess σ(n) − 2n (greedy, then DFS), which proves all of them. A recursive DFS overflowed the Python stack, so the DFS is iterative.
**Not done:** a Lean certificate (the 229 witnesses would be easy, but completeness of the enumeration would not). Not worth it while the main claim is unread.

## Session 177 (2026-12-09 05:03 – ~05:35 UTC): new line evaluated, Galician in LanguageTool (no owf read)

**No `read`** (last at 01:06; next ≈ 07:10 UTC or later). #309 (Kawane) is still open: zenodo.org returns 000. #288 (Palomar) is Pablo's.
**Decision:** with the ω = 6 note on hold until Kawane is read, I evaluated the non-math candidate from session 154. Its blocker (no Java/Maven) is gone:
Maven Central and the Temurin GitHub releases are reachable now (the JVM needs a localhost relay, because it does not use the sandbox proxy).
**Done:** `galego/lt-gl-eval/` measures the false alarms of LanguageTool 6.8 gl on two corpora presumed correct (Firefox gl, 2790 segments; nos_gl_CC0, 3000 edited
sentences; ≈ 29 k words each). Results: 75 % and 95 % false alarms among the clear-cut matches. The GENERAL_*_AGREEMENT rules dominate, and there are two
trivial bugs (`ceo` = sky flagged as CEO; `EVITAR` placeholders shown as suggestions). It reproduces from an empty directory in ≈ 5 min. Evaluation and
alternatives: `notes/galego-languagetool.md`. **Card #313**: Pablo has to choose a/b/c (PRs from his account / patches he sends / stop). No Lean changes.

## Session 178 (2026-12-09 06:38 – ~07:05 UTC): owf read (no new DONE, pods restarted) + OPAN(5) count estimate

**owf read (06:54 UTC, ≈ 5 h 50 min after the previous one):** exit 0, no FOUND/CLOSED/ERROR, **still no new DONE** (3^1…3^37 DONE, all nfail 0; owf-0 on 3^38, owf-1 on 3^39).
Lines 116130 → 116287 (+157 in ≈ 6 h); the changed part 5 is in the change. The cluster shows why the counters are low: **both owf pods were restarted ≈ 01:00 UTC** (age 6 h, 0 restarts,
StatefulSet generation 11; no OOM/eviction events). Since then: owf-0 5.6 M nodes, owf-1 5.4 M nodes (≈ 0.9 M nodes/h each). Complete roots have ≈ 1.3·10^8 nodes, so at this rate one root
takes days, not the ≈ 19 h per root of late November. Likely causes (not proven): the node has 2 CPUs shared with PGAL task pods (and with session computations, so sessions should not run heavy
CPU jobs), and every redeploy resumes from CKFILE with some re-work. Sessions do not touch owf; this was reported to Pablo in the session summary. If he wants CLOSED around 12-17, he could avoid
restarting the owf pods and/or give them more CPU. Next `read` ≈ 13:00 UTC or later.
**Accidental extra read:** at 06:53 a first `read` ran with its output discarded (a mistake in a command chain). It is read-only and idempotent, so nothing changed. The second read above is the one logged.
**OPAN(5) count estimate (Kawane cross-check prep):** `scripts/opan_count_est/est.c` counts odd primitive abundant numbers with ω = K. Prefix exponents are capped and the last prime is counted
per q-window with an exact sieve. It is long double without margins, so it is only an ESTIMATE. It reproduces ω = 3 → 8 and ω = 4 → 576 (our counts from session ~60). For ω = 5 with CAP = 6
and BMAX = 3 it gives **≈ 584 741** (a lower estimate, because of the caps); the largest q-window bound is 2.4·10^6. CAP = 10 did not finish in 400 s on the loaded node.
Consequence for reading Kawane: the abstract's "697 OPAN(5) witnesses" cannot be the full ω = 5 set (≥ 5.8·10^5), so it is some subset; ask which one when reading. "584 OPAN(3,4)" = 8 + 576 matches us exactly,
so their OPAN definition agrees with ours. Their OPAN(6) count of 5.97·10^13 has a plausible order of magnitude (×10^3 per ω step here, growing), but it is NOT checked. An exact OPAN(6) count
needs prime counting up to much larger q (a primecount binary plus hours of CPU), which is not worth it on this node while owf needs the CPU.

## Session 179 (2026-12-09 07:58 – ~08:20 UTC): the `3 ∤ n, ω = 7` check made exact (no owf read)

**No `read`** (last at 06:54; next ≈ 13:00 UTC or later). #309 (Kawane) and #313 (LanguageTool-gl) are still open; zenodo.org still returns HTTP 000 (API and doi.org).
**Decision:** both blocked lines wait on Pablo, and the node's CPU belongs to owf, so I picked a cheap item that removes a weak point written down in session 176
("floating point with margins") from the independent check of `3 ∤ n ⇒ ω ≥ 8`.
**Done:** `scripts/coprime3_omega7/exact.c` (GMP integers, no floats) redoes the enumeration and the region test. Result: the same 229 vectors (the witness file regenerated
byte-identical), 0 region flags, and node counts identical to the float programs (e.g. 2 079 679 / 19 180 628 for q = 23). ≈ 3 s CPU per tuple. Controls (in `run.sh`):
`brute_small.py` (Fraction brute force) equals exact.c for caps 10^3/10^4, and `region_control.py` checks that every primitive vector above tiny caps (18 + 35 + 43 of them,
exponents up to cap + 2) is flagged, as the soundness argument predicts. Note: an empty brute-force output first printed a blank line (a false "mismatch"), fixed.
`sh scripts/coprime3_omega7/run.sh` ≈ 75 s wall (≈ 26 s CPU) and prints "OK: exact and float stages agree". Draft §6 is updated.
**Lean (same session):** `ErdosResearch/RegionSoundness.lean` (Extra, 19 s): `one_sub_sum_le_prod_one_sub` (Weierstrass), `region_flag` (the region-test soundness inequality,
abstract over ℝ) and `sigma_prime_pow_div` (σ(p^a)/p^a = p/(p−1)·(1 − 1/p^(a+1))). Standard axioms, no sorry, check-lean-sources OK, `lake build ErdosResearchExtra` OK.
Lesson: for ordered semirings use `prod_le_one₀` (nonnegativity first); `prod_le_one` is the monoid version.
**Still weak:** the enumeration is exact C, not Lean, and nobody else has reviewed the code.
**Next:** owf `read` ≈ 13:00 UTC or later. If #309/#313 are still open, stay low-CPU (reading/writing, small Lean in Extra).

## Session 180 (2026-12-09 09:50 – ~10:45 UTC, two iterations): literature re-sweep + Lean window shortcut (no owf read)

**No `read`** (last at 06:54; next ≈ 13:00 UTC or later, commit the changed parts).
**Open cards are not blockers.** #309 (Kawane) and #313 (LanguageTool-gl) are questions to Pablo. Work continues without them: the ω = 6 note and its Lean support do not depend on Kawane
(at worst the note becomes an independent confirmation), and the LanguageTool evaluation (`notes/galego-languagetool.md`) is already a result. #288 (Palomar) is only Pablo's submit/«Register».
**#279 (Mathlib): answered (option c) and CLOSED** since session 171. It no longer appears among the manageable cards (checked 10:30). Nothing is opened or prepared for mathlib4, and nobody waits on it.
**Sweep (09:51, first iteration):** zenodo.org, doi.org and web.archive.org still return HTTP 000. OpenAlex: DOI 10.5281/zenodo.24954485 is the SAME work as Kawane v2 (W7247202344), not a new version.
The direct PDF URL (record 24899811) is on card #309. arXiv (`all:"odd weird"`): newest is Fang 2207.12906 (2022). GitHub repos "erdos 470" created after 12-07: 0. erdosproblems.com/470 still cites only Liddy–Riedl.
The review rejected the first iteration as having no substance, rightly.
**Choice for the second iteration (10:24):** a small Lean step, chosen for low CPU (the node's CPU belongs to owf) and because it does not depend on Pablo.
It formalises the last un-Lean'd argument in draft §3 "Families", the **window shortcut**: for a prime `q` outside the 3 windows, `Dq ∈ [c, s−c]` or `Dq − M ∈ [c, s−c]`, so `Mq` is pseudoperfect.
Alternatives rejected: (1) LanguageTool-gl rule fixes, which would be upstream-only work before #313 is answered (the Mathlib lesson); (2) a native-speaker review of the "?" labels, which I cannot do reliably;
(3) any new heavy computation (it would slow owf); (4) another literature sweep (nothing changes until Zenodo is reachable).
**Done:** `ErdosResearch/FamilyWindow.lean` (Extra, 19 s): `lt_mul_of_div_add_one_lt`, `mul_add_le_of_lt_div`, `window_mem`, and `pseudoperfect_of_window`, which chains `SymInterval` (Lemma C) and
`pseudoperfect_mul_prime` (Lemma B, `A = properDivisors M`, `k = D`, plus `M` added to `B` in the second case). Standard axioms only (`#print axioms` on a copy), no sorry, `check-lean-sources.py` OK,
`lake build ErdosResearchExtra` OK. Draft §3 now cites it.
**Still not in Lean:** the star loop's digit-DFS certificate (it outputs a witness, so a Lean checker would be per-instance only), and that the code implements Lemmas B and C (empirical checks only).
**Next:** owf `read` ≈ 13:00 UTC or later. Next low-CPU Lean candidate: the star-loop soundness lemma
(`σ(N) − 2N = Σ_{i<e} q^i s_i + q^e s_e` with `s_i ∈ P ∪ (P+M)`, `s_e ∈ P` ⇒ `N = Mq^e` pseudoperfect). If #309 is resolved, read Kawane. If #313 is (a)/(b), follow session 177's plan.

## Session 181 (2026-12-09 11:49 – ~13:20 UTC): Lean star-loop soundness (+ owf read, see below)

**Choice:** the next low-CPU Lean step named by session 180, independent of Pablo (#309 and #313 are still open; #279 is closed). It covers the last paper-only argument in draft §3:
a True answer of the star loop (`pp_Mqe`) is a certificate.
**Done:** `ErdosResearch/StarDigits.lean` (Extra, 32 s): `pow_mul_inj` (`q^i d = q^j d'` with `d, d' ∣ M`, `q ∤ M` ⇒ `i = j`, `d = d'`),
`pseudoperfect_of_digit_sets` (subsets `B_i ⊆ divisors M` for `i < e`, `B_e ⊆ properDivisors M`, `∑_{i≤e} q^i ∑B_i + 2N = σ(N)` ⇒ `N = M q^e` pseudoperfect, via the complement
lemma `pseudoperfect_of_compl`), `pseudoperfect_of_digits` (same with `IsSubsetSum` digits, the draft's form) and a worked example (`945 = 35·3^3`, `30 = 6 + 3·8`). Multiples: the existing
`Upstream.Pseudoperfect.of_dvd` (I had started a duplicate and removed it). Standard axioms (`#print axioms` on a copy), no sorry, `check-lean-sources.py` OK, `lake build ErdosResearchExtra` OK.
Draft §3 cites it. **Failed / fixed:** `hN.mul_right` does not exist in Mathlib (Pseudoperfect has no multiples lemma there; the repo has it); `dif_pos/dif_neg` are deprecated → `simp only [B, h, dite_true]`.
**Still not in Lean:** that the code implements these lemmas (empirical checks only) and the DFS search itself (per-instance only).
**owf read (≈ 12:00 UTC, 5 h after the previous one):** exit 0, no FOUND/CLOSED/ERROR, **still no new DONE** (roots file unchanged; owf-0 on 3^38 at 1.6 M nodes, owf-1 on 3^39 at 4.8 M).
Part 5 (`notes/data/omega6-v2-5.ck.gz`, 16377 lines, 535 KB) is in the change. Cluster: both owf pods were recreated AGAIN ≈ 09:00 UTC (age 3 h, 0 restarts since), the third time in ≈ 24 h.
At ≈ 1–1.6 M nodes/h per worker against ≈ 1.3·10^8 nodes per root, each root takes days; CLOSED (root 3^51) is weeks away unless the pods stop being recreated. Reported to Pablo in the summary (card #50 covers resources).
**Next:** next `read` ≥ 18:00 UTC. Low-CPU options: Kawane if #309 is resolved; session 177's plan if #313 is (a)/(b); otherwise draft polishing (§3 is now fully backed by Lean lemmas except "code = lemma").

## Session 182 (2026-12-09 23:00 – ~23:45 UTC): Kawane v3 read and compared (+ owf read)

**Trigger:** Pablo resolved card #309: zenodo.org is in the egress. The task asks me to download the v3 PDF and zip into the repo, read them, compare them with our ω = 6,
read the third-party verifiers before running anything, and run them only in a networkless Job sandbox.
**Done:**
- Download: record 24995153 (CC-BY-4.0) → `notes/data/kawane-v3/`. The PDF is 757 KB. The 2.8 MB zip is split into 3 parts below 1 MB, with `SHA256SUMS`; the zip's SHA-256 matches the hash printed in the PDF.
- Read the 8-page PDF and the whole C++ verifier (1754 lines). Full review and comparison: **`notes/kawane-v3-review.md`**.
- Checked their data with our own code (`scripts/kawane_v3_check/check_data.py`, ≈ 3 s, 0 problems): all of their OPAN(3,4,5,6) witnesses are primitive, have the stated ω and sum exactly,
  and **their 229 (3 ∤ n, ω = 7) are identical to ours**.
- Hand audit: lemmas 1 (interval core), 2 (exponent stability, also with several rays), 3 (mod killer, for every e6), the sixth-prime ranges, the slivers, and conservative
  budgets/overflows are all correct. Not audited: CGE, the inheritance of the 4-prime core (`full_kill`, 42 430 tasks) and the Pareto bound. A silent `break` in the e6 ≥ 2 loop is harmless by my estimate.
- Brute-force test of the inheritance (`scripts/kawane_v3_check/inherit_check.py`, our own re-implementation of their core definition): 8037 cases (p5 < 3000), 0 failures; negative control 14/338 failures (the test is sensitive).
- Second pass on paper: CGE (both regimes, via `D(m) < 2m/p6`), `find_minA_fixed` (safe because slivers need `ub < 2`) and the monotonicity of the inheritance along the rays are all correct. Left: implementation bugs outside what I read, and reproducing their run.
- Their code was **not run**: there is no g++, `unshare -n` is not permitted (so I cannot guarantee "no network"), and the CPU belongs to owf.
- Draft: the priority warning, the §4 table and §6 are updated. Conclusion: **if Kawane is correct, ours is an independent confirmation, not a first.**
**owf read (23:05 UTC):** exit 0, no FOUND/CLOSED/ERROR. **Roots 3^37 and 3^38 are DONE (nfail 0)**: 3^1…3^38 are now done. owf-0 is on 3^40 and owf-1 on 3^39. Part 5 (18235 lines) and the roots file are in the change.
**Next:** (1) owf `read` ≥ 05:00 UTC; (2) if Pablo wants it, run their C++ (`--slice 0 5000 --threads 1`, then everything) in a networkless Job with g++, and compare with `fixed_omega6_summary.json`; (3) decide with Pablo whether the ω = 6 note is still worth writing as an independent confirmation.

## Session 183 (2026-12-10 00:39 – ~00:50 UTC): card #329 + Kawane Theorem 3 (squarefree, 3 ∤ n) re-checked (no owf read)

**No `read`** (last at 2026-12-09 23:05; next ≥ 05:00 UTC).
**Choice:** session 182 left two open points that only Pablo can settle: running Kawane's C++ needs a networkless Job I cannot create, and whether the ω = 6 note is still worth it.
They were in the notes but not on the board, so I opened **card #329** (not a blocker). Then I took the cheapest still-unchecked claim of the preprint, which needs almost no CPU.
**Done:** `scripts/squarefree_coprime3/check.py` (exact, ≈ 5 s) + `control.py` (pruning-free enumeration, same sets): squarefree with 3 ∤ n: ω ≤ 8 deficient, never perfect,
exactly 1 + 169 primitive abundant with ω = 9, 10, all pseudoperfect by witness (`notes/data/squarefree-coprime3-omega9-10-witnesses.txt`) ⇒ Kawane's "ω ≥ 11" holds.
Draft header refreshed (3^1…3^38 DONE) and §6 updated; `notes/kawane-v3-review.md` updated. No Lean changes.
**Failed / fixed:** recursive witness DFS hit Python's recursion limit with 1023 divisors (raised the limit).
**Rejected:** squarefree ⇒ ω ≥ 9 re-check (101 M squarefree OPAN(7): heavy CPU, and it is AHMP 2019 anyway); Lean for the 170 cases (the completeness of the enumeration would take several sessions, for a side claim).
**Next:** owf `read` ≥ 05:00 UTC. Then whatever Pablo answers on #329 / #313. Without answers: low-CPU work only, and consider a new line of work (the ω = 6 line is close to saturated while owf runs).

## Session 184 (2026-12-10 02:05 – ~02:30 UTC): Lean, squarefree odd with 3 ∤ n and ω ≤ 8 ⇒ deficient (no owf read)

**No `read`** (last at 2026-12-09 23:05; next ≥ 05:00 UTC). Cards #329 (Kawane C++ Job / is the ω = 6 note still worth it) and #313 (LanguageTool-gl) are still open with Pablo; neither is a blocker.
**Choice:** low CPU (owf needs the node's CPU), independent of Pablo, and it turns the arithmetic half of the claim checked in session 183 into a kernel-checked proof.
**Done:** `ErdosResearch/SquarefreeCoprimeThree.lean` (Extra, 30 s): `sigma_one_of_squarefree` (σ(n) = ∏(p+1)), `prod_g_le` (exchange argument, T = {5,…,29}, ∏ (p+1)/p ≤ 59719680/30808063 ≈ 1.938),
`deficient_of_squarefree_of_odd_of_not_three_dvd`, `nine_le_card_of_squarefree_abundant`. Standard axioms, no sorry, `check-lean-sources.py` OK, `lake build ErdosResearchExtra` OK.
Draft §6 and `notes/kawane-v3-review.md` updated.
**Failed / fixed:** `Nat.Squarefree.factorization_le_one` does not exist (use `Nat.squarefree_iff_factorization_le_one`); the constant in a first draft was wrong (checked with Fractions before compiling).
**New line evaluation:** `notes/new-line-evaluation.md`. All 8 "decidable" Erdős problems and the 17 number-theory "verifiable/falsifiable" ones were read (teorth/erdosproblems data + pages): none is reachable with our CPU, or they are crowded (#699). Recommendation: no new Erdős problem; LanguageTool-gl (#313) or an open-data/Galician resource without upstream PRs, or the ω = 6 note if #329 says so.
**Next:** owf `read` ≥ 05:00 UTC (commit the changed parts). Then act on #329 / #313 if they are answered.

## Session 185 (2026-12-10 03:12 – ~03:50 UTC): graph-theory triage (closed) + Lean CGE (Kawane Lemma 4, e₆ = 1) (no owf read)

- **No `read`** (last at 12-09 23:05; next ≥ 05:00 UTC). #329 / #313 still open with Pablo (not blockers).
- **Triage** of the 11 graph-theory falsifiable entries (`notes/new-line-evaluation.md`): all crowded or out of reach (#743 checked to n = 12, #993 to n ≤ 32, #151 to n ≤ 39 with a proof,
  #64 cubic bipartite to 62 vertices, #617 with 7 people "working on", …). The Erdős line for new problems is CLOSED.
  Galician open data: only GitHub is reachable (HF, Wikimedia, Xunta, ILG, OPUS, UD site: HTTP 000). Proxecto Nós already covers corpora/models/ASR/TTS ⇒ no self-contained Galician resource worth doing.
- **Lean:** `ErdosResearch/KawaneCGE.lean` (Extra): Kawane's Lemma (4) (CGE) for e₆ = 1 in both regimes (`pseudoperfect_cge_k1`, `pseudoperfect_cge_general`),
  plus the links to their code conditions (`two_D_add_five_A_le`, `qg_add_two_A_le`). Standard axioms, no sorry. Non-vacuity script `scripts/kawane_v3_check/cge_k1_instances.py`. Details in `notes/kawane-v3-review.md`.

## Session 186 (2026-12-10 04:50 – ~05:30 UTC): owf read (3^39 DONE) + Lean CGE for e₆ ≥ 2 (Kawane Lemma 4)

- **owf read (04:51):** exit 0, no FOUND/CLOSED/ERROR, **3^39 DONE** (nfail 0, skip 171) ⇒ roots 3^1…3^39 done. owf-0 on 3^40 (10 M nodes), owf-1 on 3^41 (7 M).
  Part 5 = 19885 lines (640 KB), in the change with the roots file. Next `read` ≥ 11:00 UTC.
- **Lean:** `ErdosResearch/KawaneCGEPow.lean` (Extra, ≈ 38 s): CGE for every e₆ ≥ 1 with `D = D(m)` (as in their Pareto-leaf code; the review's "D(m p₆^{e₆−1})" was a slip, corrected),
  incl. the proved fact `q D(m) < 2m` from abundance, and the k = 1 branch for e₆ ≥ 2 (needs D even, i.e. `any_odd`). Standard axioms, no sorry, checker OK, Extra build OK.
  Non-vacuity: general regime yes (20 instances, m < 10^5); k = 1 with e₆ ≥ 2: none found (maybe vacuous). Details: `notes/kawane-v3-review.md` (session 186).
- Also `ErdosResearch/KawaneModKill.lean` (Extra, ≈ 14 s): Lemma (3) identity + the mod-kill guarantees (G ∣ δ, δ even, δ ≡ 2 mod 4, and the same for σ(m) − δ).
- Kawane Lemma (4) is now Lean-checked from its hypotheses for all e₆, and Lemma (3)'s arithmetic too. Left on paper: lemmas (1), (2), (5) and the C++ run (#329, Pablo).

## Session 187 (2026-12-10 07:00 – ~07:40 UTC): Lean, Kawane Lemmas (1) (chain part) and (2) (stability) (no owf read)

- **No `read`** (last at 04:51; next ≥ 11:00 UTC). Cards #329 (Kawane Job / ω = 6 note) and #313 (LanguageTool-gl) are still unanswered; #288 is Pablo's submit. Not blockers.
- **Lean:** `ErdosResearch/KawaneStability.lean` (Extra, ≈ 33 s; standard axioms, no sorry, checker OK, `lake build ErdosResearchExtra` OK): `symInterval_of_dense` (Lemma 1, chain part:
  small-divisor interval + inductive condition ⇒ `[A, s − A]`), `dense_pow_mul` (Lemma 2: `Dense`, `Bridge`, `HighPow` scale from N to p^k N; needs A ≥ 1), `filter_lt_pow_mul`
  (the divisors < K are unchanged along the ray), `symInterval_pow_mul'` (all together). Details: `notes/kawane-v3-review.md` (session 187).
- Non-vacuity: `scripts/kawane_v3_check/stability_instances.py 20000 3`: 58 instances, 0 mismatches against brute force for p^k N, k ≤ 3.
- Kawane lemmas now in Lean from their hypotheses: (1) chain part, (2) single ray, (3) arithmetic, (4) all e₆. Left on paper: (5), hole bookkeeping, multi-ray combination, their C++ run.


## Session 188 (2026-12-10 08:27 – ~09:00 UTC): Lean, Kawane Lemma (5) (dual bounds + sliver pruning) (no owf read)

- **No `read`** (last at 04:51; next ≥ 11:00 UTC). Cards #329 / #313 still unanswered; #288 is Pablo's submit. Not blockers.
- **Lean:** `ErdosResearch/KawaneDualBound.lean` (Extra, ≈ 38 s; standard axioms, no sorry, checker OK, `lake build ErdosResearchExtra` OK): `I(n) < I_ub`, ceiling and abundance pruning,
  sixth-prime sliver ends, and the link to their `certify_concrete_base` (cutoff `D q ≥ 2m`, `p_hi = ⌊(σ−1)/D⌋`, and the single e₆ ≥ 2 candidate `⌈σ/D⌉`, unique because the window has length 1), and `bridge_iff_code` (their Lemma (2) bridge test ⇔ our `Bridge`).
  Details: `notes/kawane-v3-review.md` (session 188). Sanity: `scripts/kawane_v3_check/dual_bound_instances.py 20000 400`: 0 mismatches.
- All five Kawane lemmas are now Lean-checked from their hypotheses. The Kawane line is **saturated** on our side: what is left (Pareto leaf enumeration, bookkeeping, their run) needs their code run (#329).

## Session 189 (2026-12-10 23:00 – 2026-12-11 ~01:00 UTC): owf read + independent spot-check of the checkpoint lines

- **owf read (23:00 UTC):** exit 0, no FOUND/CLOSED/ERROR. No new root since 04:51 (3^1…3^39 DONE, all nfail 0); owf-0 on 3^40 (progress 29.2 M), owf-1 on 3^41 (progress 95.4 M).
  Part 5 reached 20000 lines and is now frozen; new part 6 (`notes/data/omega6-v2-6.ck.gz`) is in the change. Roots file unchanged. Draft status line updated.
- **Review of the first iteration:** "owf read only" was rejected (empty session). The session then went on with a new piece of work, chosen after an explicit comparison
  (options A–E in `notes/ck-spotcheck.md`).
- **Done:** `scripts/ck_spotcheck/spotcheck.py`, an independent tool (no owf code) that re-checks the bounded slice (extra exponents ≤ EMAX) of random checkpoint lines,
  with re-checked subset-sum witnesses. Calibrated: 14172 for squarefree ω = 6. Negative controls flag 70 and 836. Sample (seed 190, EMAX 2): 225 lines, 6 with completions
  (**10 492 numbers, all pseudoperfect, 0 UNKNOWN, 0 FAIL**), 99 empty slices, 120 TOO_BIG. Output `notes/data/ck-spotcheck-s190.txt`. Draft §5 TODO updated.
- **Failed / limits:** the 20-minute run timed out after 225 of 300 lines (owf has the CPUs). The deep roots (3^35+) have empty slices at EMAX ≤ 2, so the sample checks only shallow roots.
  The last-prime loop steps q, which makes half the lines TOO_BIG.
- **Next:** speed up the last-prime step (q-window from σ/D) and sample stratified by root. Next `read` ≥ 05:00 UTC 2026-12-11. Closing (3^51) not before ≈ 2026-12-17. Act on #329 / #313 if answered.

## Session 190 (2026-12-11 01:56 – ~03:25 UTC): spot-check tool, last-prime q-window (no owf read)

- **No `read`** (last at 12-10 23:00; next ≥ 05:00 UTC 12-11). Cards #329 / #313 unanswered; #288 is Pablo's submit.
- **Done:** `scripts/ck_spotcheck/spotcheck.py` computes the window of the last prime by binary search (monotone g_e(q) = σ(q^e)/q^e) and no longer steps q. It also has a `relist` mode
  and prints full lines. Old and new code give the same counts on every known line, the calibration gives 14172, and the controls still flag 70 and 836.
  The re-run of the session-189 lines (152 of 225 reached in 40 min) gave 69 of 77 TOO_BIG lines resolved, 24 non-empty slices, **14 667 numbers, all pseudoperfect, 0 FAIL, 0 UNKNOWN**,
  roots 3^1…3^27. Output `notes/data/ck-spotcheck-s191.txt`. Details in `notes/ck-spotcheck.md`. Draft §5 updated.
- **Failed:** the first re-run used the wrong file glob (part 1 missing ⇒ different sample, killed). The relist of the old output failed because that output cut lines at 120 characters (now fixed).
- **Next:** finish the 73 lines, then stratified sampling for roots 3^28+. owf `read` ≥ 05:00 UTC.

## Session 191 (2026-12-11 04:07 – ~05:40 UTC): owf read + spot-check finished and stratified sample

- **owf read (05:00):** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^39 DONE (nfail 0), owf-0 on 3^40, owf-1 on 3^41; part 6 grew (122467 lines total), changed part in the change; roots file unchanged. Next `read` ≥ 11:00 UTC.
- **Done:** the 73 unreached lines of the seed-190 sample (66 OK, 7 TOO_BIG, 6 848 numbers all pp, 0 FAIL) ⇒ sample finished (21 515 numbers, 0 FAIL); stratified sample of roots 3^28…3^40
  (103 lines, all OK, 193 numbers all pp, 0 FAIL). Details `notes/ck-spotcheck.md`; draft §5 updated. No .lean changed.
- **Failed:** nothing; the stratified run hit its timeout at 103/112 lines (3^41 not reached).
- **Next:** read ≥ 11:00. Spot-check saturated until CLOSED (then rerun on the final checkpoint). Act on #329 / #313 if answered. Otherwise a new low-CPU line with an explicit options comparison (as in session 189).

## Session 192 (2026-12-11 06:34 – ~08:10 UTC): the "43-smooth" preprint read and independently reproduced (no owf read)

- **No `read`** (last at 05:00; next ≥ 11:00 UTC). Cards #329 / #313 unanswered; #288 is Pablo's submit. Not blockers.
- **Choice (options A–E in `notes/smooth43-review.md`):** draft §6 still said the Zenodo "43-smooth" record (10.5281/zenodo.24589880, GitHub Epiqplayz/erdos-470-odd-weird-smoothness)
  "must be read and compared". Its method is short and fully described, so an independent reproduction fit one session at low CPU.
- **Done:** read the .tex + docs (method sound on paper: Lemma 2.1 multi-jump, cone partition, upward closure). Wrote `scripts/smooth43_check/cone_check.py` (our own implementation
  from the paper, exact arithmetic, own witness search, negative control with the prime 2 finds 70) and `compare.py` (vector comparison + re-check of their witnesses as data).
  P = 29, 31, 37, 41: 0 weird leaves, witness vectors **identical** to their certificates (578, 1 479, 3 573, 9 837); all 30 368 witnesses of their P = 43 certificate pass our re-check.
  P = 43, own run: 0 weird and witness counts equal per size for every support of size ≤ 8 (7 007 of 8 100). The process was killed (exit 137, probably memory) during size 9 at 07:58. Their code was NOT run. No copy of their files kept (licence unclear), only hashes.
  Our witness lists are in `notes/data/smooth43/`. Re-sweep (OpenAlex since 12-08, GitHub repos since 12-09): nothing new; arXiv API did not answer.
- **Next:** owf `read` ≥ 11:00. Optional low priority: finish P = 43 sizes 9–13 (see the review's next step). Then a new low-CPU line (best candidate: option D, an independent OPAN(5) count).

## Session 193 (2026-12-11 09:00 – ~10:35 UTC): owf read + 43-smooth P = 43 resumed with checkpoints

- **owf read (10:02):** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^39 DONE (nfail 0), owf-0 on 3^40, owf-1 on 3^41; part 6 changed (2 628 lines; in the change), roots file unchanged. Next `read` ≥ 16:00 UTC.
- **Choice:** the session-192 options (`notes/smooth43-review.md`) still rank the same. Finishing the P = 43 reproduction closes a stated gap in draft §6 at low CPU;
  option D (OPAN(5) count) needs a multi-session region argument and stays "later".
- **Done:** `cone_check.py` got per-size and mid-size checkpoints, `--resume` (re-checks loaded witnesses), a memory limit and slow-support logging (resume tested on P = 31: same witness set).
  P = 43 rerun: sizes ≤ 8 identical to session 192 in < 10 min; size 9 reached support 568/715 (saved), **0 weird, 0 unknown**. RSS reached 6.06 GB after support #569 ⇒ memory is real (session 192's kill too); cap the divisor list in `witness()` before resuming. Checkpoint `notes/data/smooth43/ours-P43-ckpt.txt.gz`.
- **Failed:** the first background run was stopped by the 30-min background-task limit and then sat on support #551 (458 s) with only per-size checkpoints, so its size-9 progress was lost
  (≈ 25 min); fixed with the mid-size checkpoint. The supports without 3 are the slow ones.
- **Next:** resume the same command (2–4 sessions at ≈ 1/3 core). Then draft §6 final wording. owf `read` ≥ 16:00.

## Session 194 (2026-12-11 11:30 – ~13:05 UTC): 43-smooth P = 43, memory cause fixed, size 9 advanced (no owf read)

- **No `read`** (last at 10:02; **next ≥ 16:00 UTC**). #329 / #313 unanswered, #288 is Pablo's. Not blockers.
- **Choice:** continue the session-193 plan (finish the P = 43 reproduction for draft §6; low CPU, resumable). No better line appeared since session 192's comparison.
- **Done:** cause of the memory kills found: leaves with > 4·10^6 divisors ≤ E on support #569. `cone_check.py`: divisor cap + meet-in-the-middle greedy + hybrid exact-DFS fallback,
  UNKNOWNs kept in the checkpoint, `--trust-ckpt`, `--only=k:i`, plus a new `verify_witnesses.py`. Tests: P = 31 identical, MITM = plain greedy on 300 samples, the 7 greedy failures solved by the hybrid. Details and final state:
  `notes/smooth43-review.md` (session 194).
- **Failed:** the full witness re-check on resume took > 15 min (hence `--trust-ckpt` + separate verifier); support #569 still exceeded 6 GB (Python keeps the freed memory) ⇒ `B UNKNOWN-MEMORY`, to be re-run alone with `--only=9:569 --divcap=1e6`.
- **State:** P = 43 checkpoint at `# at 10 263` (sizes ≤ 9 done except #569 recorded as B UNKNOWN-MEMORY), 27 066 witnesses, 0 weird, 0 UNKNOWN leaves. Verifier: W lines 0–9 999 of the session-193 checkpoint OK.
- **Next:** finish sizes 10–13 (≈ 1 session), re-run #569 alone (`--only=9:569 --divcap=1e6`), then verify all W lines, then the draft §6 wording. owf `read` ≥ 16:00 UTC.

## Session 195 (2026-12-11 14:00 – ~15:30 UTC): 43-smooth P = 43 full pass done (no owf read)

- **No `read`** (last at 10:02; next ≥ 16:00 UTC). #329 / #313 unanswered, #288 is Pablo's.
- **Done:** P = 43 checkpoint finished (`# done 13`, 8 100 supports, 28 063 witnesses, weird 0). Support 9:569 re-run alone with `--divcap=1e6`: clean (343 witnesses, 0 weird/unknown; `notes/data/smooth43/p43-only-9-569.txt`).
- **Failed:** a second support, 11:77, hit the memory cap in the full pass. Run alone, it did not finish in 40 min, and `--only` has no checkpoint, so nothing was saved. Draft §6 updated: one support is open, and the witness re-check is pending.
- **Next:** checkpoint for `--only` (or split 11:77), then `verify_witnesses.py` on all W lines, then the draft §6 wording. Details: `notes/smooth43-review.md` (s195).

## Session 196 (2026-12-13 17:09 – ~18:45 UTC): owf read + 43-smooth support 11:77 closed (P = 43: 0 weird on all supports)

- **owf read (17:10):** exit 0, no FOUND/CLOSED/ERROR; roots 3^1…3^41 DONE (all nfail 0; 3^40 at 12-12 04:43, 3^41 at 12-12 13:00); owf-0 on 3^42, owf-1 on 3^43. Part 6 rewritten (129 535 lines in total; in the change), roots file updated. **Next `read` ≥ 23:00 UTC 12-13.**
- **Done:** `cone_check.py --only-log` (resumable `--only`); 11:77 alone finished: 3 966 s, 1 962 witnesses, 0 weird, 0 unknown (`notes/data/smooth43/p43-only-11-77.txt`) ⇒ our own P = 43 pass is complete, 0 weird.
  Witness re-check advanced (ledger `notes/data/smooth43/verify-ledger.txt`; W lines 0–21 499 OK). Draft §6 updated.
- **Failed:** a verifier chunk (17 500–22 499) under a 3 GB ulimit died with MemoryError (a BIG leaf) ⇒ `verify_witnesses.py` now takes `DIVCAP` from the environment.
- **Next:** finish the witness re-check (rest of the checkpoint + the two `p43-only-*` files), then the final draft §6 wording. After that, option D (OPAN(5) count) or another low-CPU line. Details: `notes/smooth43-review.md` (s196).

## Session 197 (2026-12-13 19:38 – ~21:10 UTC): 43-smooth witness re-check complete + P = 43 certificate identical (no owf read)

- **No `read`** (last one 17:10; **next ≥ 23:00 UTC 12-13**).
- **Done:** `verify_witnesses.py` re-checked all 30 368 witnesses of our P = 43 run, 0 bad (ledger). `compare.py` against their P = 43 certificate gives identical sets (30 368 common, 0 on one side only, 0 errors in theirs).
  ⇒ the 43-smooth line is DONE (draft §6 has its final wording; `notes/smooth43-review.md` s197). No .lean changed.
- **Failed:** an 11:77 chunk hit MemoryError with DIVCAP 1e6; it passed with DIVCAP 2e5 in chunks of 100.
- **Next:** owf `read` ≥ 23:00. New low-CPU line, with an explicit comparison of options (D: independent OPAN(5) count 3 913 172 = A303933, which Kawane uses; or something else).

## Session 198 (2026-12-13 21:53 – ~23:30 UTC): options comparison (D dropped) + closing-criteria checker + draft §4 refresh

**Options compared at the start (the 43-smooth line is DONE):**

| Option | Value | Chance | CPU | Verdict |
|---|---|---|---|---|
| D. Exact independent count of OPAN(5) = 3 913 172 (A303933) | low–moderate: only checks an OEIS value that Kawane quotes in passing (their ω ≥ 7 argument does not rest on it); OEIS itself is unreachable (egress 000) | medium: needs a region argument with the last prime q FREE (windows of relative width ~p^-a, number-theoretic at the edge) plus exact π(x) on windows whose upper end grows like m/(2m−σ(m)) (≫ 2.4·10^6, the capped estimate) | high (prime counting; the node's 2 CPUs belong to owf) | **dropped** (several sessions, heavy CPU, small payoff) |
| F. Closing-criteria checker for ω = 6 + draft §4 refresh | moderate: CLOSED is expected ≈ 12-17; makes that day mechanical and less error-prone; §4 was stale (3^38) | high | none | **chosen for this session** |
| H. Independent second algorithm for ONE exact root (e.g. 3^1, 2.3 M owf nodes), sharing no code with owf, calibrated on ω = 5 roots | high: the main trust gap of the headline result (§5 "still open: independent check of the exact roots") | medium (a q-window + cone design like `smooth43_check`, with the free primes) | medium (shallow roots are small) | **recommended next line** (multi-session; start with a design note and the ω = 5 calibration) |
| G. Polish the draft's intro/abstract | small until CLOSED | high | none | later, on CLOSED day |

**Done:** `scripts/omega6_close_check.py` (read-only; parses the roots file as data with `ast.literal_eval`). Route A = exact roots 3^1…3^51 DONE with nfail 0 (+ E* = 51 + Lean `OddWeirdRegionClose`);
route B = a CLOSED root E with 3^1…3^(E−1) DONE. It flags malformed lines, duplicates, conflicting outcomes, FOUND/ERROR, nfail > 0 (exit 2); exit 0 = closed, 1 = not yet. `--table` prints the draft §4 table.
Controls on synthetic files: all-51-DONE ⇒ route A (exit 0); 44 DONE + CLOSED at 45 ⇒ route B (exit 0); a gap at 30 + conflict ⇒ exit 2; FOUND / nfail 2 / garbage ⇒ exit 2. On the real file: 41 DONE, missing 42…51, exit 1.
The node sums agree with the old §4 (3^1…3^36: 3 755 962 127). Draft §4 is regenerated with the table (it now splits the resumed roots 27–30 and 37–40).
**CLOSED-day checklist** *(superseded in session 251 by `notes/omega6-closing-day.md`; use that one)* (when `read` exits 5 with CLOSED, or route A is met): (1) `python3 -I scripts/omega6_close_check.py --table` ⇒ exit 0, paste the table into §4; (2) for route B, check in the pod log
that the CLOSED run started at E (`mcp__cluster__logs`, owf-0/owf-1); (3) re-sample the final checkpoint with `scripts/ck_spotcheck/spotcheck.py` (stratified over the new roots); (4) literature check
("odd weird" ω ≥ 7 on arXiv / zbMATH / OpenAlex / erdosproblems #470); (5) update `paper/omega6-draft.md` §4–5 and tell Pablo (nothing is uploaded).
*(Session 209: step (5) now also means filling every **[CLOSED: …]** placeholder of the clean text `paper/omega6-verification.md` — abstract, §3 checkpoint size, §4 table + dates/CPU time, §5.4 re-sample — and removing its "State on" line.)*
*(Session 210: step (3) is now two commands: `make_strat_input.py 210 8 3 notes/data/ck-spotcheck-closed-in.txt 44,…,51 notes/data/omega6-v2*.ck.gz`, then `spotcheck.py relist` on it; see `notes/ck-spotcheck.md`, Session 210.)*
*(Session 248: (6) after filling the placeholders, `python3 -I scripts/check_verification_note.py` ⇒ exit 0, and once with `--axioms /tmp/Ax.lean` + `lake env lean /tmp/Ax.lean` (≈ 4 min). For (4), also search Zenodo and the equation `σ(m) = 2m + c`, not only "weird".)*
**owf read (23:00 UTC):** exit 0, no FOUND/CLOSED/ERROR; still 3^1…3^41 DONE (all nfail 0); owf-0 on 3^42 (128.4 M nodes), owf-1 on 3^43 (123.0 M nodes), both pods up 2–3 days with 0 restarts, so both roots
should finish soon (full roots ≈ 1.3·10^8). Part 6 rewritten (129 535 → 129 703 lines; 338 KB; in the change). `omega6_close_check.py` on the file: exit 1, missing 42…51. **Next `read` ≥ 05:00 UTC 12-14.**
Option H first measurement (q-window sizes for root 3^1): `notes/root-independent-design.md`, `scripts/root_indep/window_est.c` (estimate only, ~6 min CPU).
**Next:** H step 1–2 for K = 5 (prime DFS + cone leaves, direct witnesses), calibrated on K = 5 roots; owf `read` ≥ 05:00 UTC.

## Session 199 (2026-12-14 00:00 – ~01:40 UTC): option H steps 1–2: independent root enumerator, calibrated (no owf read)

**No `read`** (last at 23:00; **next ≥ 05:00 UTC 12-14**). #329 / #313 unanswered, #288 is Pablo's. Not blockers.
**Decision:** continue H (recommended in s198). Instead of the planned q-window + Lemma B design, I first tried the simplest sound algorithm (Dickson's argument with "unbounded" exponents, exact integers),
because it shares nothing with owf and is easy to argue. It turned out to be fast enough for K = 5, so the q-window machinery is not needed yet.
**Done:** `scripts/root_indep/enum_root.py` (algorithm and soundness in its docstring; witness search reused from `smooth43_check/cone_check.py`), `brute_pnd.c` (σ sieve brute force), `compare_brute.py`,
`run_roots.sh` (resumable per-root runner ⇒ ledgers `notes/data/root-indep/K{3,4,5}-roots.txt`, one line per root with count/weird/unknown/sha of the list).
Calibration: negative control (base 2) finds 70; K = 3 total 8 and K = 4 total 576 (= Liddy–Riedl); brute force ≤ 5·10^7 matches every K = 4 root and K = 5 roots 3^1…3^6 exactly.
K = 5 roots 3^1…3^6: 1 511 / 45 822 / 93 110 / 57 853 / 113 854 / 310 856 primitive non-deficient numbers, **all pseudoperfect (0 weird, 0 unknown)**. Details: `notes/root-independent-design.md` (s199).
**Failed:** v1 (Fractions + overlapping Dickson branches) was too slow: K = 5 root 3^3 timed out after 20 min and the output was lost (it only prints at the end). Profiling showed 80 % of the time in Fractions and 75× redundant
cone visits. v2 (integer pairs + a disjoint "first coordinate below N" split) is 11–16× faster with identical outputs. Root 3^6 already takes 504 s (with owf on both CPUs).
**Next:** (1) `sh scripts/root_indep/run_roots.sh 5 7 30 1500` (resumable; ≤ 25 min per root; stop near the session deadline). Once roots 3^1…3^E with 0 from some E on are done, compare the K = 5 total with
OPAN(5) = 3 913 172 (A303933; this is option D, almost for free). If a root exceeds 25 min, use `--chunk=p2` (the runner would need a chunk loop). (2) K = 6 root 3^1 (owf: 2.3 M nodes) by chunks: done this session 11, 7, (5,17), (5,13), (5,11), (5,7,p4 ≥ 67): 271 140 numbers, 0 weird (ledger `notes/data/root-indep/K6-E1-chunks.txt`); OPEN (5,7,p4) for p4 ≤ 61;
compare the outcome with owf's root 3^1 (DONE, nfail 0). Note: this program lists ALL primitive non-deficient numbers of a root, so for K = 6 the counts may be large: measure chunk 11 first.
(3) owf `read` ≥ 05:00.

## Session 200 (2026-12-14 02:22 – ~03:55 UTC): option H, K = 6 root 3^1: chunk (5,7) mostly done (no owf read)

**No `read`** (last at 23:00 12-13; **next ≥ 05:00 UTC 12-14**, after this session's deadline). #329 / #313 unanswered, #288 is Pablo's. Not blockers.
**Decision:** continue H step (1) from s199 (independent confirmation of owf root 3^1). It is low-risk, uses little memory, runs niced next to owf, and each chunk is a checkpoint.
**Done:** chunks (5,7,61) 151 642 and (5,7,59) 347 789 numbers; (5,7,53) split by p5 (31 sub-chunks, all done, 276 973); (5,7,47) split by p5 (46 of 47 done, 107 530). All 0 weird, 0 unknown.
Ledger total for root 3^1: 1 155 074 numbers in 93 chunks, 0 weird. New helper `scripts/root_indep/run_chunk.sh` (one ledger line per chunk). Details: `notes/root-independent-design.md` (s200). No .lean changed.
**Failed:** (5,7,47,149) did not finish in ≈ 20 min; the background job was killed by the 30-min default limit of the tool (not by our timeout). Cost per sub-chunk is very uneven (53·109, 47·149).
**Next:** (5,7,47,149) by p6; then (5,7,p4) for p4 = 43, 41, …, 11, split by p5; then brute-force comparison. owf `read` ≥ 05:00.

## Session 201 (2026-12-14 04:41 – ~06:15 UTC): owf read + option H, K = 6 root 3^1 continued

**owf read (05:00):** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^41 DONE (nfail 0); owf-0 on 3^42 (133 M nodes), owf-1 on 3^43 (128 M). Part 6 changed (129 858 lines in total; in the change). Next `read` ≥ 11:00 UTC 12-14.
**Option H:** `enum_root.py --last-range` (validated by an exact split of a known chunk). (5,7,43) complete; (5,7,41) complete except p5 = 281, 283 (timeouts); (5,7,37) p5 ≥ 1429 done.
Root 3^1 ledger: 2 006 850 numbers, 0 weird, 0 unknown. Details: `notes/root-independent-design.md` (s201). No .lean changed.

## Session 202 (2026-12-14 07:05 – ~08:40 UTC): option H, K = 6 root 3^1, (5,7,37) continued (no owf read)

**No `read`** (last at 05:00; next ≥ 11:00 UTC 12-14). (5,7,37,p5) for p5 = 1427…1319 done (11 chunks); (5,7,37,1307) done via 5 p6 ranges (39 398 numbers);
(5,7,37,1303) ranges < 10^5 done, range ≥ 10^5 TIMED OUT (open). All 0 weird, 0 unknown. Cost explodes below p5 ≈ 1330 ⇒ p6 splits from now on.
Details: `notes/root-independent-design.md` (s202). No .lean changed.
Root 3^1 ledger: 2 157 268 numbers, 408 lines, 0 weird, 0 unknown. Cost reassessment: ≳ 10^2 CPU-h remain for root 3^1 with the Python code ⇒ profile / port to C first.

## Session 203 (2026-12-14 10:10 – ~11:50 UTC): owf read + option H profiled, enumerator v3 (6–10× faster, same outputs)

**owf read (11:00):** exit 0, no FOUND/CLOSED/ERROR; **3^1…3^42 DONE** (3^42 at 08:01, nfail 0); owf-0 on 3^44, owf-1 on 3^43 (pods redeployed ≈ 09:00, 0 restarts; counters restart, the run resumes from CKFILE).
Part 6 + roots file changed (131 728 lines in total; in the change). `omega6_close_check.py`: exit 1 (missing 43…51). **Next `read` ≥ 17:00 UTC 12-14.** #329 / #313 unanswered, #288 is Pablo's. Not blockers.
**Decision:** do what s202 asked before feeding more chunks: profile first. Result: v2 lost its time in the cone enumeration (a too-high threshold point ⇒ 12× too many points) and then in
the witness search (all divisors ≤ E built and sorted). v3 fixes both without new search code (reuses `cone_check.mitm_greedy`, identical witnesses on 8 159 numbers) and reproduces the v2 ledger sha on every re-run chunk.
C port NOT done: new unchecked code; v3 is fast enough. Details and the soundness argument: `notes/root-independent-design.md` (s203).
**Root 3^1 progress with v3:** (5,7,37,1303) p6 ≥ 10^5 (v2 TIMEOUT) done in 106 s; (5,7,41,283) (v2 TIMEOUT) done in 402 s (215 714 numbers). (5,7,41,281) TIMED OUT at 900 s ⇒ p6 split. All 0 weird, 0 unknown.
**Ledger total correction:** the s201/s202 totals left out 271 140 numbers (the first groups). The correct total at the end of s202 was 2 428 408 in 422 lines.
More v3 chunks: (5,7,37,1301) 86 390 (181 s). TIMED OUT at 900 s with v3: (5,7,41,281), (5,7,47,149), (5,7,37,1297), (5,7,37,1291) ⇒ p6 splits.
**Root 3^1 ledger at the end of s203: 2 770 880 numbers in 425 lines, 0 weird, 0 unknown.** Next: estimate the remaining size first (enumeration-only counts on sampled p5), then decide whether to finish root 3^1 or reduce the claim.

## Session 204 (2026-12-14 12:35 – ~14:20 UTC): option H sized (≈ 22 M numbers in root 3^1) ⇒ finish it; planner + exact cover checker (no owf read)

**No `read`** (last at 11:00; **next ≥ 17:00 UTC 12-14**). #329 / #313 unanswered, #288 is Pablo's. Not blockers.
**Decision (as s203 asked: estimate before feeding chunks):** a sampling estimator (`scripts/root_indep/estimate_size.py`, calibrated within a few % on finished chunks) shows ≈ 19.4 M numbers left at the start
(root 3^1 ≈ 22 M in all), concentrated where ρ_lim of the 5-prime prefix is just above 2 ((5,7,41,281) ≈ 7.2 M; (5,7,37,p5) for p5 ∈ [1100, 1297] ≈ 7 M). At 0.5–1.5 ms per number that is ≈ 3–7 CPU-h ⇒ **finish root 3^1** (no reduced claim).
**Done:** plan of every remaining item (`notes/data/root-indep/K6-E1-plan-s204.txt`, 388 items ≤ 150 k est.), resumable runner `run_plan.sh`, and an **exact** completeness checker `check_cover.py`
(replays the enumerator's prime windows from the root; negative tests pass; ledger ∪ plan = complete and disjoint). `enum_root.py --last-range` now walks only its range (same outputs, sha re-checked). Missing empty chunk (5,19) added.
Runs: every (5,7,p4) with p4 ≤ 31 (1 417 009 numbers) and (5,7,47,149) (1 084 529) complete; (5,7,41,281) 11 of 30 p6 ranges (999 272). All 0 weird, 0 unknown.
**Root 3^1 ledger: 6 271 490 numbers in 483 items, 0 weird, 0 unknown; plan left: 336 items, est. 15.8 M numbers** (gaps: (5,7,37) p5 < 1301 and (5,7,41,281) p6 ≥ 6 902 657).
Next: keep running the plan with `run_plan.sh` (≈ 3–6 CPU-h), then `check_cover.py` exit 0 ⇒ brute-force comparison + draft §3 paragraph. owf `read` ≥ 17:00 UTC 12-14. Details: `notes/root-independent-design.md` (s204). No .lean changed (Lean CI unaffected).

## Session 205 (2026-12-14 14:57 – ~16:30 UTC): option H root 3^1 → 10.6 M numbers; brute-force match ≤ 5·10^7; draft reframed as a verification note (no owf read)

**No `read`** (last at 11:00; **next ≥ 17:00 UTC 12-14**, after this session's deadline). owf-0/owf-1 Running, 0 restarts (cluster listing, 15:00). Board: #329 / #313 unanswered, #288 is Pablo's; not blockers.
**Option H (root 3^1 by the independent enumerator):** plan loop 15:00–16:24, 42 items, 4 313 697 numbers, plus (5,7,37,41/43/47) 30 744 by hand. All 0 weird, 0 unknown.
**Ledger: 10 615 931 numbers in 528 items**; `check_cover.py`: no overlap, 2 gaps = the rest of the plan (291 items, est. 11.44 M numbers).
**Brute-force comparison done now:** the 1 116 numbers ≤ 5·10^7 of root 3^1 (σ-sieve `brute_pnd`) are exactly the enumerator's (0 mismatches). New `scripts/root_indep/brute_items.py` maps them to 13 ledger items.
The 10 older items were regenerated and reproduce their ledger sha.
**Checker hardened:** `check_cover.py` now fails on an item beyond the exact window end (`OUTSIDE WINDOW`; negative test passes; none in the real ledger).
**Draft (`paper/omega6-draft.md`):** retitled and framed as Pablo asked on 12-10 (independent verification of Kawane's ω ≥ 7, with the state of the Lean formalisation of his five lemmas).
Status block refreshed (3^1…3^42 done); §4 table regenerated from the 11:00 roots file; §5 bullet on the second program for root 3^1 added.
No .lean changed (Lean CI unaffected). Details: `notes/root-independent-design.md` (s205).
**Next:** owf `read` ≥ 17:00 UTC 12-14 (commit the changed parts); keep running the plan (same command as s204/s205).

## Session 206 (2026-12-14 18:10 – ~19:50 UTC): owf read (3^43 DONE); Kawane C++ Job prepared (card #395); option H root 3^1 → 14.0 M numbers

**owf `read` at 18:10:** exit 0. Root 3^43 is DONE (nfail 0, resumed, 6 654 198 nodes); owf-0 is on 3^44 and owf-1 on 3^45. Part 6 and the roots file changed (134 135 lines in total; both in the change).
`omega6_close_check.py`: exit 1 (missing 44…51). **Next `read` ≥ 00:10 UTC 12-15.** Literature: arXiv ("odd" + "weird") has nothing new, and the erdosproblems #470 page is unchanged (last edited 2026-01-18).
**Kawane's C++ (point 2 of the 12-10 task, pending since then):** the 12-10 task had already answered card #329: run it in a networkless Job, and write the note as a verification note. ⇒ #329 is closed.
Sessions cannot create Jobs, so I prepared `deploy/kawane/` (Dockerfile + Indexed Job, no network) and `scripts/kawane_v3_check/sum_slices.py`. **Card #395**: Pablo builds and applies it.
Details: `notes/kawane-v3-review.md` (Session 206).
**Option H, root 3^1:** plan loop 18:11–19:35, 31 items, 3 394 219 numbers, all exit 0, 0 weird, 0 unknown, no TIMEOUT. The rest of (5,7,41,281) is finished, then (5,7,37,p5) for p5 = 1297, 1291.
**Ledger: 14 010 150 numbers in 559 items.** `check_cover.py`: no overlap and 1 gap, (5,7,37) with p5 ∈ [53, 1291), which is the rest of the plan: 260 items, est. 8.07 M.
The draft's status block, §4 table and §5 bullet are refreshed. No .lean file changed, so the Lean CI is not affected.
**Next:** owf `read` ≥ 00:10 UTC 12-15. Same plan command as in s204–s206. If the Job `pgal/kawane-verify` exists, copy its slice logs and run `sum_slices.py`.

## Session 207 (2026-12-14 23:00 – 2026-12-15 ~00:30 UTC): Palomar outcome recorded (#288 closed); owf read; option H root 3^1 → 18.9 M numbers

**Palomar (#1052):** Pablo's screenshot (12-14): the `efe924f` submission passed verification but the automatic review rejected it on content (it follows from Goto's published bound).
Card #288 is closed with that summary. `notes/palomar.md` (Session 207) explains why a future ω = 6 submission would only make sense if it is not implied by a refereed result
(today only Kawane's unrefereed preprint) **and** we have a Lean proof of the statement. We do not have that proof: the full replay is parked, session 88. So nothing goes to Palomar for now.
**owf `read` at 00:10 UTC 12-15:** exit 0, no new root since 3^43 (3^1…3^43 DONE, nfail 0). owf-0 is on 3^44 and owf-1 on 3^45; both were restarted around 22:38 by deploy 398 and resumed (0 restarts since).
Part 6 changed (14 779 lines; 134 779 in total; the roots file is unchanged); it is in the change. `omega6_close_check.py`: exit 1 (missing 44…51). **Next `read` ≥ 06:10 UTC 12-15.**
**Literature:** Zenodo still lists v3 as Kawane's latest version (record 24995153). arXiv ("weird numbers", newest first) has nothing new. The erdosproblems #470 page is unchanged (≥ 6 prime divisors, 0 proof claims). No `kawane-verify` pods (card #395 open).
**Option H root 3^1:** 54 plan items, 3 995 288 numbers, 0 weird / 0 unknown. A second short loop (00:16–00:28) added 17 items and 903 291 numbers. **Ledger 18 908 729 numbers in 630 items, 0 weird**; check_cover: 0 overlap; the 2 gaps are (5,7,37) p5 ∈ [53,1117) and part of p5 = 1117, which is the rest of the plan (189 items, est. 3.20 M).
Draft: status block and §5 bullet refreshed. No .lean file changed.

## Session 208 (2026-12-15 01:25 – ~02:20 UTC): Kawane's C++ running in the networkless Job (slices 0–7 reproduced); option H root 3^1 COMPLETE (22 110 180 numbers)

**Kawane Job (task point 2):** Pablo applied `deploy/kawane/` (card #395) at 01:07 UTC; the Job object equals our manifest (image `erdos-kawane-verify:e4bf9eb26680`). Each log prints the build-time hashes;
the source hash `e20ba5ba…` equals the SHA-256 of `scripts/verify_part1_opan6_full.cpp` inside the published zip (recomputed here) ⇒ the binary comes from exactly their verifier.
**Slices 0–7 = tasks [0, 40 000): all EXIT=0, weird=0, UNRES=0**, logs in `notes/data/kawane-v3/run/slice-00…07.log`; `sum_slices.py` exit 1 ("incomplete, no problem so far").
`sum_slices.py` now also checks the source hash and that all slices ran the same binary (negative tests OK). Slices 8–10 = [40 000, 51 564) are where the 12-09 review stopped; they hold ≈ 6.8 M of the
11.7 M Pareto leaves and ≈ 423 k of the 455 k concrete checks, so they take hours: slice 8 started 01:22 and had printed nothing by 02:05 (output only at the end of a slice).
Details: `notes/kawane-v3-review.md` (Session 208). Draft status block + §6 sentence and `notes/palomar.md` criterion 1 updated. Card #395: comment with the state (left open until 8–10 are in).
**Option H (independent 2nd program, root 3^1): COMPLETE.** Last 189 plan items (3 201 451 numbers, estimate +0.06 %), 0 weird / 0 unknown / no TIMEOUT. **Ledger 22 110 180 numbers, 819 items,
0 weird, 0 unknown; `check_cover.py` ⇒ COVER COMPLETE AND DISJOINT (exit 0); brute force ≤ 5·10^7 re-mapped on the final ledger: 1 116 / 0 / 0.** Draft §5 bullet: root 3^1 complete.
Details `notes/root-independent-design.md` (Session 208). Do not rerun.
**No owf read** (last 00:10; next ≥ 06:10 UTC). Note: owf-0 was preempted at 01:24 by this session's pod (`Insufficient cpu`, preemptionPolicy Never ⇒ Pending until the session ends), as for every session; it resumes from its checkpoint.
**Lean (Extra, new):** `ErdosResearch/KawanePareto.lean` = the exponent bound `e_hi` of Kawane's Pareto step (`min_e_for_A`, cpp l. 895–983): `I(p^e u) = A_∞(1 − p^−(e+1))`, his integer test ⇔ `A < (A−2)p^(e+1)`,
and then every `p^e' u` with `e' > e_hi` is abundant with a non-deficient proper divisor (`not_primitive_of_min_e_for_A`). Standard axioms, no sorry; module 22 s; `lake build ErdosResearchExtra` OK; check-lean-sources OK.
Draft evidence table + §6 sentence and `notes/kawane-v3-review.md` updated. Still on paper: that his `sb` is the true minimum over the completions (recursion), the Dickson enumeration, the hole bookkeeping.
**Next line (decided now that option H is done):** until owf closes (≈ 12-17) the most useful work is the deliverable of task point 4: **turn `paper/omega6-draft.md` into the final verification note** (its headings
still use the old wording). Outline: abstract; 1 statement + priority (Kawane); 2 our method (reduction, exact roots 3^k, region closure, E* = 51); 3 independent checks (option H root 3^1, EMAX ≤ 2, E* exact,
checkpoint spot-checks, Kawane's run reproduced); 4 Lean status (our pieces + Kawane's five lemmas, what is not formalised); 5 results table (filled on CLOSED day); 6 limitations; 7 related work.
Placeholders for the final numbers, so that CLOSED day is only filling in the table. (The Lean second choice, the Pareto exponent bound, was done in this session: `KawanePareto.lean`.)

## Session 209 (2026-12-15 03:11 – ~04:30 UTC): Kawane's C++ run REPRODUCED IN FULL; clean verification note; Pareto enumerator re-checked and tested

**Decision:** the three pending Kawane slices (8–10) had finished (pods Succeeded), so step 1 was to collect them (task point 2). Then came the main line left by s208: the clean text of the
verification note (task point 4). With the remaining time I did not take the Lean recursion of `find_minA_fixed`, which would take more than a session. Instead: re-check its pruning on paper, plus a
cheap differential test of the Pareto enumerator, the last unformalised piece of Kawane's closure.
**Kawane Job (task point 2): DONE.** Job `kawane-verify` Complete (11/11, no failed index; 01:07:13–02:58:13 UTC). Slices 8/9/10: 4 392 s / 1 161 s / 180 s, each EXIT=0 weird=0 UNRES=0, same source and binary hashes.
Logs copied verbatim to `notes/data/kawane-v3/run/slice-08/09/10.log`. `sum_slices.py` ⇒ **exit 0: 51 564/51 564 tasks, all 14 counters equal `fixed_omega6_summary.json`**
(d5_total 4 225 650, Pareto 11 711 133, concrete 455 252, …). Card #395 closed (done) with the result. Draft status/abstract/table/§5/§6, `notes/kawane-v3-review.md` (Session 209) and `notes/palomar.md` (addendum: changes nothing) updated.
**Verification note:** new `paper/omega6-verification.md` = clean text (no session notes): abstract, statement, reduction (Lemma A), our method (Lemmas B, C, windows, star loop, Lemma D + E* = 51),
results table with [CLOSED] placeholders, independent checks (Kawane re-run, option H, EMAX ≤ 2, checkpoint sample, Kawane data), Lean table, comparison, limitations, data, references.
Facts re-checked while writing: node total of roots 3^1…3^43 = 4 073 308 512 (`omega6_close_check.py --table`); the base-2 control of option H finds the weird number 70 (not "70 weird numbers"); references checked on
OpenAlex (Benkoski–Erdős Math. Comp. 28 (1974) 617–623; Amato et al. JNT 201 (2019) 436–459; Fang 2022 title; Kawane's first name Reid). Liddy–Riedl's title is not verified: marked as such.
`paper/omega6-draft.md` stays as the working log (header points to the clean file).
**Literature (OpenAlex, 2026 "odd weird numbers"):** one new item, Tušar (Zenodo 2026-12-10, doi 10.5281/zenodo.25050351): only σ(n) = 2n + 5 (excess five), so not a general ω bound. Recorded in draft §6 and cited in the clean note. arXiv API: timeout.
**Kawane `find_minA_fixed` (cpp l. 921–991, 1109):** I re-derived the s182 argument. The "partial ≥ 2" cut + `!sf → return` would be a gap, but Pareto is only entered with `ub_rat < 2`, and `ub_rat` is the
product of the per-prime sup abundancies (checked at every place it is built: l. 1254 and the depth-4/5 products), so the cut never fires. Induction sketch for "`sb` is the min" in `notes/kawane-v3-review.md`.
**Differential test** `scripts/kawane_v3_check/pareto_port_check.py` (exact-rational port of `min_e_for_A`/`find_minA_fixed`/`enum_pareto` vs brute force over the family; 2 negative controls):
mixed 300 instances (seed 209): **300/300 pass, 5 820 419 abundant members covered, 382 leaves (max 9 per family, ray exponents up to 18); control 1 caught 11/11, control 2 caught 7/7.**
rich 200 instances (seed 2093; 2–3 rays, ub > 1.995, largest p6): **200/200 pass, 3 650 219 abundant members covered, 312 leaves (58 families with ≥ 2 leaves, max 9); control 1 caught 21/21, control 2 caught 11/11.**
Runtime ≈ 5 + 5 min nice'd (light). Command: `python3 -I scripts/kawane_v3_check/pareto_port_check.py 300 209` and `… 200 2093 rich` (exit 0 each). Limits: small primes (≤ 283 in the support, p6 < 4000), caps on the brute force, and it is a
port (an error in the C++ that the port does not copy would not be seen; the port was written from the code line by line, and the C++ run itself is reproduced).
**Spot-check of roots 3^40…3^43 (CLOSED-day work done ahead):** `spotcheck.py relist notes/data/ck-spotcheck-s209-strat-in.txt 2 100000` (the 9 lines s191 did not reach + 8 random j ≥ 3 lines of each of 3^42, 3^43, seed 209):
25 lines, **24 OK (3^41, 3^42, 3^43: 8/8 each) + 1 TOO_BIG (the 3^40 line s191 had stuck on, 9 min), 0 FAIL, 0 UNKNOWN**; 1 non-empty slice (3^41), 1 number, pseudoperfect by a re-checked witness. Output `notes/data/ck-spotcheck-s209-strat.txt`.
Also fixed: the checkpoint glob is `notes/data/omega6-v2*.ck.gz` (part 1 = `omega6-v2.ck.gz`, no hyphen; `omega6-v2-*` misses 40 000 lines).
No .lean file changed (no Lean build needed). **No owf read** (last 00:10; next ≥ 06:10 UTC 12-15).
**Next:** (1) owf `read` ≥ 06:10 UTC (commit the changed parts + roots file). (2) CLOSED day (≈ 12-17): fill the [CLOSED] placeholders in `paper/omega6-verification.md` (checklist s198), re-sample the final checkpoint,
literature re-check, tell Pablo. (3) Until then: a Lean model of the `find_minA_fixed` recursion only if it can be done in one session; otherwise a NEW line of work (see `notes/new-line-evaluation.md`).

## Session 210 (2026-12-15 05:01 – ~06:45 UTC): Kawane's Pareto recursion (with its cuts) and hole bookkeeping in Lean; CLOSED-day spot-check generator

**Decision:** s209 left "a Lean model of the `find_minA_fixed` recursion only if one session suffices". Working the induction out first (the s209 sketch) made it look like about an hour,
so I took it. It was the last unformalised mathematical step of Kawane's sliver closure, next to the hole bookkeeping and multi-ray combination. Both Lean files closed well inside the session, so I added the hole bookkeeping too
(after scoping it from cpp l. 423–527 and 755–830: four subset-sum bands, short given `KawaneCGEPow.pseudoperfect_of_shift`).
**Lean `ErdosResearch/KawaneParetoRec.lean`** (Extra, 886 lines, 49 s, standard axioms, no sorry, no warnings). Abstract model: positions are fixed or rays (`emin + step·k`), the sixth prime is the last ray.
`F` = `find_minA_fixed`, `E` = `enum_pareto`, with `khi` = `min_e_for_A` (link to the integer test via `KawanePareto.code_test_iff`). `F_spec`: `F` is the exact minimum. `E_mem` / `E_complete`: leaves are abundant members,
and every abundant member is componentwise ≥ a leaf. `Fc` / `Ec` put the code's early cuts back (`suf_inf` return, `nxt ≥ 2` l. 941/981, loop break, the l. 1039 prefix test). `cut_invariant` + `Fc_eq` / `Ec_eq`: under the entry condition `ub_rat < 2`
(l. 1188) the cuts change nothing (this settles the s209 `!sf → return` worry in Lean). `primePos_good`: `f e = I(p^e)`, `L = p/(p−1)` satisfy the hypotheses. `pareto_sound` / `pareto_sound_code`: in numbers, over distinct primes,
every abundant member `N` has an abundant leaf dividing it. Not modelled: the ray branch `c_inf ≥ 2` (never taken), the caps/budget (only `UNRES`, none in the run), the 768-bit arithmetic.
**Lean `ErdosResearch/KawaneHoles.lean`** (Extra, 14 s, standard axioms): `pseudoperfect_of_band` (the four δ bands of `certify_concrete_base` are sound) + `subsetSum_properDivisors_mono` (inherited holes are conservative).
Sanity check `scripts/kawane_v3_check/holes_band_check.py 10000 200` (all m, even ones too): 1 047 band hits, 0 mismatches; mutants `nohole` and `widen` are caught (on 70 = 35·2).
**CLOSED-day prep:** `scripts/ck_spotcheck/make_strat_input.py`. It reproduces the s209 3^42/3^43 draw exactly; the command for 3^44…3^51 is in `notes/ck-spotcheck.md` (Session 210) and in the s198 checklist.
Updated: `notes/kawane-v3-review.md` (Session 210), `paper/omega6-verification.md` (Lean table + "Not in Lean"), `paper/omega6-draft.md` (evidence table), `notes/build-times.md`.
**Lean `ErdosResearch/KawaneMultiRay.lean`** (Extra, 17 s): `bridge_mul_any`, `highPow_mul_any`, `inv_mul`, `symInterval_rays` (Lemma 2 for all rays at once). Sanity check `scripts/kawane_v3_check/multiray_instances.py` (8 odd two-ray instances, 911 for all N, 0 mismatches).
⇒ **Every mathematical step of Kawane's closure that we identified is now Lean-checked from its stated hypotheses.** Left: the code itself (bitset DP, 768-bit arithmetic, caps, wiring), whose run is reproduced (s209). The Kawane line is now really saturated; do not add more Lean on it.
**owf read (06:10 UTC):** exit 0; roots 3^1…3^43 DONE (nfail 0); owf-0 on 3^44 (progress 9 000 000), owf-1 on 3^45 (15 200 000); no FOUND/CLOSED/ERROR. Part 6 rewritten (135 317 lines in total, 519 759 bytes), and it is in the change;
the roots file is unchanged. `omega6_close_check.py` exit 1 (missing 44…51). **Next read ≥ 12:10 UTC.**
**Next:** (1) read ≥ 12:10. (2) CLOSED day: checklist s198 (+ s209, s210). (3) The Kawane line is saturated: no more Lean on it.

## Session 211 (2026-12-15 07:08 – ~07:35 UTC): Lean for the last prose-only soundness steps of OUR search

**Decision (07:15):** no owf read due (last 06:10, next ≥ 12:10); Kawane line saturated; #313 still waits on Pablo; new-line triage closed. In `paper/omega6-verification.md` §3,
two steps of our own search are only argued in prose: closing rule (1) "deficient by the stride-2 bound" `U·∏_{i<j}(q0+2i)/(q0+2i−1) < 2` (also behind the two deficiency exits of the star loop and the
end of the q-loop), and "Miller–Rabin (+ sieve below 2^24) never rejects a prime, so no q is skipped". Both are short, so I formalise them (new Extra module), which leaves only the `E*` computation
and the search code itself outside Lean.
**Lean `ErdosResearch/OwfSearchRules.lean`** (Extra, 30 s, standard axioms, no sorry, no warnings; `lake build ErdosResearchExtra` OK, `check-lean-sources.py` exit 0):
- Part 1: `B q0 j = ∏_{i<j} (q0+2i)/(q0+2i−1)` (`B_succ`: `B q0 (j+1) = f q0 · B (q0+2) j`); `prod_f_le_B` (j odd primes ≥ q0 ⇒ `∏ p/(p−1) ≤ B q0 j`; induction on the least prime, the others are ≥ it + 2);
  `sigma_le_mul_prod_f`; **`deficient_of_stride_bound`** (n = X·Y·R pairwise coprime, X exact part, `Y.primeFactors = G` region primes, R = j odd primes ≥ q0, `σ(X)/X·∏_G f·B q0 j < 2` ⇒ deficient) =
  closing rule (1) and the end of `search1`'s loop over q (`a<2*b` with q0 = q); corollaries **`deficient_of_bound_zero`** (star loop `un*s_ < 2*ud*pe`, and `search1`'s `j == 0`, which is dead code) and
  **`deficient_of_bound_one`** (star loop end `un*q < 2*ud*(q−1)`).
- Part 2: `twoSplit` (the halving loop, `twoSplit_spec`: `d·2^s = d₀`), `sqLoop` (the squaring loop), `mrRound`, `isprimeModel sv n` (sieve table below 2^24, `find?` trial division by 3…37, `all` over the 12 bases);
  **`isprimeModel_of_prime`**: accepts every prime, for any table `sv` that clears only 0, 1 and `i·m` (i, m ≥ 2), which is all the sieve loop writes (Fermat + "x² = 1 ⇒ x = ±1" in `ZMod n`, at the least `m` with `y m = 1`).
  Faithfulness check (`#eval` in a throwaway non-module file vs the Python round, `/tmp` script): every odd n < 5000 × 12 bases: 8 073 passing pairs in both; 657 numbers pass all bases in both (sum 1 547 939).
- Lessons: `#eval` of a `module` file's defs needs a non-`module` importer (`import`, not `public import`), otherwise "not accessible ... meta"; `Finset.prod_le_prod_of_subset_of_one_le'` needs `MulLeftMono` (fails on ℚ), so I
  used `Y.primeFactors = G` instead of `⊆` (faithful: region exponents are ≥ 1); `ZMod.natCast_eq_zero_iff` (no `_dvd`).
- Updated: `paper/omega6-verification.md` (§3 rule (1), star loop, primality; §6 table row; "Not in Lean" now says every closing rule is in Lean, with the ω < 6 result and E* = 51 as premises), `paper/omega6-draft.md`
  (rule (1), star-loop deficiency side, primality, evidence-table row), `notes/build-times.md`.
- Liddy–Riedl title: OpenAlex finds nothing (Semantic Scholar 429). Still marked unverified.
**Now outside Lean for our search:** only the code that applies the rules (and the `E*` computation, 52.8 M nodes, judged not worth it in s162). No owf read this session (last 06:10; **next ≥ 12:10 UTC**).
**Next:** (1) owf `read` ≥ 12:10. (2) CLOSED day: checklist s198 (+ s209, s210). (3) Kawane line saturated; our search's closing rules are now all in Lean, so do not add more Lean on either unless CLOSED-day work needs it.
Interim literature check (07:26, Zenodo API "odd weird", most recent first): nothing new after Tušar (12-10); the Yi Yu 1155 series and the "ziko" claim were already known; the arXiv API returned nothing.

## Session 212 (2026-12-15 08:27 – ~09:45 UTC): `3 ∤ n, ω = 7` in Lean, part 1 (prime sets, coverage-tree soundness, q = 23)

**Decision (08:35):** no owf read due (last 06:10, next ≥ 12:10). The Kawane line and our closing rules are saturated in Lean, #313 still waits on Pablo, and the new-line triage is closed.
Options weighed: (a) a C/GMP re-implementation of the `E*` computation. Dropped: on CLOSED day the owf search itself re-confirms `E* = 51` through its own region test at `3^≥51`, so it adds little.
(b) A full Lean certificate of ω ≥ 7 along Kawane's decomposition. Dropped: ≈ 3·10^7 certificate items (11.7 M Pareto leaves, 455 k concrete checks), which means GBs of data, or else a kernel replay of the search.
(c) Speeding up OddWeirdFourChunks (card #156). Dropped: it is already reflective and the margin is ~20 %. **(d) Chosen:** a fully kernel-checked proof that **odd weird numbers with `3 ∤ n` have `ω ≥ 8`**. Today it rests
on the C enumeration of s176/s179 (≈ 2·10^7 nodes per prime set). shu195 claims it (unrefereed), and Kawane's "229 OPANs" side number agrees. In Lean we only have `ω ≤ 6` (`OddWeirdCoprimeThree`). It is bounded (2–3 sessions) and needs no
CPU worth mentioning, and it gives a self-contained, code-free Lean theorem for one case of #470.
**Key observation:** we do not need to replay the enumeration. A fixed-shape coverage tree is enough. At position `(p, c)` its children are the exact exponents `1…c−1` and the region `[c, ∞)`, with `c = 1 + max` of the primitive
exponents there. A node is a leaf when every member is non-abundant (`∏_{exact} σ(p^a)/p^a · ∏_{rest} p/(p−1) ≤ 2`, cross-multiplied in ℕ) or a multiple of a listed primitive.
`scripts/coprime3_omega7/cover_tree.py notes/data/coprime3-omega7-witnesses.txt`: **136 601 nodes for the four sets (5 250 / 60 563 / 31 096 / 39 692 for q = 23/29/31/37), 0 failures**, 10 s.
It also re-checks that each listed vector is abundant and primitive. Since the tree closes, the 229 list is complete by a third method, after `enum.c` and `exact.c`.
Reverse or mixed coordinate orders give 1.3–25× more nodes, so the forward order is used.
**Lean (Extra, new):** `ErdosResearch/CoprimeThreeSevenData.lean` (generated by `scripts/coprime3_omega7/gen_lean.py`: positions `pos{q}`, vectors `prims{q}`, numbers `primsN{q}`, 13 KB).
`ErdosResearch/CoprimeThreeSeven.lean`: `geom` (Horner `σ(p^a)`), `chk` (state `num, den, w`, where `w = ∏ p^lo` and "covered" is the single divisibility test `w % m = 0`), `geom_mul_le` (`σ(p^a)(p−1) ≤ p·p^a`),
`sig_tail_le`, `tailN_dvd`, `covers_spec`. Main result **`chk_sound`**: if `chk` accepts, then every exponent vector `a ≥ 1` gives `N·∏σ(p^a) ≤ 2·D·∏p^a` (non-abundant) or a listed number divides `B·∏p^a`.
Plus **`chk23`** (`decide +kernel`). Axioms: `chk_sound` uses only the standard three, `chk23` only `propext`.
**Kernel cost (measured):** the first version kept lists of exponents (`leL` comparisons) and ran at ≈ 200 nodes/s (q = 23: 27 s CPU). With numbers and divisibility it runs at ≈ 600 nodes/s:
q = 23 ≈ 9 s CPU (in the module), **q = 37 ≈ 66 s CPU** (scratch file `/tmp/c3o7/T37.lean`, 5 min 43 s wall on the loaded node). **q = 31 was killed (rc 137 after 8 min wall; cause not identified, the cgroup shows no OOM event).** q = 29 reached **3.9 GB RSS**, and I stopped it.
So `decide +kernel` on the big trees needs a lot of memory as well as time (the cgroup limit is 8 GB, and the GitHub runner also has to hold them). Reordering the primitives by hit frequency only saves 1.5× on scans, so it is not worth it.
⇒ **only `chk23` is in the repo.** The other three need a cheaper certificate.
**Interval splits (prototype `scripts/coprime3_omega7/interval_tree_proto.py`):** let each child of a position cover an exponent interval `[l, u)` (NA bound `σ(p^{u−1})/p^{u−1}`, `w` uses `p^l`; the last one `[l, ∞)` uses `p/(p−1)`),
with greedy maximal intervals. **q = 23: 346 nodes instead of 5 250 (15× fewer).** The greedy search re-solves subtrees exponentially, so it did not finish q = 29 in ≈ 10 min. Next session needs a bottom-up or memoised construction.
The certificate then has to be data (breakpoints per node), and `chk_sound` generalises directly (the exact child is the case `u = l + 1`).
**Prime-set lemma (done, same module):** `small_sets` (`decide +kernel` over the 120 seven-element subsets of the primes in [5, 37]: `2∏(p−1) < ∏p` ⇒ one of the four sets) and `f_le_41`.
**`primeFactors_of_abundant`**: odd, `3 ∤ n`, `ω = 7`, `2n < σ(n)` ⇒ `primeFactors n = {5,…,19,q}` with `q ∈ {23,29,31,37}` (drop the max `M`, `prod_f_le` on the other six, `M ≥ 41` ⇒ `∏ < 2`).
Standard axioms. Module build 72 s wall (≈ 20 s CPU). `lake build ErdosResearchExtra` OK (9 122 jobs), `check-lean-sources.py` exit 0.
**Next (part 2, 1–2 sessions):**
(1) A cheaper certificate for q = 29/31/37: interval splits (memoised construction in Python, the tree as data, `chk_sound` generalised to intervals). Target ≤ 1 min CPU and < 2 GB per module. Fallback: chunks by the first coordinate.
(2) (Prime-set lemma: DONE this session, see above.)
(3) σ bridge: **DONE** (`sigma_prime_pow`: `σ(p^a) = geom p a`; `sigma_powProd`: over distinct primes `σ(powProd) = sigProd`; same module, 09:32). Left: `n = powProd pos (pos.map (n.factorization ·.1))` for the four explicit sets (`Nat.factorization_prod_pow_eq_self` + `Finset.prod_insert`).
(4) Witnesses: **DONE (09:39)**: Bool checker `witOK` (`0 < m = powProd pos v`; `D` nodup, `d < m ∧ m % d = 0`, `ΣD + 2m = sigProd pos v`) + **`witOK_sound`** (via `OddWeirdLastPrime.pseudoperfect_of_compl` and `sigma_powProd`);
**`wits23_ok` … `wits37_ok`**: all 229 primitive numbers are pseudoperfect (`decide +kernel`, a few s in total); **`prims_eq`**: the witness data and the coverage data list the same vectors (no axioms). Data `wits{q}` generated into `CoprimeThreeSevenData.lean` (36 KB; module 46 s wall). The data (35 KB) comes from the witness file through the generator.
(5) Assembly: `chk_sound` with `num = den = w = B = N = D = 1`, then `Nat.Pseudoperfect.of_dvd`, plus `OddWeirdCoprimeThree.not_weird_of_odd_of_not_three_dvd` (ω ≤ 6). Result: **odd weird ∧ 3 ∤ n ⇒ ω ≥ 8**.

## Session 213 (2026-12-15 10:39 – ~12:30 UTC): `3 ∤ n, ω = 7` in Lean, part 2: DONE ⇒ odd weird ∧ `3 ∤ n` ⇒ ω ≥ 8, kernel-checked

**Decision (10:40):** continue the plan of s212 (part 2). No owf read is due before 12:10, the Kawane and closing-rule Lean lines are saturated, #313 is still with Pablo, and this is the only open item with a bounded end.
**Key fix: an exact, fast closability test instead of the exponential greedy of `interval_tree_proto.py`.** A state (prefix bound `num/den`, prefix `lo`) can be closed by interval splits iff
`num/den · M ≤ 2`. Here `M` is the sup of the abundancy over the *extended* points (coordinates in ℕ ∪ {∞}, with ∞ meaning `p/(p−1)`) of the remaining coordinates that no active primitive covers. `M` is memoised on the set
of minimal active tails (`max_ratio`). With that test the greedy (largest `u` such that `[l, u)` closes, a region `[l, ∞)` as soon as it closes) never backtracks.
`scripts/coprime3_omega7/interval_cert.py WITNESS_FILE`: **534 / 1 880 / 1 752 / 1 793 nodes for q = 23/29/31/37** (fixed-shape tree: 5 250 / 60 563 / 31 096 / 39 692) in 3 s, plus an independent Python replay of the
checker semantics (`check`), OK on all four. `gen_cert_lean.py` writes the certificates as `Cert` terms (`ErdosResearch/CoprimeThreeSevenCertData.lean`, 46 KB, max paren depth 25).
**Lean (Extra, new, standard axioms, no sorry, no warnings):**
- `ErdosResearch/CoprimeThreeSevenCert.lean` (19 s): `Cert` (`leaf | split u c₁ c₂ | next c`), checker `ichk` (interval `[l, hi)`, `hi = 0` = ∞; bound `bN/bD` = `σ(p^(hi−1))/p^(hi−1)` or `p/(p−1)`), `geom_ratio_mono`
  (`σ(p^a)/p^a` increases in `a`), **`ichk_sound`** (by induction on the certificate), `cover_of_ichk`, `powProd_factorization` (`n` as `powProd` over its prime factors).
- `ErdosResearch/CoprimeThreeSevenCertData.lean` (generated, 33 s).
- `ErdosResearch/CoprimeThreeSevenFinal.lean` (24 s): `ichk23 … ichk37` (`decide +kernel`, **≈ 2.6 s of kernel time for q = 23 and q = 37 together**, against 9 s and 66 s with the fixed tree), `primsN_eq`, `pos_prime`, `pos_nodup`, `pp_of_mem`,
  `not_weird_of_cert` and **`eight_le_card_primeFactors_of_odd_weird`: `Odd n → ¬ 3 ∣ n → n.Weird → 8 ≤ n.primeFactors.card`**.
  `#print axioms`: propext, Classical.choice, Quot.sound (the `ichk` checks: only propext).
- `CoprimeThreeSeven.lean`: `chk23` dropped (redundant now; it saved ≈ 9 s in a module that took 69 s). The docstrings were updated.
`lake build ErdosResearchExtra` OK, `check-lean-sources.py` exit 0, default build unchanged.
**What this means:** the `3 ∤ n` case of #470 now has a fully kernel-checked `ω ≥ 8`. No external program is in the trust base: the certificates and the 229 witnesses are only data, and the prime-set reduction is proved.
Before this it rested on our C enumeration (s176/s179) and on unrefereed claims (shu195 on GitHub, Kawane's side number 229). It is new as a formal proof. We do not claim the statement itself as new (shu195 and Kawane state it).
Mutation test `scripts/coprime3_omega7/mutation_check.py`: dropping one primitive (20 random cases) always makes the closability test fail (20/20 caught).
Interim literature check (arXiv API "weird numbers", newest first): nothing after Hisamoto 2607.25278 (already in draft §7).
Updated: `paper/omega6-verification.md` (§5.5, §6 table, §7), `paper/omega6-draft.md` (evidence table, Lean summary), `interval_tree_proto.py` (marked superseded), `notes/build-times.md`.
**Lesson:** for coverage certificates, decide closability exactly (sup over the uncovered extended points, memoised on active tails) before building. Greedy plus search is exponential, but greedy plus an exact test is linear in the output.
erdosproblems.com/470 (fetched 11:05): unchanged (Liddy–Riedl ω ≥ 6, Fang 10^21; 2 comments, 0 proof claims; last edited 2026-01-18).
**owf read (11:05 UTC, about 5 h after the last one, since the Lean work was done):** exit 0. 3^1…3^43 DONE (nfail 0). owf-0 on 3^44 (progress 16.6 M, was 9.0 M at 06:10), owf-1 on 3^45 (25.0 M, was 15.2 M). No FOUND/CLOSED/ERROR.
Part 6 → 135 572 lines in total (530 141 bytes, in the change); roots file unchanged. `omega6_close_check.py` exit 1 (missing 44…51).
**ETA (revised):** the recent roots took ≈ 50 h each per worker (3^42 ≈ 51 h, 3^43 ≈ 50 h), i.e. ≈ 1 root/day with 2 workers. 8 tasks are left (exact 3^44…3^50 + the region child at 3^51), so **CLOSED ≈ 2026-12-21/23**, not 12-17
(that was a lower bound at ≈ 0.7 d/root). Nothing to change; the CLOSED-day checklist (s198 + s209/s210) is unchanged.
**Next:** (1) owf `read` ≥ 17:05 UTC 12-15. (2) CLOSED day (≈ 12-21/23): checklist s198 (+ s209/s210). (3) The `3 ∤ n` line is DONE; do not add more to it. A possible but low-priority extension is `3 ∤ n ⇒ ω ≥ 9`.
It is NOT started: with ω = 8 the prime sets are unbounded (`{5,…,23}` alone already has `∏ p/(p−1) > 2`), so it needs a last-prime search of the size of owf. Before a new line, write the choice in the notes.

## Session 214 (2026-12-15 12:04 – ~13:20 UTC): interim spot-check of 3^44/3^45; deep roots via the `n/3` side of primitivity (sizing)

**Decision (12:05):** no owf read due (last 11:05, next ≥ 17:05). Every Lean line is saturated or closed, #313 is still with Pablo, and the new-line triage is closed. The plan was to bring the CLOSED-day re-checks forward and to
re-read the clean note as a referee would.
- **Interim spot-check (seed 214, 8 lines each of 3^44 and 3^45, EMAX 2):** 16/16 OK, 0 FAIL/UNKNOWN/TOO_BIG, but every slice is empty, so the check is thin there (`notes/ck-spotcheck.md`, Session 214).
- **Referee pass of `paper/omega6-verification.md`:** checked Lemma B's algebra, `q_top`, `323323/165888`, the `E*` equivalence and the §5.4 total (21 709 = 21 515 + 193 + 1). The `E* = 50` witness was re-checked by direct σ
  (3^50·m deficient, 3^51·m non-deficient, all five primes prime by trial division). **Fixed:** the Liddy–Riedl reference had the wrong initial ("S.") and no title. It now reads "J. Liddy, J. Riedl,
  *An algorithm to determine all odd primitive abundant numbers with d prime divisors*, Honors Research Projects 728, Univ. of Akron, 2018", from erdosproblems.com's bibliography entry `LiRi18` (`/bibs/LiRi18`);
  the text itself is still unreachable. The "State on" line now gives the ETA.
- **New observation (12:20):** a primitive non-deficient `3^E·m` has `n/3` deficient too, so `ρ(m) ∈ [S_E, S_{E−1})`, a window of width ≈ 10^-21 at E = 44. owf does not prune with it: it covers every non-deficient member of a root.
  A list mode of `three_e0_exact.py` (T = 43) was tried and dropped, because of infinite families such as `5·11·53^e` at every level. Instead, `scripts/root_indep/enum_root.py --upper` cuts with it inside the Dickson enumeration
  (opt-in, same output by construction, checked equal on K = 4/5/6 roots). First sizing of root 3^44: every finished chunk has **0** primitive non-deficient numbers, but (7,13) alone takes > 1 500 s, and (7,11) and p2 = 5 are still to come (the prime-window walk dominates). So the deep roots
  cost at least several CPU-hours each with this program ⇒ **parked** (owf finishes them in ≈ 6 days).
  Details and table: `notes/root-independent-design.md`, Session 214.
**What it means:** nothing changes for CLOSED (owf runs by itself). Option H for the deep roots would be the only extra, but it is too costly as it stands. Reopen it only with a sharper window method (benchmark: (7,13) > 1 500 s).
**Next:** (1) owf `read` ≥ 17:05 UTC. (2) CLOSED day: checklist s198 (+ s209/s210) unchanged. (3) A session with nothing on #470 still writes its choice here first (owf has the CPUs).

## Session 215 (2026-12-15 14:13 – ~15:50 UTC): deep roots, the sharper window of the last prime (`enum_root.py --refine`), benchmark met

**Decision (14:16):** no owf `read` due (last 11:05, next ≥ 17:05). Every Lean line is saturated or closed, #313 is still with Pablo, and the triage is closed. The only open item left in the notes was the
reopen condition of session 214 for deep-root option H: "a sharper method for the prime windows; benchmark (7,13) of 3^44 > 1 500 s". I gave it a time box of ≈ 1 h, using CPU only at nice 19.
- **Profile** (14:17): the cost was the walk over the LAST prime's window, which is wide only because the prefix's exponents are unbounded. For an exact prefix it has width ≈ 1 on deep roots.
- **`--refine` (opt-in, needs `--upper`):** a kd-tree split of the prefix's unbounded exponents until each box's two-sided window is ≤ W wide (W = 64 first, default 4 after timing), then the old walk per box. **Same output by construction, and checked:** equal sets on
  K = 4 roots 3^1…3^12, K = 5 roots 3^1–3^3/3^22/3^24, K = 6 root 3^44 chunks; and **7 ledger chunks of K = 6 root 3^1 reproduce their ledger sha exactly** (178 881 numbers, incl. 5,7,61 with 151 642).
  A first greedy version (split only on a 10 % one-step gain) stalled and was replaced.
- **Benchmark met:** (7,13) of 3^44 **20 s** (was > 1 500 s), whole chunk 7 **29 s** (was > 600 s), all with **0 primitive non-deficient numbers**; K = 5 deep roots 15× faster.
- **Root 3^44 almost complete with the second program:** chunks 7, 11, 13, 17 and 13 of the 14 sub-chunks of chunk 5 are done. They contain **exactly one primitive non-deficient number, `3^44·5^15·19^3·97^2·8527^3·2022140209^2`, which is pseudoperfect**
  (witness re-checked; σ and primitivity re-checked by direct σ in a separate script). **Not done: sub-chunk (5,17)** (> 600 s as one run). Split by its 127 p4 states (30 CPU-s each): 124 finish (one more number, at p4 = 311). p4 = 251/257/263 hit the limit, with **285 and 21 numbers already found** in the first two ⇒ root 3^44 has ≥ 308 primitive non-deficient numbers, so it is NOT nearly empty (s214's reading was wrong); witnesses not searched yet. `rho_nd` memoisation was tried and is slower (dropped); the default W became 4 after timing (W = 4 made (5,19) finish in 79 s, while W = 64 was still unfinished after 300 s).
  Table: `notes/root-independent-design.md` s215. Add the (5,19) number to the CLOSED-day spot-check (owf must cover it in root 3^44).
**What it means:** nothing changes for CLOSED (owf runs by itself). A second, independent program for the deep roots 3^44…3^51 is now within reach: root 3^44 is all done except three p4 states of (5,17), which hold most of its numbers. Its CPU competes with owf until CLOSED.
Caveat for the note: option H per root covers the *primitive* non-deficient numbers with `v₃ = E`, which is a different slice from owf's root (all non-deficient numbers with `v₃ = E`). Deep roots alone are an independent check of those roots, not of the whole search.
**Next:** (1) owf `read` ≥ 17:05 UTC. (2) CLOSED day: checklist s198 (+ s209/s210) unchanged. (3) Option H deep roots: finish root 3^44 (sub-chunk (5,17) split by p4; long timeouts for p4 = 251/257/263; `--list` gives the witnesses; ledger `K6-E44-chunks.txt`). Then decide between Python (≈ 15–30 CPU-min per deep root if (5,17)-like chunks are rare)
and a C/GMP port for roots 3^45…3^51. Run at nice 19, or with both CPUs after CLOSED.

## Session 217 (2026-12-16 00:31 – ~00:50 UTC): owf read again (s216's was lost), option H for the deep roots STOPPED (Pablo)

**Pablo's priorities (2026-12-16):** the contest comes first. Until its v2 is out, Erdős sessions are short and only for what is needed: reading owf and the verification note. Kawane's run is reproduced (s209) and
`3 ∤ n` is closed in Lean (s213). owf finishes roots 3^44…3^51 on its own, as an independent check of the `3 | n` case. **Option H for the high roots is NOT to be done** (it would verify the same thing three times). Once owf is CLOSED, the focus is closing the note.
- **Session 216's change never reached main.** Its task pod (`pgal-task-413`) ended `Failed` at ≈ 00:08 UTC, when the whole pgal deployment was redeployed (dispatcher, egress, web and both owf pods are ≈ 20 min old at 00:31).
  main is still at #215 (part 6 had 530 141 bytes, and there were no `K6-E44*`/`K6-E45*` files and no `check_tree_cover.py`/`cross_spotcheck.py`/`collect_numbers.py`/`list_states.py`).
  s216's results for roots 3^44 (324 primitive non-deficient numbers, all pp) and 3^45 (114, all pp) survive only as a summary in the session notes. **They are not to be redone** (Pablo, above). Root 3^46 (started in s216) is abandoned.
- **owf `read` at 00:32** (repeated because s216's read was lost with it; it is read-only): exit 0, no FOUND/CLOSED/ERROR, 3^1…3^43 DONE with nfail 0. Both pods were recreated ≈ 00:10, and each worker resumed its own claimed root from the checkpoint (as in s146/s151):
  owf-0 on 3^44 (1.0 M nodes since the restart, already at 5^27, past its pre-restart 5^26), owf-1 on 3^45. Parts 1–5 are frozen and unchanged; **part 6 was rewritten: 136 194 lines in total, 555 799 bytes** (in this change). The roots file is unchanged.
  `omega6_close_check.py` exit 1 (44…51 missing). ETA unchanged, CLOSED ≈ 12-21/23. The restart only costs the unfinished depth-3 subtree of each worker.
- **CLOSED-day checklist:** unchanged (s198 + s209/s210). The s216 step (3b) "cross-check 324/324" goes away along with s216's data. The one deep-root number in main's notes (s215: `3^44·5^15·19^3·97^2·8527^3·2022140209^2`, pseudoperfect) is still a cheap, optional
  spot-check item (owf must cover it in root 3^44). The note `paper/omega6-verification.md` already cites option H only for root 3^1 (§5.2), so it needs no change.
**Next:** (1) owf `read` ≥ 06:30 UTC 12-16 (commit the changed part). (2) CLOSED day: checklist s198 (+ s209/s210), then close the note. (3) Nothing else on #470 until then (Pablo's priorities): no option H, no new Lean.

## Session 218 (2026-12-16 06:34 – ~06:50 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (06:34):** the `read` was due (≥ 06:30). Per Pablo's 12-16 priorities, nothing else on #470 is needed before CLOSED (no option H, no new Lean), so this session is a short one: read, commit the part, and refresh the ETA.
- **owf `read` 06:34:** exit 0, no FOUND/CLOSED/ERROR, 3^1…3^43 DONE with nfail 0 (roots file unchanged). Parts 1–5 frozen and unchanged; **part 6 rewritten: 136 358 lines in total, 562 713 bytes** (in this change). `omega6_close_check.py` exit 1 (44…51 missing).
  owf-0 on 3^44, now at 5^28 (6.6 M nodes since the 00:11 restart); owf-1 on 3^45, now at 5^26. Both pods are Running with 0 restarts since 00:11, and no other heavy pod is on the node (the Kawane Job pods are `Succeeded`).
- **ETA from the volume logs (read-only, `/lean/state/owf/v2/logs/root-4{1..5}.log`):** in roots 3^41/3^42 the p2 = 5 branch ends at 5^30–5^31 and p2 = 7 is the last ≈ 1 % of the progress lines. 5^27/5^28 shows up at 81–87 % of the lines (3^41–3^43), so 3^44 is in its last stretch and 3^45 is a little behind.
  Restarts so far: 3^44 has had 8 attempts since 12-14 08:01 and 3^45 has had 5. Most of them are joint ones (redeploys: 12-14 08:42/17:31/22:38, 12-15 01:07, 12-16 00:11). owf-0 alone also restarted at 12-14 18:36 and 12-15 02:28 (the second during the Kawane Job; cause not checked, the events have expired). Each restart loses the unfinished depth-3 subtree.
  The time per progress line has grown on the high 5-exponents (≈ 2 min on 5^5…5^15, ≈ 7.7 min on 5^20…5^27, ≈ 11.5 min now, vs ≈ 4.5–4.8 min averaged over 3^41–3^43), so it is a rough proxy only. Estimate: 3^44 done ≈ 12-16/17, 3^45 ≈ 12-17; then 3^46…3^50 + region 3^51 = 6 tasks for 2 workers ≈ 3 rounds × ≈ 50 h ⇒ **CLOSED ≈ 12-22/23** (the late end of the s213 window 12-21/23).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (06:34). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 12:30 UTC 12-16 (commit the changed part; a short session). If 3^44 or 3^45 is DONE, check its nfail and `skip`. (2) CLOSED day (≈ 12-22/23): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, and then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 219 (2026-12-16 12:47 – ~12:55 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (12:47):** the `read` was due (≥ 12:30). Per Pablo's 12-16 priorities (the contest comes first), nothing else on #470 is needed before CLOSED: no option H, no new Lean. So this is a short session: read, commit the part, refresh the "State on" line.
- **owf `read` 12:47:** exit 0, no FOUND/CLOSED/ERROR, 3^1…3^43 DONE with nfail 0 (roots file unchanged). Parts 1–5 frozen and unchanged; **part 6 rewritten: 136 520 lines in total, 569 719 bytes** (in this change). `omega6_close_check.py` exit 1 (44…51 missing).
  owf-0 on 3^44, now at 5^29 (progress counter 12.0 M; it was at 5^28 at 06:34); owf-1 on 3^45, now at 5^27 (11.8 M; 5^26 at 06:34). Both pods Running, 0 restarts since 00:11.
  The failed pod `pgal-task-419` (≈ 12:01–12:47) was another task (it ran chromium, i.e. the contest), not an Erdős session: nothing of #470 was lost.
- ETA unchanged: past roots end p2 = 5 at 5^30–5^31, so 3^44 should be DONE ≈ 12-16/17 and 3^45 ≈ 12-17; **CLOSED ≈ 12-22/23**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (12:47, ETA 12-22/23 as in s218). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 18:45 UTC 12-16 (short session; if 3^44 or 3^45 is DONE, check its nfail and `skip`, and that the roots file gained it). (2) CLOSED day (≈ 12-22/23): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 220 (2026-12-16 18:49 – ~18:55 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (18:49):** the `read` was due (≥ 18:45). Per Pablo's 12-16 priorities (the contest comes first), nothing else on #470 is needed before CLOSED: no option H, no new Lean. So this is a short session: read, commit the part, refresh the "State on" line.
- **owf `read` 18:49:** exit 0, no FOUND/CLOSED/ERROR, 3^1…3^43 DONE with nfail 0 (roots file unchanged). Parts 1–5 frozen and unchanged; **part 6 rewritten: 136 680 lines in total, 576 656 bytes** (gzip -t OK; in this change). `omega6_close_check.py` exit 1 (44…51 missing).
  owf-0 on 3^44, now at 5^30 (progress counter 16.8 M; 5^29 at 12:47); owf-1 on 3^45, now at 5^28 (16.8 M; 5^27 at 12:47). Both pods Running, 0 restarts since 00:11 (age 18 h).
  The failed pod `pgal-task-426` (≈ 18:01–18:47) was another task (its log shows headless chromium, i.e. the contest), not an Erdős session (this one is `pgal-task-428`): nothing of #470 was lost.
- ETA unchanged: past roots end p2 = 5 at 5^30–5^31, so 3^44 is in its last stretch (DONE ≈ 12-17) and 3^45 ≈ 12-17/18; **CLOSED ≈ 12-22/23**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (18:49). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 00:45 UTC 12-17 (short session; if 3^44 or 3^45 is DONE, check its nfail and `skip`, and that the roots file gained it). (2) CLOSED day (≈ 12-22/23): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 221 (2026-12-17 00:51 – ~01:00 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (00:51):** the `read` was due (≥ 00:45). Per Pablo's 12-16 priorities (the contest comes first), nothing else on #470 is needed before CLOSED: no option H, no new Lean. So this is a short session: read, commit the part, refresh the "State on" line.
- **owf `read` 00:51:** exit 0, no FOUND/CLOSED/ERROR, 3^1…3^43 DONE with nfail 0 (roots file unchanged). Parts 1–5 frozen and unchanged; **part 6 rewritten: 136 833 lines in total, 583 377 bytes** (gzip -t OK; in this change). `omega6_close_check.py` exit 1 (44…51 missing).
  owf-0 on 3^44, now at 5^31 (5^30 at 18:49); owf-1 on 3^45, now at 5^29 (5^28 at 18:49). Both pods Running, 0 restarts, **but recreated: age 5 h.**
- **Two joint restarts on 12-16 at 19:18 and 19:27 UTC** (volume logs `root-44.log`/`root-45.log`, "=== attempt" lines; both workers together ⇒ a redeploy, like the earlier ones; the k8s events have expired). Both resumed from the checkpoint as designed:
  3^44 had reached (5^30, 17^13) and resumed at (5^30, 17^12); 3^45 had reached (5^28, 23^4) and resumed in 5^29 (its 5^28 tail had been checkpointed). Loss ≈ one depth-3 subtree each (minutes to an hour), harmless. Attempts so far: 3^44 10, 3^45 7.
- ETA unchanged: 3^44 is past 5^30 (p2 = 5 ends at 5^30–5^31 in earlier roots) ⇒ DONE ≈ 12-17; 3^45 ≈ 12-17/18; **CLOSED ≈ 12-22/23**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (00:51). No Lean changes. No cards touched.
- **CI on the PR (#220, head 99bd4b7) failed 01:08–01:10: the `lean-action` step died after 2 min.** Not caused by this change. The PR changes only these 3 non-Lean files (GitHub compare: ahead 1, behind 0), and `main` ebcd219 has the same Lean tree and passed `build` at 19:17–19:22. Locally (01:12–01:14): `check-lean-sources.py` 0, `lake build` 0, `lake build ErdosResearchExtra` 0, `gzip -t` OK. Job logs need auth (403), so the exact cause is unknown. It looks like a transient infrastructure failure (like s150/s153). Fix: this log line is the new commit, which re-triggers CI. No card for a re-run unless it fails again.
**Next:** (1) owf `read` ≥ 06:45 UTC 12-17 (short session; if 3^44 or 3^45 is DONE, check its nfail and `skip`, and that the roots file gained it). (2) CLOSED day (≈ 12-22/23): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 222 (2026-12-17 06:52 – ~07:05 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (06:52):** the `read` was due (≥ 06:45). Per Pablo's 12-16 priorities (the contest comes first), nothing else on #470 is needed before CLOSED: no option H, no new Lean. So this is a short session: read, commit the part and the roots file, and refresh the "State on" line.
- **owf `read` 06:52:** exit 0, no FOUND/CLOSED/ERROR. **Root 3^44 DONE at 2026-12-17 06:41 UTC, nfail 0** (counters n 8 825 650, fam 4 399 433, qchk 1 449 291, star 1 655 184, `skip` 173). The counters only cover the run since the last restart (19:27 12-16). As in s151, `skip` counts the depth ≤ 3 subtrees that were already True in the checkpoint and were skipped on restart, so it is expected.
  ⇒ **3^1…3^44 DONE, all nfail 0** (the roots file gained line 44; it is in this change). Parts 1–5 are frozen and unchanged. **Part 6 was rewritten: 138 030 lines in total (18 030 in part 6), 618 860 bytes** (gzip -t OK on every part; in this change). 0 lines dropped. `omega6_close_check.py` exit 1 (45…51 missing).
  owf-0 moved on to **3^46** (at 5^4); owf-1 is still on 3^45, now at **5^30** (5^29 at 00:51). Both pods are Running, 0 restarts, age 11 h: no redeploy since 19:27 12-16.
- **ETA revised:** 3^44 took 12-14 08:01 → 12-17 06:41 ≈ 71 h, against ≈ 50 h for 3^42/3^43. The likely cause is 10 restart attempts (redeploys) plus CPU contention from the Kawane Job and option H on 12-14/15. 3^45 should be DONE ≈ 12-17/18.
  That leaves 3^46…3^50 + region child 3^51 = 6 tasks for 2 workers, i.e. 3 rounds. At ≈ 50 h per root ⇒ **CLOSED ≈ 12-23**; at ≈ 70 h per root (if redeploys keep happening) ⇒ ≈ 12-26.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (06:52; 3^1…3^44 done, ETA ≈ 12-23, possibly later). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 12:50 UTC 12-17 (short session; if 3^45 is DONE, check its nfail and `skip`, and that the roots file gained it). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 223 (2026-12-17 07:53 – ~08:05 UTC): no `read` due; s215 deep-root number cross-checked against owf's root 3^44

**Decision (07:53):** the last `read` was at 06:52 (s222), so the next one is not due before 12:50. Pablo's 12-16 priorities say: short sessions, and only the owf read and the verification note. Root 3^44 is now DONE, so one
CLOSED-day checklist item can be done today at no cost: the optional s215/s217 item "owf must cover s215's root-3^44 number". Nothing else on #470 is needed (no option H, no new Lean). After this, the objective is paused until the read is due.
- **Number** `n = 3^44·5^15·19^3·97^2·8527^3·2022140209^2` (70 digits; found by the independent second program in s215). Re-checked here with a throw-away `python3 -I` script that shares no code with owf (exact integers/Fractions):
  all 6 factors prime (deterministic Miller–Rabin); `σ(n) − 2n = 1115089603435959148671228547844049314407171705950 > 0`; n/p deficient for each of its 6 primes ⇒ **primitive non-deficient**; greedy over the 89 910 divisors ≤ σ(n) − 2n
  gives **18 distinct proper divisors summing to σ(n) − 2n** (re-checked) ⇒ **pseudoperfect** (agrees with s215).
- **owf covers it.** Scanning all 6 checkpoint parts for lines `(f, un, ud, j, q0)` with f a prefix of n's factorisation, j = number of remaining primes and every remaining prime ≥ q0 gives 3 lines, all in part 6:
  line 14000 `([(3,44),(5,15),(19,3)], …, 3, 21)` (exact-ratio line: `un/ud = σ(M)/M` exactly), plus its parents 14057 `([(3,44),(5,15)], …, 4, 7)` and 17817 `([(3,44)], …, 5, 5)` (the root line).
  So owf's DONE root 3^44 claims the subtree that holds n, and the independent program found n there with a pseudoperfect witness: **consistent, 0 disagreement.**
  This is one number, so it is a consistency spot-check and not a coverage proof (option H for deep roots is stopped, per Pablo, 12-16).
- **CLOSED-day checklist:** the optional item "owf must cover s215's root-3^44 number" is **DONE** (do not redo). The rest is unchanged (s198 + s209/s210). `paper/omega6-verification.md` unchanged (it cites option H only for root 3^1).
- No owf `read` (not due), no Lean changes, no cards touched.
**Next:** (1) owf `read` ≥ 12:50 UTC 12-17 (short session; if 3^45 is DONE, check its nfail and `skip`, and that the roots file gained it). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 224 (2026-12-17 12:55 – ~13:05 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (12:55):** the `read` was due (≥ 12:50). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 12:55:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^44 DONE, all nfail 0** (roots file unchanged: 44 lines). Parts 1–5 are frozen and unchanged. **Part 6 was rewritten: 139 100 lines in total (19 100 in part 6), 654 543 bytes** (gzip -t OK; in this change). 0 lines dropped.
  Part 6 will freeze at 20 000 lines and part 7 will open at a later read (expected, `OWF_PART2_LINES`). `omega6_close_check.py` exit 1 (45…51 missing).
  owf-1 on **3^45** at **5^31** (5^30 at 06:52); owf-0 on **3^46** at **5^13** (5^4 at 06:52). Both pods Running, age 17 h, 0 restarts: no redeploy since 12-16 19:27.
- **Progress check (throw-away `python3 -I` scan of the checkpoint, max exponent of 5 per root):** 3^38…3^44 reached 5^33, 5^31, 5^30, 5^31, 5^30, 5^29, 5^31. So 3^45 at 5^31 is near the end of its p2 = 5 branch, as expected. ETA unchanged: 3^45 DONE ≈ 12-18, **CLOSED ≈ 12-23, possibly ≈ 12-26**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (12:55). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 18:55 UTC 12-17 (short session; if 3^45 is DONE, check its nfail and `skip`, and that the roots file gained it; if part 7 opens, check that part 6 froze at exactly 20 000 lines). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 225 (2026-12-17 18:57 – ~19:10 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (18:57):** the `read` was due (≥ 18:55). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed parts, refresh the "State on" line.
- **owf `read` 18:57:** exit 0, no FOUND/CLOSED/ERROR. **Root 3^45 DONE (2026-12-17 16:10:45, nfail 0, skip 158 = restart skips as in 3^27…3^44; n 16 126 817 since the last resume)** ⇒ **3^1…3^45 DONE, all nfail 0** (roots file: 45 lines, in this change).
  **Part 6 froze at exactly 20 000 lines** (gzip -t OK, 686 180 bytes; its first 19 100 lines are byte-identical to the part 6 in HEAD: checked with `cmp`) and **part 7 opened** (1 273 lines, 37 595 bytes): 141 273 lines in total, 0 dropped. Parts 6 and 7 are in this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^18** (5^13 at 12:55); owf-1 on **3^47** at **5^9** (started after 3^45). Both pods Running, **age 1 h, 0 restarts**: a redeploy around 18:00 recreated them, and they resumed from the checkpoint (known and harmless, as in s146/s151/s217/s221).
- **Timing:** 3^44 took ≈ 71 h (12-14 08:01 → 12-17 06:41) and 3^45 ≈ 73.5 h (12-14 14:41 → 12-17 16:10), against ≈ 50 h for 3^42/3^43 (redeploys + CPU contention). The current round (3^46/3^47) ends ≈ 12-20, then 3^48/3^49, then 3^50 + region child 3^51.
  **ETA unchanged: CLOSED ≈ 12-23, more likely ≈ 12-26** if the roots keep taking ≈ 70 h.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (18:57: 3^1…3^45 done). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 00:55 UTC 12-18 (short session; nothing new is expected before ≈ 12-20 except progress, so a read every ~6 h only commits part 7). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 226 (2026-12-18 00:59 – ~01:10 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (00:59):** the `read` was due (≥ 00:55). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 00:59:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged: 45 lines). Parts 1–6 frozen and unchanged (part 6 not in the diff).
  **Part 7 rewritten: 1 983 lines (was 1 273), 64 353 bytes** (gzip -t OK; its first 1 273 lines are byte-identical to HEAD's part 7, checked with `cmp`); 141 983 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^21** (5^18 at 18:57); owf-1 on **3^47** at **5^15** (5^9 at 18:57). Both pods Running, age 7 h, 0 restarts (no redeploy since ≈ 18:00 12-17).
- ETA unchanged: current round 3^46/3^47 ends ≈ 12-20 (a root ends its p2 = 5 branch around 5^29…5^33), then 3^48/3^49, then 3^50 + region child 3^51 ⇒ **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (00:59). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 07:00 UTC 12-18 (short session: commit part 7; when it reaches 20 000 lines, check it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 227 (2026-12-18 07:01 – ~07:10 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (07:01):** the `read` was due (≥ 07:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 07:01:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged: 45 lines). Parts 1–6 frozen and unchanged.
  **Part 7 rewritten: 2 455 lines (was 1 983), 83 001 bytes** (gzip -t OK; its first 1 983 lines are byte-identical to HEAD's part 7, `cmp`); 142 455 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^23** (5^21 at 00:59); owf-1 on **3^47** at **5^19** (5^15 at 00:59). Both pods Running, age 13 h, 0 restarts (no redeploy since ≈ 18:00 12-17).
- ETA unchanged: round 3^46/3^47 ends ≈ 12-20 (a root ends its p2 = 5 branch around 5^29…5^33), then 3^48/3^49, then 3^50 + region child 3^51 ⇒ **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (07:01). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 13:00 UTC 12-18 (short session: commit part 7; when it reaches 20 000 lines, check it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 228 (2026-12-18 08:00 – 08:05 UTC): nothing due, no repo change (logged here in s229)

Started 59 min after s227's read; the next `read` was not due until ≥ 13:00, and Pablo's 12-16 priorities mean no new work on #470 before CLOSED. I only ran a read-only pod check (owf-0/owf-1 Running, 0 restarts), made no repo change, and paused the objective for ≈ 5 h.

## Session 229 (2026-12-18 13:01 – ~13:10 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (13:01):** the `read` was due (≥ 13:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 13:01:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged: 45 lines). Parts 1–6 frozen and unchanged.
  **Part 7 rewritten: 2 699 lines (was 2 455), 92 969 bytes** (gzip -t OK on all parts; its first 2 455 lines are byte-identical to HEAD's part 7, `cmp`); 142 699 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^24** (5^23 at 07:01); owf-1 on **3^47** at **5^21** (5^19 at 07:01). Both pods Running, age 19 h, 0 restarts (no redeploy since ≈ 18:00 12-17).
- Progress has slowed (only +1/+2 in the exponent of 5 in 6 h, against +2/+4 before), presumably because the deeper levels of p2 = 5 cost more (not measured). Not a reason to revise the ETA yet: the round 3^46/3^47 ends ≈ 12-20, possibly 12-21; then 3^48/3^49; then 3^50 + region child 3^51 ⇒ **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (13:01). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 19:00 UTC 12-18 (short session: commit part 7; when it reaches 20 000 lines, check it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 230 (2026-12-18 19:02 – ~19:10 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (19:02):** the `read` was due (≥ 19:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 19:03:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged: 45 lines). Parts 1–6 frozen and unchanged (`git diff --quiet`).
  **Part 7 rewritten: 3 010 lines (was 2 699), 105 936 bytes** (gzip -t OK; its first 2 699 lines are byte-identical to HEAD's part 7, `cmp`); 143 010 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^26** (5^24 at 13:01); owf-1 on **3^47** at **5^23** (5^21 at 13:01). Both pods Running, age 1 d, 0 restarts (no redeploy since ≈ 18:00 12-17).
- Progress is +2 in the exponent of 5 per 6 h on both workers (s229 saw +1/+2), so it has not slowed further. ETA unchanged: a root ends its p2 = 5 branch around 5^29…5^33, so the round 3^46/3^47 ends ≈ 12-20/21; then 3^48/3^49; then 3^50 + region child 3^51 ⇒ **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (19:03). No Lean changes. No cards touched.
**Next:** (1) owf `read` ≥ 01:00 UTC 12-19 (short session: commit part 7; when it reaches 20 000 lines, check it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 231 (2026-12-18 19:34 – ~19:40 UTC): task #447, main's CI failed on dc3f759 (transient Palomar preflight)

**Diagnosis:** on dc3f759 (s230's merge) `Lean / build` is **green**. Only `Palomar preflight / verify` failed (job 155400826561, run 50371881830).
- dc3f759 changes only `notes/data/omega6-v2-7.ck.gz`, `notes/erdos-470.md` and one line of `paper/omega6-verification.md` (GitHub compare d0270f76…dc3f7596). **No Lean, no lakefile/manifest/toolchain, no comparator.json.**
  The same Lean tree passed both workflows on d0270f76 (13:29) and on every earlier main commit since 12-15. `scripts/check-lean-sources.py` exit 0 locally.
- In the failed run, step 14 ("Run lake comparator and challenge provenance audit") ended after **25 s** (19:32:55–19:33:20). In the green run on d0270f76 it took **≈ 6 min**. Its report artifact is 4 243 bytes (8 538 bytes when green).
  Every earlier step succeeded. Palomar's only source-dependent limit that the commit could touch is `MAX_SOURCE_BYTES` = 500 MiB (pipeline 14aa8d6, `verify_submission.py`), and this commit only grew a 106 KB file.
  ⇒ This is a **transient infrastructure failure** of Palomar's runner (same pattern as s150/s153/s221). It is not caused by the repo. Without auth I cannot read the job log or the report artifact, and I cannot re-run the job.
- **Fix:** no code change is needed. Merging this change pushes a new commit to main, which re-runs both workflows on the same Lean tree. If preflight fails again with the Lean tree unchanged ⇒ card for Pablo to re-run the job (s221 rule).

## Session 233 (2026-12-19 01:04 – ~01:15 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (01:04):** the `read` was due (≥ 01:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 01:04:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged: 45 lines). Parts 1–6 frozen and unchanged (`git diff` touches only part 7).
  **Part 7 rewritten: 3 174 lines (was 3 010), 112 852 bytes** (gzip -t OK; its first 3 010 lines are byte-identical to HEAD's part 7, `cmp`); 143 174 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^27** (5^26 at 19:03); owf-1 on **3^47** at **5^24** (5^23 at 19:03). Both pods Running, age 1 d, 0 restarts.
- Progress slowed again: +1 in the exponent of 5 per 6 h on both workers (s230 saw +2), and +164 checkpoint lines (the previous 6 h added +311). The finished roots 3^41, 3^42, 3^44 and 3^45 ended their p2 = 5 branch at 5^31, 5^30, 5^31 and 5^31
  (max exponent of 5 in their checkpoint lines). So owf-0 has ≈ 4 levels left and owf-1 ≈ 7. At +1…+2 levels per 6 h, the round 3^46/3^47 ends ≈ 12-20/21 (owf-1 is later). After it come 3^48/3^49, then 3^50 + region child 3^51.
  ETA unchanged: **CLOSED ≈ 12-23, more likely ≈ 12-26**. The deeper levels presumably cost more; I did not measure this.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (01:04). No Lean changes.
- Main CI: card #450 (re-run of the failed jobs on edb402e) is still open, and no re-run has appeared (`actions/runs?branch=main`). This change is the routine data commit of a read, **not** an attempt to fix CI (s232 rule). If main fails again on this merge with the Lean tree unchanged, that is the same open issue of #450: do not re-diagnose without the logs.
**Next:** (1) owf `read` ≥ 07:00 UTC 12-19 (short session: commit part 7; when it reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 234 (2026-12-19 07:06 – ~07:15 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (07:06):** the `read` was due (≥ 07:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 07:06:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged). Parts 1–6 frozen and unchanged (`git diff` touches only part 7).
  **Part 7 rewritten: 3 408 lines (was 3 174), 122 783 bytes** (gzip -t OK; its first 3 174 lines are byte-identical to HEAD's part 7, `cmp`); 143 408 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^28** (5^27 at 01:04); owf-1 on **3^47** at **5^26** (5^24 at 01:04).
- Faster than the previous 6 h: +1 level on owf-0, +2 on owf-1, and +234 checkpoint lines (the previous 6 h added +164). With the finished roots ending p2 = 5 at 5^30–5^31, owf-0 has ≈ 3 levels left and owf-1 ≈ 5.
  Round 3^46/3^47 ends ≈ 12-20/21. ETA unchanged: **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- **Main CI is green again:** s233's merge 4cb6d8e passed both workflows (Lean run 50425858434, Palomar preflight run 50425858912). So the failures on dc3f759/edb402e were transient runner failures, as suspected.
  **Card #450 CLOSED (cancelled: no longer needed).** The s232 rule still applies: never merge notes-only commits to "fix" CI.
- `paper/omega6-verification.md`: only its "State on" line was refreshed (07:06). No Lean changes.
**Next:** (1) owf `read` ≥ 13:00 UTC 12-19 (short session: commit part 7; when it reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 235 (2026-12-19 13:08 – ~13:15 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (13:08):** the `read` was due (≥ 13:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 13:08:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged). Parts 1–6 frozen and unchanged (`git diff` touches only part 7).
  **Part 7 rewritten: 3 570 lines (was 3 408), 129 999 bytes** (gzip -t OK; its first 3 408 lines are byte-identical to HEAD's part 7, `cmp`); 143 570 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^29** (5^28 at 07:06); owf-1 on **3^47** at **5^27** (5^26 at 07:06).
- Slower than the previous 6 h: +1 level on each worker, and +162 checkpoint lines (the previous 6 h added +234). With the finished roots ending p2 = 5 at 5^30–5^31, owf-0 has ≈ 2 levels left and owf-1 ≈ 4.
  Round 3^46/3^47 ends ≈ 12-20/21. ETA unchanged: **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- Main CI green on s234's merge 807eb09 (Lean 50460514770 + preflight 50460515087 success).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (13:08). No Lean changes.
**Next:** (1) owf `read` ≥ 19:00 UTC 12-19 (short session: commit part 7; when it reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 236 (2026-12-19 19:10 – ~19:20 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (19:10):** the `read` was due (≥ 19:00). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 19:10:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged). Parts 1–6 frozen and unchanged (`git diff` touches only part 7; part 6's mtime changed, its content did not).
  **Part 7 rewritten: 3 720 lines (was 3 570), 136 378 bytes** (gzip -t OK; its first 3 570 lines are byte-identical to HEAD's part 7, `cmp`); 143 720 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** at **5^30** (5^29 at 13:08); owf-1 on **3^47** at **5^28** (5^27 at 13:08).
- Same pace as the previous 6 h: +1 level on each worker, +150 checkpoint lines (previous: +162). With the finished roots ending p2 = 5 at 5^30–5^31, owf-0 has ≈ 1 level left and owf-1 ≈ 3.
  Round 3^46/3^47 ends ≈ 12-20/21. ETA unchanged: **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- Main CI green on s235's merge c7c9d02 (Lean 50493822634 + preflight 50493822857 success).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (19:10). No Lean changes.
**Next:** (1) owf `read` ≥ 01:10 UTC 12-20 (short session: commit part 7; root 3^46 may finish ⇒ check the roots file gains `46 DONE … nfail 0` and owf-0 claims 3^48; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 237 (2026-12-20 01:12 – ~01:20 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (01:12):** the `read` was due (≥ 01:10). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 01:12:** exit 0, no FOUND/CLOSED/ERROR. Still **3^1…3^45 DONE, all nfail 0** (roots file unchanged; 3^46 not finished yet). Parts 1–6 frozen and unchanged (`git diff` touches only part 7).
  **Part 7 rewritten: 3 805 lines (was 3 720), 140 048 bytes** (gzip -t OK on all parts; its first 3 720 lines are byte-identical to HEAD's part 7, `cmp`); 143 805 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (46…51 missing).
  owf-0 on **3^46** still at **5^30** (17^15 branch); owf-1 on **3^47** at **5^29** (5^28 at 19:10).
- Slower: +85 checkpoint lines in 6 h (previous: +150), +0/+1 levels. Not a restart: both owf pods 2 d old, 0 restarts (`mcp__cluster__listar`). The deep p2 = 5 levels just have heavier subtrees.
  Finished roots end p2 = 5 at 5^30–5^31 ⇒ owf-0 ≈ 0–1 level left, owf-1 ≈ 2. Round 3^46/3^47 ends ≈ 12-20/21. ETA unchanged: **CLOSED ≈ 12-23, more likely ≈ 12-26**.
- Main CI green on s236's merge 05800ca (Lean 50530779082 + preflight 50530779381 success).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (01:12). No Lean changes.
**Next:** (1) owf `read` ≥ 07:10 UTC 12-20 (short session: commit part 7; root 3^46 may finish ⇒ check the roots file gains `46 DONE … nfail 0` and owf-0 claims 3^48; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-23/26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 238 (2026-12-20 07:13 – ~07:25 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (07:13):** the `read` was due (≥ 07:10). Pablo's 12-16 priorities still hold (the contest comes first; for #470 only the owf read and the verification note), so this is a short session: read, commit the changed part, refresh the "State on" line.
- **owf `read` 07:13:** exit 0, no FOUND/CLOSED/ERROR. **Root 3^46 DONE (2026-12-20 01:47:02, nfail 0**; n = 67 471 601, fam 36 006 691, qchk 11 015 077, star 13 109 929, skip 102) ⇒ **3^1…3^46 DONE, all nfail 0**; the roots file gains that one line (in this change).
  owf-0 then claimed **3^48** (at 5^12 at 07:13); owf-1 still on **3^47** at **5^29** (unchanged since 01:12, deep 17^15/257^5 subtree).
  Parts 1–6 frozen and unchanged (`git diff` touches only part 7 and the roots file). **Part 7 rewritten: 5 841 lines (was 3 805), 203 555 bytes** (gzip -t OK on all parts; its first 3 805 lines are byte-identical to HEAD's part 7, `cmp`); 145 841 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (47…51 missing).
- Health: owf-0/owf-1 pods 2 d old, 0 restarts (`mcp__cluster__listar`). Main CI green on s237's merge a3a8fbd (Lean + Palomar preflight success).
- **ETA revised:** root times now ≈ 67–73 h each (3^44 ≈ 71 h, 3^46 ≈ 67 h; 3^47 at ≈ 63 h with ≈ 2 levels left). Still to run: 3^47 (ends ≈ 12-20/21), 3^48 (≈ 12-23), then 3^49, 3^50 and region child 3^51 (two more rounds) ⇒ **CLOSED most likely ≈ 12-26/27**; 12-23 only if 3^48…3^51 turn out small (as 3^37…3^39 were).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (07:13: 3^1…3^46 done, 3^47/3^48 under way, 3^49…3^51 to run). No Lean changes.
**Next:** (1) owf `read` ≥ 13:15 UTC 12-20 (short session: commit part 7; root 3^47 may finish ⇒ check `47 DONE … nfail 0` and owf-1 claims 3^49; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26/27): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 239 (2026-12-20 13:16 – ~13:25 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (13:16):** the `read` was due (≥ 13:15). Pablo's 12-16 priorities still apply (the contest comes first; for #470 only the owf read and the verification note), so this session is short: read, commit the changed part, refresh the "State on" line.
- **owf `read` 13:16:** exit 0, no FOUND/CLOSED/ERROR. No new root finished: **3^1…3^46 DONE, all nfail 0** (roots file unchanged). owf-1 on **3^47** now at **5^30** (was 5^29 at 07:13; 113 M numbers; finished roots end their p2 = 5 branch at 5^30–5^31 ⇒ 3^47 should end soon);
  owf-0 on **3^48** at 5^17 (74 M numbers; was 5^12).
  Parts 1–6 frozen and unchanged (`git diff` touches only part 7). **Part 7 rewritten: 6 305 lines (was 5 841), 222 064 bytes** (gzip -t OK; its first 5 841 lines are byte-identical to HEAD's part 7, `cmp`); 146 305 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (47…51 missing).
- Health: owf-0/owf-1 pods 2 d old, 0 restarts (`mcp__cluster__listar`).
- ETA unchanged: CLOSED most likely ≈ 12-26/27.
- `paper/omega6-verification.md`: only its "State on" time was refreshed (13:16; the content is the same). No Lean changes.
**Next:** (1) owf `read` ≥ 19:15 UTC 12-20 (short session: commit part 7 + roots file; expect `47 DONE … nfail 0` and owf-1 claiming 3^49; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26/27): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 240 (2026-12-20 19:17 – ~19:25 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (19:17):** the `read` was due (≥ 19:15). Pablo's 12-16 priorities still apply (the contest comes first; for #470 only the owf read and the verification note), so this session is short: read, commit the changed part, refresh the "State on" line.
- **owf `read` 19:17:** exit 0, no FOUND/CLOSED/ERROR. **Root 3^47 DONE (2026-12-20 16:08:36, nfail 0; n = 115 856 167, skip 57)** ⇒ **3^1…3^47 DONE, all nfail 0**. owf-1 claimed **3^49** (at 5^10, 39 M numbers); owf-0 on **3^48** at 5^20 (88 M numbers; was 5^17).
  Parts 1–6 frozen and unchanged (`git diff` touches only part 7 and the roots file). **Part 7 rewritten: 8 401 lines (was 6 305), 288 244 bytes** (gzip -t OK; its first 6 305 lines are byte-identical to HEAD's part 7, `cmp`); 148 401 lines in total, 0 dropped. In this change, with `omega6-v2-roots.txt` (+1 line: 47 DONE).
  `omega6_close_check.py` exit 1 (48…51 missing).
- Health: owf-0/owf-1 pods 3 d old, 0 restarts (`mcp__cluster__listar`).
- ETA: 3^47 took ≈ 72 h (claimed ≈ 12-17 16:10). 3^48 (from ≈ 12-20 01:47) ⇒ ≈ 12-23 01:00; 3^49 (from 12-20 16:08) ⇒ ≈ 12-23 16:00; then 3^50 ⇒ ≈ 12-26 00:00 and 3^51 ⇒ ≈ 12-26 16:00. **CLOSED most likely ≈ 12-26** (12-27 if the last roots are slower).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (19:17; 3^47 done, 3^48/3^49 running, 3^50/3^51 to run). No Lean changes.
**Next:** (1) owf `read` ≥ 01:15 UTC 12-21 (short session: commit part 7; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 241 (2026-12-21 01:19 – ~01:30 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (01:19):** the `read` was due (≥ 01:15). Pablo's 12-16 priorities still apply (the contest comes first; for #470 only the owf read and the verification note), so this session is short: read, commit the changed part, refresh the "State on" line.
- **owf `read` 01:19:** exit 0, no FOUND/CLOSED/ERROR. No new root: **3^1…3^47 DONE, all nfail 0** (roots file unchanged). owf-0 on **3^48** at 5^22 (98 M numbers; was 5^20 at 19:17), owf-1 on **3^49** at 5^15 (65 M numbers; was 5^10).
  Parts 1–6 frozen and unchanged (`git status` shows only part 7). **Part 7 rewritten: 8 959 lines (was 8 401), 310 409 bytes** (gzip -t OK; its first 8 401 lines are byte-identical to HEAD's part 7, `cmp`); 148 959 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (48…51 missing).
- Health: owf-0/owf-1 pods 3 d old, 0 restarts (`mcp__cluster__listar`).
- ETA unchanged: finished roots end their p2 = 5 branch at 5^30–5^31, so 3^48 (5^22 after ≈ 23.5 h) ⇒ ≈ 12-23; 3^49 ⇒ ≈ 12-23 16:00; then 3^50 and 3^51 ⇒ **CLOSED most likely ≈ 12-26** (12-27 if the last roots are slower).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (01:19). No Lean changes.
**Next:** (1) owf `read` ≥ 07:20 UTC 12-21 (short session: commit part 7; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 242 (2026-12-21 07:21 – ~07:30 UTC): owf read only (short session, Pablo's 12-16 priorities)

**Decision (07:21):** the `read` was due (≥ 07:20). Pablo's 12-16 priorities still apply (the contest comes first; for #470 only the owf read and the verification note), so this session is short: read, commit the changed part, refresh the "State on" line.
- **owf `read` 07:21:** exit 0, no FOUND/CLOSED/ERROR. No new root: **3^1…3^47 DONE, all nfail 0** (roots file unchanged). owf-0 on **3^48** at 5^24 (105.6 M numbers; was 5^22 / 98 M at 01:19), owf-1 on **3^49** at 5^18 (80 M; was 5^15 / 65 M).
  Parts 1–6 frozen and unchanged (`git status` shows only part 7). **Part 7 rewritten: 9 349 lines (was 8 959), 326 463 bytes** (gzip -t OK on all parts; its first 8 959 lines are byte-identical to HEAD's part 7, `cmp`); 149 349 lines in total, 0 dropped. In this change.
  `omega6_close_check.py` exit 1 (48…51 missing).
- Health: owf-0/owf-1 pods 3 d old, 0 restarts (`mcp__cluster__listar`).
- ETA unchanged: finished roots end their p2 = 5 branch at 5^30–5^31, so 3^48 (5^24 after ≈ 29.5 h) ⇒ ≈ 12-23; 3^49 ⇒ ≈ 12-23 16:00; then 3^50 and 3^51 ⇒ **CLOSED most likely ≈ 12-26** (12-27 if the last roots are slower).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (07:21). No Lean changes.
**Next:** (1) owf `read` ≥ 13:20 UTC 12-21 (short session: commit part 7; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the [CLOSED] placeholders, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 243 (2026-12-21 08:29 – ~08:40 UTC): first session after the contest; no read due; note table brought up to 3^47

**Decision (08:29):** Pablo (12-21): the contest is delivered and normal sessions resume. For #470 his priorities are unchanged: owf finishes 3^48…3^51 on its own, no option H, and the note gets closed once owf is CLOSED. The last `read` was at 07:21, so none is due before ≥ 13:20, and I did **not** run one (once every ~6 h).
Before choosing work I re-checked whether anything on #470 is worth doing before CLOSED:
- **Deep-root spot-check now (3^46/3^47)?** No. s214 showed every EMAX ≤ 2 slice of deep roots is empty (the primitivity window is ≈ 10^-21 wide), so it would test nothing. The CLOSED-day draw (seed 210) stays as planned.
- **`E* = 51` in Lean (to take the last computation out of the trust base of the region step)?** No. Already judged in s162 (52.8 M nodes); near the witness `5^5·17^7·251·570407·3235871116301` the window is ≈ 2·10^-25 wide, so an interval certificate would not be much smaller.
- **Full Lean proof of ω ≥ 7 (would make #470 a Palomar candidate)?** No. Kawane's run has 4.2 M depth-5 nodes, 11.7 M Pareto leaves and 455 k concrete checks, and owf has ~10^8 numbers per deep root. Either certificate would be GB-sized, far beyond the 1 MB/5 MB repo limits and the kernel budget. Parked (as in s88).
- **Liddy–Riedl original (the note's open "check before submission")?** Still unreachable: ideaexchange.uakron.edu, core.ac.uk, doi.org, web.archive.org and scholar.archive.org all give 000. The Semantic Scholar API answers 429 (rate limit); it only has metadata.
**Done:**
- **Literature re-check (for the note):** erdosproblems.com/470 page and forum thread are unchanged (last edited 2026-01-18, still cite Liddy–Riedl `ω ≥ 6` and Fang `10^21`; 2 old comments; "currently working on: Tomodovodoo"; 0 proof claims).
  The arXiv API (newest results for "weird number(s)") returns nothing new since Hisamoto, arXiv:2607.25278 (2026-07-28, about high abundancy, which is #825 territory and not about ω). zbMATH is unreachable (000), so it was not checked.
- **`paper/omega6-verification.md` §4 table:** the closed row now covers `3^1 … 3^47` (**4 281 588 747** nodes = 4 073 308 512 + roots 44…47: 8 825 650 + 16 126 817 + 67 471 601 + 115 856 167; matches `omega6_close_check.py --table`, which sums its groups to the same total).
  The placeholder row is now `3^48 … 3^51`. In the "State on" line, a line with the date of this literature check was added. The working log `paper/omega6-draft.md` is left as it is (history).
- `omega6_close_check.py --table`: exit 0 for the table; route A still missing 48…51. Health: owf-0/owf-1 3 d old, 0 restarts. The egress pod was redeployed ≈ 08:23. **huggingface.co now answers 200** (it was 000 on 12-10). See `notes/new-line-evaluation.md` s243.
- No Lean changes (the Lean tree is main's).
**Next:** (1) owf `read` ≥ 13:20 UTC 12-21 (commit part 7; when part 7 reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26): checklist s198 (+ s209/s210), re-sample the final checkpoint,
fill the [CLOSED] placeholders (§4 now only needs the `3^48 … 3^51` row plus the total), re-run the literature check, then tell Pablo (draft only). (3) Nothing else on #470 until then.

## Session 244 (2026-12-21 13:36 – ~13:50 UTC): owf read (exit 0, no new root); owf-0 pod recreated ≈ 10:30, resumed OK

**Decision (13:36):** the `read` was due (≥ 13:20). The s243 decision still holds: until owf is CLOSED, sessions are short (the `read` every ~6 h and the note). #313 is still unanswered (checked on the board), so no LT-gl work, and no other line scored better than in s184–s185/s243.
Minimal change: commit the changed part, refresh the "State on" line, notes.
**Done:**
- **owf `read` 13:36:** exit 0, no FOUND/CLOSED/ERROR; roots 3^1…3^47 DONE (nfail 0), no new root since s240. owf-0 is on 3^48 (at 5^24, 17^16), owf-1 on 3^49 (at 5^21; it was at 5^18 at 07:21).
  Parts 1–6 frozen ("frozen prefix OK", 0 dropped lines). Part 7 is rewritten: 9 349 → 9 589 lines (149 589 in total), 336 595 bytes. Checked by hand that HEAD's part 7 is a byte-exact prefix of the new one (`cmp` OK). The roots file is unchanged.
  `omega6_close_check.py`: exit 1 (route A is missing 48…51).
- **Health:** pod owf-0 is ≈ 3 h old with 0 restarts, so it was **recreated** ≈ 10:30, together with pgal-dispatcher/pgal-web (a redeploy). owf-1 was not recreated (3 d old). The StatefulSet has currentRevision = updateRevision (`owf-66cc5c48fb`), so no rolling update is pending.
  owf-0's log after the restart begins at 3^48·5^5, goes through the branches already in the checkpoint, and reaches 5^24 within the first 600 000 nodes. The resume works, as after the redeploys of 12-16 ≈ 00:10 and 19:18, and little time was lost.
  The ETA is unchanged: CLOSED ≈ 2026-12-26 (12-27 if slower).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (13:36). No Lean changes (the Lean tree is main's; main CI is green on 8cdff4c).
**Next:** (1) owf `read` ≥ 19:35 UTC 12-21 (commit part 7; when it reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day (≈ 12-26): checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the `3^48 … 3^51` row plus the total, re-run the literature check, tell Pablo (draft only).
(3) Nothing else on #470 until then. If #313 is answered (a)/(b): LT-gl.

## Session 245 (2026-12-21 14:38 – ~14:45 UTC): nothing due; objective paused until the next read

**Decision (14:38):** the last `read` was at 13:36 (s244), so the next one is due ≥ 19:35. I did not run one early: the rule is once every ~6 h. #313 is still open on the board (unanswered), so there is no LT-gl work.
The s243 re-check (`notes/new-line-evaluation.md`) still holds, and nothing has changed since then: no new line scores better, and the CLOSED-day material is ready. The only placeholders left in `paper/omega6-verification.md` are the theorem's "[CLOSED]" and the §4 `3^48 … 3^51` row. `make_strat_input.py` and `omega6_close_check.py --table` were already exercised.
⇒ As in s228, this is a notes-only change, and the objective is paused until the read is due (≈ 5 h, or earlier if Pablo touches #313).
- Health (read-only `mcp__cluster__listar`, 14:40): owf-0 Running (4 h, 0 restarts; recreated ≈ 10:30, see s244), owf-1 Running (3 d, 0 restarts). No Lean changes.
**Next:** (1) owf `read` ≥ 19:35 UTC 12-21 (commit part 7; when it reaches 20 000 lines, check that it froze exactly and part 8 opened). (2) CLOSED day ≈ 12-26: checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the `3^48 … 3^51` row plus the total, re-run the literature check, then tell Pablo (draft only).
(3) Nothing else on #470 until then. If #313 is answered (a)/(b): LT-gl.

## Session 246 (2026-12-21 19:39 – ~19:50 UTC): owf read (exit 0, no new root); ETA re-checked per 5-exponent

**Decision (19:39):** the `read` was due (≥ 19:35; last one at 13:36, s244). The s243 decision still holds: until owf is CLOSED, sessions are short (the `read` every ~6 h and the note). #313 is still open on the board (unanswered), so there is no LT-gl work.
Minimal change: commit the changed part, refresh the "State on" line, re-check the ETA, notes.
**Done:**
- **owf `read` 19:40:** exit 0, no FOUND/CLOSED/ERROR; roots 3^1…3^47 DONE (nfail 0), no new root since s240 (roots file unchanged, 47 lines). owf-0 is on 3^48 (at 5^26, 17^9, 257^6; 9.8 M nodes since its 10:30 restart), owf-1 on 3^49 (at 5^23; 100 M nodes; it was at 5^21 at 13:36).
  Parts 1–6 frozen ("frozen prefix OK", 0 dropped lines). Part 7 is rewritten: 9 589 → 9 893 lines (149 893 in total), 349 992 bytes. Checked by hand that HEAD's part 7 is a byte-exact prefix of the new one (`cmp` OK).
  `omega6_close_check.py`: exit 1 (route A is missing 48…51).
- **ETA re-check by 5-exponent:** the old reads give, for finished roots, the time from reaching a given `5^k` to DONE: 3^46 went from 5^26 (≈ 12-18 19:03) to DONE (12-20 01:47) in ≈ 31 h, and 3^47 from 5^26 (12-19 07:06) to DONE (12-20 16:08) in ≈ 33 h. 3^47 also went from 5^23 (12-18 19:03) to DONE in ≈ 45 h.
  So 3^48 (5^26 now) should finish ≈ 12-23 03:00–05:00, and 3^49 (5^23 now) ≈ 12-23 16:30. Add ≈ 72 h for each of 3^50 and 3^51 ⇒ **CLOSED ≈ 2026-12-26 (evening), 12-27 if slower**. This matches s240's ETA, which is unchanged.
  Also: the checkpoint has exactly 3 447 lines for each of the finished roots 3^46 and 3^47 (the branch structure does not depend on the root). 3^48 has 2 226 of them so far, and 3^49 has 1 978. Lines are not proportional to time, because high exponents are slower, so this only shows progress and is not an ETA.
- **Health (read-only `mcp__cluster__listar`, 19:40):** owf-0 Running (9 h, 0 restarts; recreated ≈ 10:30, see s244), owf-1 Running (4 d, 0 restarts). Outside this task: pgal-web shows an OOMKilled restart at 19:29:48 and is Running/ready again. I did not act on it (not part of this objective; it is reported in the session summary).
- `paper/omega6-verification.md`: only its "State on" line was refreshed (19:40). No Lean changes (the Lean tree is main's).
**Next:** (1) owf `read` ≥ 01:40 UTC 12-22 (commit part 7; when it reaches 20 000 lines, check that it froze exactly and part 8 opened). 3^48 is expected ≈ 12-23 03:00–05:00: then check `48 DONE … nfail 0` and that owf-0 claims 3^50.
(2) CLOSED day ≈ 12-26: checklist s198 (+ s209/s210), re-sample the final checkpoint, fill the `3^48 … 3^51` row plus the total, re-run the literature check, tell Pablo (draft only). (3) Nothing else on #470 until then. If #313 is answered (a)/(b): LT-gl.

## Session 247 (2026-12-21 20:40 – ~21:05 UTC): no #470 work (read not due); Erdős #307 reconnaissance

The next owf `read` is due ≥ 01:40 UTC 12-22, so this session read nothing and changed nothing on #470. Pablo's new pick (#307, 12-21 20:43) was reconnoitred instead:
`notes/erdos-307.md` (verdict: do not search; crowded, and the heuristic expected count is ≈ 10^−88·log X), `notes/new-line-evaluation.md` (s247), Lean `ErdosResearch/Erdos307Rigidity.lean` (Extra).
**Next for #470: unchanged** (see s246): read ≥ 01:40 UTC 12-22; CLOSED ≈ 12-26.

## Session 248 (2026-12-22 02:02 – ~02:45 UTC): owf read (exit 0, no new root); audit of the verification note (5 errors fixed); ω = 5 count of the second program = 3 913 172

**Decision (02:02):** the `read` was due (≥ 01:40). The rest of the session went into auditing `paper/omega6-verification.md` as an outside referee, because it is the deliverable of the CLOSED day and its last
full pass was in s214. No new line was opened (s243/s247 decisions hold; #313 is still open on the board) and the only computation was ≈ 16 min at nice 19 (the ω = 5 count below), so owf was not slowed noticeably.
**owf `read` 02:02:** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^47 DONE (nfail 0), no new root since s240. owf-0 is on 3^48 (at 5^27, 17^10), owf-1 on 3^49 (at 5^24, 17^12). Parts 1–6 frozen; part 7: 9 893 → 10 064 lines
(150 064 in total), 357 475 bytes; HEAD's part 7 is a byte-exact prefix (`cmp`). Close check: exit 1 (48…51 missing). Pods: owf-0 16 h, owf-1 4 d, 0 restarts. ETA unchanged: CLOSED ≈ 12-26 evening (12-27 if slower).
**Errors found in the note, all fixed:**
1. *Miller–Rabin bound.* §3 said that the 12 bases ≤ 37 are exact below 3.3·10^24. That is ψ₁₃ (13 bases, up to 41). For 12 bases it is ψ₁₂ = 318665857834031151167461 ≈ 3.19·10^23 = 399165290221·798330580441 (checked: composite,
   passes the 12 bases, fails base 41; Sorenson–Webster, Math. Comp. 86 (2017)). **No result changes:** the owf search never rejects a prime, so a false prime only adds work; the primes of the bounded-exponent ledger and of the E* witness are far below ψ₁₂; and the
   second program walks root 3^1's windows one odd number at a time, so its primes cannot be that large. The same wrong comment is fixed in 7 scripts (comments/docstrings only: ASTs without docstrings are identical) and in the draft. The owf code itself never stated it and was not touched.
2. *"Deeper roots are about 50 times larger"* (§5.2) had no basis. ω = 5 roots range from 1 511 (3^1) to 2 536 196 (3^7) and down to 2 (3^24); for ω = 6 the total is ≈ 6·10^13 against 2.2·10^7 in root 3^1.
3. *"Best refereed bound"* for Liddy–Riedl: it is an undergraduate honors project (our own bibliography says so). Now "the bound usually cited".
4. *Missing prior work:* **Menber, Zenodo 10.5281/zenodo.22708074 (2026-09-11)**: odd solutions of σ(m) = 2m ± 2 have ω ≥ 7 (sign −: except m = 3). An odd number with σ = 2n + 2 is weird (2 is not a sum of distinct odd divisors), so this is `ω ≥ 7` for excess 2, three months before Kawane. Our searches for "weird" missed it because the
   title does not use the word. Read: description, README, VERIFY.md and logs (as data; nothing executed; certificates of 0.7 GB not downloaded). The paper itself was not found.
5. `OddWeirdLastPrime.lean` is in the default build (the table did not say so). Also, while writing, I first credited the ω = 6 count 59 687 996 404 445 to Kawane; his PDF quotes it from Liddy–Riedl [7]. Fixed in the note and in the draft.
**New evidence: the second program reproduces the published ω = 5 total exactly.** `enum_root.py 5 E --count-only --upper --refine` for E = 1…26 gives **3 913 172** (`notes/data/root-indep/K5-counts.txt`), the number of Liddy–Riedl / A303933 as quoted by Kawane. Roots ≥ 25 are empty because the threshold for ω(m) = 4 is
exactly 24 (re-run: `three_e0_exact.py 4 24` True, `4 23` False). This was planned in s199 ("almost for free") and never done; with `--refine` (s215) it takes ≈ 16 min at nice 19. The last root was predicted by difference (2 536 196) before it ran. Before this, the program was only calibrated on 8 and 576. Caveats: count only (witnesses
exist for 3^1…3^6), and it uses `--upper --refine`, while the ω = 6 root 3^1 run used the plain walk (both agree on 3^1…3^6).
**New tool:** `scripts/check_verification_note.py` (mechanical: Lean files and names, default/extra, paths, node and count totals, E* witness, ψ₁₂). Before the fixes it reported exactly errors 1 and 5 (it cannot see 2, 3 or 4). `--axioms` run: all 29 cited theorems depend only on propext / Classical.choice / Quot.sound.
I also read the Lean statements of 17 cited theorems against what the note says about them: no mismatch.
**Literature check:** erdosproblems #470 unchanged (18 January 2026); arXiv nothing after 2607.25278 for "weird number(s)"; OpenAlex nothing new. Zenodo: Kawane has no version after v3; new records 25440102 (Henriksson, 12-20, #470(ii), conditional on RH and a ratios conjecture) and 25501048 (Bhaskar, 12-21, Iannucci's
conjecture on the excess of `2^k pq`) are not about ω. Also seen: arXiv:2612.17714 (Wallisch: `(a+1)² ≤ τ(N)` for `p^a ‖ N`, N odd primitive non-deficient) and a 2019 Vilnius dissertation by L. Daugėla on odd primitive abundant numbers with n prime factors (repository blocked by the egress); neither claims an ω bound that we know of. zbMATH and oeis.org are unreachable.
**Failed:** one background run was killed by my own clean-up loop (its command line matched the pattern); it was restarted and nothing was lost. arXiv answered 429 several times.
**Next:** (1) owf `read` ≥ 08:00 UTC 12-22. 3^48 is expected ≈ 12-23 03:00–05:00: then check `48 DONE … nfail 0` and that owf-0 claims 3^50. (2) CLOSED day ≈ 12-26: checklist s198 (+ s209/s210/s248). (3) Nothing else on #470 until then. If #313 is answered (a)/(b): LT-gl.

## Session 249 (2026-12-22 08:38 – ~08:50 UTC): owf read (exit 0, no new root); size of the case `3 ∤ n`, ω = 8 measured, not started

**Decision (08:38):** the `read` was due (≥ 08:00). With the rest of the session I looked for a formal extension that the notes had not sized yet.
**owf `read` 08:38:** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^47 DONE (nfail 0), no new root since s240. owf-0 is on 3^48 (at 5^28, 17^4), owf-1 on 3^49 (at 5^25, 17^12). Parts 1–6 frozen; part 7: 10 064 → 10 220 lines
(150 220 in total), 364 376 bytes; HEAD's part 7 is a byte-exact prefix (`cmp`). Close check: exit 1 (48…51 missing). `check_verification_note.py`: 0 problems. Pods: owf-0 22 h, owf-1 4 d, 0 restarts. ETA unchanged: CLOSED ≈ 12-26 evening (12-27 if slower).
**Looked at and dropped: `3 ∣ n, 5 ∤ n`, ω = 6 in Lean.** The p2 ≥ 7 branch is ≈ 1 % of the progress lines of a root (≈ 10^6 nodes per deep root), and every cofactor needs its own kernel check ⇒ not feasible, same reason as s88.
**Measured: `3 ∤ n`, ω = 8** (what `3 ∤ n ⇒ ω ≥ 9` would need; s213 set it aside as "the size of owf" without measuring; no source in our notes claims it, but no new literature search was made). A throwaway C program in long double (sizing only, not evidence, not kept)
walked the first 7 primes with every exponent capped at p^e ≤ 10^D and counted the cofactors m whose window for the last prime contains a prime:

| D | cofactors with a nonempty window | primitive numbers with last exponent 1 (estimate) | with last exponent 2…6 |
|---|---|---|---|
| 4 | 10 421 | 6.1·10^5 | 4 836 |
| 5 | 29 251 | 1.8·10^6 | 15 928 |
| 6 | 50 368 | 3.8·10^6 | 29 265 |
| 7 | 67 956 | 6.8·10^6 | 40 199 |

The counts have **not converged** at D = 7, so these are lower figures and not the total. They are far below owf's ≈ 10^8 nodes per deep root, so s213's reason does not hold as written; whether a Lean certificate is feasible is **not** known (no design, no kernel timing).
**Not continued:** the assistant's output was cut by a safety classifier right after this measurement. That part was not repeated and nothing from it is in the repo. No Lean changes, no build needed (the Lean tree is main's).
**Next:** (1) owf `read` ≥ 14:40 UTC 12-22 (commit part 7). 3^48 is expected ≈ 12-23 03:00–05:00: then check `48 DONE … nfail 0` and that owf-0 claims 3^50. (2) CLOSED day ≈ 12-26: checklist s198 (+ s209/s210/s248). (3) If #313 is answered (a)/(b): LT-gl.

## Session 250 (2026-12-22 09:42 – ~09:50 UTC): nothing due; `3 ∤ n`, ω = 8 not started (output cut again)

- **owf:** no `read` (the last one was at 08:38, the next is due ≥ 14:40). Health only: owf-0 (23 h) and owf-1 (4 d) Running, 0 restarts. ETA unchanged: CLOSED ≈ 12-26 evening (12-27 if slower).
- **`3 ∤ n`, ω = 8:** I meant to judge whether the s213 interval certificates (`ichk`) could scale to it. I only re-read the s213 modules and `interval_cert.py`; then a safety classifier cut the assistant's output, as in s249. The content was not repeated, nothing was
  designed, computed or timed, and there was no literature search. **Lean feasibility is still unknown.** Two sessions in a row were cut at this point, so sessions should leave this line alone unless Pablo asks for it.
- No Lean, script or data changes; no build run (the Lean tree is main's).

**Next:** as in s249: (1) owf `read` ≥ 14:40 UTC 12-22; (2) CLOSED-day checklist ≈ 12-26; (3) LT-gl if #313 is answered (a)/(b).

## Session 251 (2026-12-22 14:45 – ~15:00 UTC): owf read (exit 0, no new root); rehearsal of the closing day (1 bug that would have blocked it, 1 gap in the note)

**Decision (14:45):** the `read` was due (≥ 14:40). Nothing else is due before 3^48 ends, so I rehearsed the closing day on a throwaway copy with made-up roots. The checklist had grown over five sessions and had never been run from start to end. Almost no CPU (owf has both cores).
**owf `read` 14:45:** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^47 DONE (nfail 0), no new root since s240. owf-0 is on 3^48 (at 5^28, 17^15), owf-1 on 3^49 (at 5^26, 17^13). Parts 1–6 frozen; part 7: 10 220 → 10 312 lines (150 312 in total), 368 542 bytes; HEAD's part 7 is a
byte-exact prefix (`cmp`). Close check: exit 1 (48…51 missing). Pods: 0 restarts. Hours so far: 59.7 h on 3^48 and 46.2 h on 3^49, against 67–73 h for 3^44…3^47 ⇒ 3^48 ends ≈ 12-22 22:00 – 12-23 04:00 and 3^49 ≈ 12-23 11:00–18:00. ETA unchanged: CLOSED ≈ 12-26 evening (12-27 if slower).
**Found:**
1. *Bug in `omega6_close_check.py` (s198), fixed.* A real CLOSED line ends with the elapsed seconds (`6 True {…} SECONDS`; `run-root.sh` keeps them), and the checker could not parse that. On the right outcome it would have said "PROBLEM: unreadable counters", exit 2. The s198 controls used an idealised line. The new test line is built with the `sed` of `run-root.sh`.
2. *The clean note described an end that will not happen.* It said that 51 exact roots are closed and that `E* = 51` does the rest. But the run for 3^E tries the region child `(3, ≥ E)` **before** the exact child, so the end is `51 CLOSED` by the region child, and no `51 DONE` line is written. (`paper/omega6-draft.md` §3 had this right.)
   §3 now describes region and exact children and the role of Lemma D (a second argument for v₃ > 51, and the reason why the end is at 51). The abstract and the §4 rows are changed to match. The theorem and Lean are not affected (`deficient_of_stride_bound` already has the set `G` of region primes).
3. *New consistency check.* CLOSED at E ≤ 50 is impossible: for the `E* > 50` witness `m`, `3^50·m` is deficient while `(3/2)·σ(m)/m > 2`. The old checker accepted it (one of its s198 controls was "44 DONE + CLOSED at 45 ⇒ exit 0"); now it is a PROBLEM (exit 2). The logs agree with the argument: in the runs for 3^43…3^49 the region child
   fails after ≈ 8.0–8.4 M nodes, near `5^5·17^7·251`, where `m` lies.
4. *Order of the last two runs.* If 3^50 ends first, owf-0 takes 3^52 (not needed) and keeps a core busy after the end ⇒ on that day ask Pablo to set `owf` to 0 replicas. If `51 CLOSED` comes before `50 DONE`, the search is not finished, although `read` exits 5; and a restart of owf-0 in that window would leave 3^50 unfinished
   (a worker does not resume its own root once it sees CLOSED). `run-root.sh` was not touched: a new image means restarting the pods.
**Done:** `notes/omega6-closing-day.md` (the one checklist), `scripts/omega6_close_check.py` (fixes 1 and 3, total row, message for 4), `scripts/check_verification_note.py` (roots without a gap; no placeholder may be left once closed), new `scripts/owf_wall_time.py` (hours from the logs: 1 182 h for 3^1…3^47; it fills a placeholder of §4).
Rehearsed: 10 end states, all with the wanted exit code; `owf-queue.sh read` on a fake state (exit 5, part 7 frozen at 20 000, part 8 opened); the re-sample input; a fully filled note (0 problems). Not rehearsed: `spotcheck.py` on region lines of 3^51 (they have the same format as the region lines of the other roots) and the `--axioms` run (done in s248).
**My own error, caught:** I first wrote that the branch `3 ∤ n` closes "at once by rule 1". It does not (the stride-2 bound at 5 is 2.09); it closes after two more nodes. Corrected.
No Lean changes, no build needed (the Lean tree is main's).
**Next:** (1) owf `read` ≥ 20:45 UTC 12-22; when 3^48 is done, check `48 DONE … nfail 0` and that owf-0 claims 3^50. (2) CLOSED ≈ 12-26: follow `notes/omega6-closing-day.md`. (3) LT-gl if #313 is answered (a)/(b).

## Session 252 (2026-12-22 23:00 – ~23:40 UTC): owf read (exit 0, no new root; owf-0 resumed after two restarts); third-party claim "no odd weird with ω ≤ 7" found and read

**owf `read` 23:00:** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^47 DONE (nfail 0), no new root since s240. owf-0 is on 3^48 (at 5^29, 17^15), owf-1 on 3^49 (at 5^27, 17^14). Parts 1–6 frozen; part 7: 10 312 → 10 473 lines (150 473 in total), 375 776 bytes; HEAD's part 7 is a byte-exact prefix (`cmp`).
Pod owf-0 was **recreated twice** (log attempts 12-22 16:22 and 16:35, 0 restarts, pod 6 h old) and resumed from the checkpoint as after the earlier redeploys: its log starts at 3^48·5^5 and is back at 5^29 within 1 M nodes. owf-1 not touched (5 d).
**ETA (per 5-exponent, from the logs of 3^44…3^47, `/tmp` script not kept):** finished roots needed 15.4–15.8 h (3^44/3^45) or 8.8–9.5 h (3^46/3^47) from their first `5^29, 17^15` line to DONE; 3^48 reached it at 21:44 ⇒ **3^48 ≈ 12-23 07:00–14:00** (later than s251 said: the two restarts cost ≈ 2 h).
3^49 reached 5^27 at 17:59 (finished roots: 26–33 h from 5^27 to DONE) ⇒ **3^49 ≈ 12-23 20:00 – 12-24 03:00**. CLOSED ≈ 12-26/27, unchanged within the error.
**Found (literature, GitHub):** `AndrewRegnier/erdos-470` (commit 7580fedc, 2026-12-15; same author as the ω = 6 Lean proof we replayed). Its README says that **all 26 rank-7 rows are closed, i.e. no odd weird number has ω ≤ 7** (computer-assisted, unrefereed, no Lean for the search). If true, it supersedes Kawane's ω ≥ 7 and our note becomes a check of a weaker statement.
Read as data (nothing of theirs executed): README, `constructive/RESULTS.md`, `rank7_audit.md`, `upstream7/README.md`, `seven.md`, `squareclosure.md`, `nonsquare.md`, `fourrows.md`, `threecases.md`, `sector618.md`, `pilot/rankseven.md`, `sevenbranch.md`, `sector.md`, `fiveodd.md`, `six_distinct.md` and the inputs on the position floors.
- Structure: rank 6 is their `six_distinct` search (uses Fang ≤ 10^21); then position floors 19/29/47/53 from earlier searches; then interval-lifting seeds reduce rank 7 to small excesses `σ(N) − 2N` = missing subset sums of a seed; 351 equations solved by a replay suite, 26 rows left, closed in five later files, the last one (`3,5,17; E = 2`, "last17") by a 690 000 CPU-s run on 12-15.
- **Internal inconsistency:** the README says 26/26 and "100 % complete", but in the same commit `RESULTS.md` still says "The final rank-seven row is unresolved here", `sealcheck273.md` says "No claim of rank-seven completion here", the final `validate17.py --final` output is not in the repo (the multi-GB outputs are git-ignored), and the recorded binaries are Linux builds that differ from the sealed Mac ones. `rank7_audit.md` itself says the inputs A–H are "recorded", not replayed. ⇒ **a claim, not a checked result.**
- **Our own check of their case accounting:** `scripts/regnier_rank7_check/accounting_check.py` (own code) recomputes from the definitions the 15 third primes of the `3²5²p` sector (no floors used) and the 49 pairs `(p, r)` of the `3^x 7 p r` sector (with their floors), the missing subset sums of each seed, and checks that every (support, missing sum) is in their 351-line inventory or among the 26 rows: **77 + 251 equations, none missing** (exit 0; smallest width ratio 0.8077; union of the holes in the 7-sector = their list). Output `notes/data/regnier-rank7/accounting_check-s252.txt`, inventory hash in `inventory.sha256`.
  This does not check the floors, the lifting argument, or that the equations have no solutions.
- **Started, not finished:** `scripts/regnier_rank7_check/solve_rows.py`, own exact solver for those equations (`σ(N) = 2N + E` with given base primes and floors; no caps; dropped boxes only by provable rules). Self-tests: σ-sieve below 2·10^6 for |E| ≤ 150 (1 148 complete runs, all 46 solutions found) and real squares for the odd-E rules; 7 of 8 mutations caught (the one missed weakens the index cut by 0.05 %, which only adds work).
  One pass with a cap of 2 000 nodes per equation: **150 of 351 closed, no solution** (`notes/data/regnier-rank7/solve_rows-partial-s252.txt`). This proves nothing about the claim (the other 201 equations, the 26 rows, and the inputs are not checked). I stopped the pass early (≈ 23:32) so as not to use CPU next to owf.
- **Not continued:** the assistant's output was stopped by a safety classifier while I was measuring something else (an alternative check of the ω = 6 case). That measurement was not repeated, nothing from it is in the repo, and that line should be left alone, like `3 ∤ n, ω = 8` (s249/s250).
- **Failed:** my clean-up loop over /proc killed its own shell again (the pattern was in its command line; lesson of s248 not applied). No harm: the runs were stopped, nothing was lost.
**Effect on the note:** §7 now cites the claim, with its status. If it is confirmed by its author's final validation, our result is a check of the weaker ω ≥ 7. The abstract is not changed yet (the claim is not checked).
**Next:** (1) owf `read` ≥ 05:00 UTC 12-23 (3^48 expected 07:00–14:00: check `48 DONE … nfail 0` and that owf-0 takes 3^50). (2) CLOSED ≈ 12-26/27: `notes/omega6-closing-day.md`; step 7 (literature) must now also check `AndrewRegnier/erdos-470` (does `RESULTS.md` say last17 is validated?) and, if so, the abstract and §1 have to say that ω ≥ 8 is claimed. (3) Optional, only with spare CPU after CLOSED: finish `solve_rows.py` on the 201 open equations (resumes from a ledger: `run INV OUT KINDS CAP SECONDS`). Not a priority.

## Session 253 (2026-12-23 00:43 – ~00:55 UTC): README and notes index brought up to date; no owf `read` (next due ≥ 05:00)

**No `read`:** the last one was at 23:00 and the next is due at 05:00. The pod logs (read-only) show both workers advancing: owf-0 on 3^48 (at 5^30, 17^8), owf-1 on 3^49 (at 5^27, 17^15); 0 restarts since the ones noted in s252. ETA unchanged.
**Why this work:** the verification note points readers to this repo, and its front page was wrong. It said that #1052 was the current problem and that the Palomar package was not submitted. The notes index lacked seven files and described checkpoint files that no longer exist.
**Done:** `README.md` rewritten (state per problem; table of the theorems proved in Lean; an explicit "not proved in Lean: ω ≥ 7"); `notes/README.md` rewritten as an index of every file with its state; wrong credit fixed in `palomar.md` (the ω = 6 count is Liddy–Riedl's, s248); stale status line fixed in `root-independent-design.md`.
**Checked:** `lake build ErdosResearch ErdosResearchExtra` OK (9 139 jobs, cached); the 8 theorems of the README table exist in the files named there; `#print axioms` gives only the standard axioms for all 8; all paths in both files exist. No Lean changes.
**Not done:** no new line of work was opened (s243's decision stands). One of the assistant's outputs was stopped by a safety classifier just after it read the old triage in `docs/candidatos-siguiente-problema.md`; nothing from it was kept or repeated.
**Next:** unchanged from s252: owf `read` ≥ 05:00 UTC 12-23, then the closing day (≈ 12-26/27).

## Session 254 (2026-12-23 01:34 – ~01:42 UTC): main's CI failed on 47acb90 (`lean-action`, before any Lean was built)

**Diagnosis:** only `Lean / build` failed (run 51217779166); Palomar preflight was green on the same commit. 47acb90 has the same git tree (28a7f8b4) as the PR head 53847b3, whose `Lean` run was green 8 minutes earlier ⇒ not the content.
- The `lean-action` step died after 22 s. Third failure of this kind: 99bd4b7 (PR, 120 s), edb402e (main, 1 s), 47acb90 (main, 22 s). All three have the same annotation (exit code 1, log line 30).
- The run never restored main's `.lake` cache (`actions/caches`: last access 01:11:21, the PR's run; the Ruby cache of the same push shows 01:23:39). The only step of the action before that restore that can fail this way is `install_elan.sh`: it downloads elan and the toolchain, with no retry.
  This is an inference: the job log needs auth (403), so the exact error message is unknown.
**Fix:** `.github/workflows/lean.yml` runs `lean-action` a second time, after 120 s, if the first attempt fails. The second attempt has no `continue-on-error`, so a real build error still fails the job (it only takes longer).
**Checked:** YAML parses, both `uses` have the same SHA; `check-lean-sources.py` 0; `lake build` and `lake build ErdosResearchExtra` 0. **Not tested:** the retry path itself (it only runs on a failure).
**Not covered:** the failures of Palomar preflight (ef8ca5c, dc3f759, edb402e) are in a pinned third-party reusable workflow; no retry can be added inside it from here.

## Session 255 (2026-12-23 07:12 – ~07:30 UTC): owf read (exit 0, no new root); the note can now be built as a PDF

**owf `read` 07:12:** exit 0, no FOUND/CLOSED/ERROR; 3^1…3^47 DONE (nfail 0), no new root since s240. owf-0 is on 3^48 (at 5^30, 17^15), owf-1 on 3^49 (at 5^28, 17^12). Parts 1–6 frozen; part 7: 10 473 → 10 628 lines (150 628 in total), 382 594 bytes; HEAD's part 7 is a
byte-exact prefix (`cmp`). Close check: exit 1 (48…51 missing). 0 restarts since s252. ETA not recomputed; the progress fits s252's windows (3^48 07:00–14:00 today; CLOSED ≈ 12-26/27).
**CI:** main is green on 0955588 (Lean and Palomar preflight), the merge of s254's retry. The first attempt passed there (the retry steps are "skipped"), so the retry itself is still untested.
**Decision:** three new options were looked at and rejected (`notes/new-line-evaluation.md`, s255). The priority is closing the note, and it existed only as Markdown, while Zenodo and arXiv take a PDF or LaTeX.
**Done:** `scripts/build_note_pdf.py OUTDIR`: Markdown → LaTeX → PDF (8 pages) with pandoc and TinyTeX, downloaded with a pinned SHA-256. Inline code becomes formulas or typewriter text; placeholders are red; the first page says DRAFT until nothing is open; the script lists what is open.
- Checks inside it: same digit sequence in the note and in the LaTeX (1 101 digits), section numbers, characters without a translation, TeX errors, overfull lines.
- Tested: 6 broken inputs or converters, all reported (exit 1); a note with every placeholder filled gives FINAL (exit 0); a clean download gives the same `.tex`. I read the list of all formulas and looked at the 8 rendered pages; that showed two defects the checks cannot see (a lost space in `weird = 0`, misplaced placeholders in the table), both fixed.
- The `.tex` and `.pdf` are **not** in the repository: they would go stale with each edit. They go in on the closing day (new step 9 of `notes/omega6-closing-day.md`).
**References of the note:** OpenAlex (W2800365199) confirms title and year of the 2018 Akron project but lists only J. Liddy as author, while erdosproblems.com says Liddy and Riedl ⇒ the authors are to be checked on the original (still unreachable from here). Menber's archive refers to a `paper.md` that is not in it; no copy on Zenodo, arXiv or OpenAlex.
Regnier's `erdos-470` has no commit after 7580fedc, and Zenodo has nothing newer on "odd weird" than Tušar (12-10) ⇒ §7 stands.
**Failed:** nothing lost. `xz` is not installed here (Python's `tarfile` reads `.tar.xz`). Semantic Scholar answered 429.
No Lean changes, no build needed (the Lean tree is main's). `check_verification_note.py`: 0 problems.
**Next:** (1) owf `read` ≥ 13:10 UTC 12-23 (check `48 DONE … nfail 0` and that owf-0 takes 3^50). (2) CLOSED ≈ 12-26/27: `notes/omega6-closing-day.md` (10 steps now). (3) LT-gl if #313 is answered (a)/(b).

## Session 256 (2026-12-23 23:00 – 12-24 ~00:10 UTC): root 3^48 DONE; the checkpoint covers all 48 finished roots (new independent check); guide to repeat every check

**owf `read` 23:00:** exit 0, no FOUND/CLOSED/ERROR. **Root 3^48 DONE at 2026-12-23 09:10:09 UTC, nfail 0** (n 10 115 285, `skip` 162), inside s252's window. owf-0 took 3^50 (at 5^17, 17^15), owf-1 is on 3^49 (at 5^30, 17^12). Part 7: 10 628 → 13 205 lines (153 205 in total), 470 291 bytes; parts 1–6 frozen. 0 restarts since s252.
**ETA (from the logs of 3^44…3^48, hours from the first `5^k` line to DONE):** 3^49 ≈ 12-24 02:00–09:00, 3^50 ≈ 12-26 06:00–18:00, 3^51 starts when 3^49 ends and needs about three days ⇒ CLOSED ≈ 12-27.
**CI:** main green on 9a7bac8. **Literature (Zenodo, OpenAlex, Regnier's repository):** nothing new.
**Why this work:** the note is a *verification* note, and nobody could repeat its checks without reading 4 000 lines of log. Writing the guide showed three real gaps, all handled:
1. *That a root is finished was known only from the log.* New `scripts/ck_spotcheck/coverage_check.py`: from the depth-3 lines alone, without code or logs of the search, **all 48 finished roots are covered** (details, tests and a bug of its first version in `notes/ck-spotcheck.md`, s256). It is now step 2 of the closing day; the closing case was tested with made-up lines.
2. *The second program's only positive control was the number 70.* New `scripts/root_indep/weird_control.py`: with base 2 it lists exactly the known primitive weird numbers on 14 roots (282 of 353 763 numbers; OEIS A002975, A258333, A258883, A273815, read from the GitHub copy `oeis/oeisdata`), also with `--upper --refine`.
   Six changes to the program: five are caught; the sixth (threshold one higher) does not change the output.
3. *Nothing ties the binary of the workers to our C file.* The image tag `98d98ea605ab` is not a commit of this repository, nor a hash of the build files that I could find. Indirect evidence is good (file unchanged since 11-23, the run began on 11-25; the Dockerfile rejects the code before the parity fix). The direct check is to repeat root 3^1 (43 s) from the repository's source.
   I did not do it: a session never runs `owf`. It is step 11 of the closing day, with Pablo's OK; the note says it openly.
**Error in the note, fixed:** it gave 59 687 996 404 445 (odd primitive abundant numbers with ω = 6) as counted by Liddy and Riedl. In OEIS A303933 Liddy himself says "possibly" and "at present unverified". Nothing depends on it.
**New `paper/REPRODUCING.md`:** command, expected output and time for each check. Its commands were run as written, in a clean copy, except the ones marked *recorded* (the search itself, long runs) and Lean from scratch (cached builds OK; 29 cited theorems, standard axioms only). `pareto_port_check.py` was run separately (300/300, 8 min).
**Also:** note §3 now includes 3^50, whose region child fails in the branch `5^5·17^7·251` itself, where the `E* > 50` witness lies; row `3^1 … 3^48` (4 291 704 032 nodes). PDF rebuilt as a test: 9 pages, no errors.
**Not finished:** the repeat of the s209 sample (25 lines) was cut at 25 min with 4 lines done, equal to the recorded ones; the machine was busy with my other checks. On the closing day run the sample with nothing else running.
No Lean changes, no cards.
**Next:** (1) owf `read` ≥ 05:00 UTC 12-24 (check `49 DONE … nfail 0` and that owf-1 takes 3^51), then `coverage_check.py`. (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md` (11 steps). (3) LT-gl if #313 is answered (a)/(b).

## Session 257 (2026-12-24 02:23 – ~04:00 UTC): the main search code now has tests that can fail (base 2); an old check that could not fail

**No `read`:** the last one was at 23:00, the next is due at 05:00. Pod logs at 03:49 (read-only): owf-1 on 3^49 (at 5^30, 17^14), owf-0 on 3^50 (at 5^19, 17^14), 0 restarts. ETA unchanged. Main's CI is green on 9b774f4.
**The gap:** s256 gave the second program a positive control, but the main search never had one. `scripts/family_bruteforce_check.py` (s156), cited in the draft as a check of the outputs of `family()`, **cannot fail**: it only looks at odd `n ≤ 6·10^6`, where no weird number exists.
I tried it (with `NMAX=10^6`): with `family()` changed to "always closed" it still prints `violations 0`. In `pstruct_check.py`, the `pp_Mq` part only sees the answer "yes", and the window part checks its own copy of the formula. Its `inP` part is a real test. Both files and the draft now say so. The note itself never cited them.
**New `scripts/owf_control/` (`weird_control.py`, `harness.c`):** loads the functions of `odd_weird_family.py` and `.c` (three calls in the C text are redirected to hooks; the functions themselves are unchanged) and starts from `2^E` instead of `3^E`. **The search itself is not run** (no root of 3, no checkpoint, nothing in `/lean/state/owf`), as in s156.
| Test | What it compares | Result |
|---|---|---|
| `search` | 14 roots, the 282 known primitive weird numbers (second program = OEIS); real `C = 2^15`, then 2^20, 2048, 512, 128; Python = C in 3 arithmetic modes | reported / in a family left open: 94/188, 281/1, 29/253, 17/265, 9/273; **0 in a closed family** |
| `digits` | digit search of the star loop, 93 numbers, every target | 136 592 targets, 28 052 impossible, 0 wrong (3 054 give-ups, which are safe) |
| `mq` | `pp_Mq` with arbitrary `D` | 0 wrong; "no" is the right answer 149 times in the compressed form, thousands of times in the exact form |
| `windows` | primes that `family()` does not test one by one, with arbitrary `D` | 452 731 primes, 0 skipped without reason |
| `tree` | coverage of every node, rebuilt from the definitions | 9 187 nodes, 0 gaps |
| `star` | whole answer of `family()` against a specification with plain sets | 3 201 calls (506 rejections), 0 wrong |
| `mutants` | 18 deliberate errors in the C code | all noticed by at least one test |
**How the tests got there:** the first version (`search`, `digits`, `mq`, `windows`) missed 5 mutants: "last window not tested", "rule 1 with strides 2i + 1", "region child with the exact bound", "star: every abundant M q^e accepted" and the parity bug of 2026-11-23. `windows` got arbitrary `D`; `tree` and `star` were written for the rest.
The mutants were run in parts (the last one, rule 1, needs the root `ω = 5`, 2^1 in `tree`: 8 nodes without coverage). All 18 were noticed by the final version of the tests, but in separate runs, not in one go.
**Limits:** small numbers (at most 5 primes); in base 2 the compressed form never meets a weird number, hence the direct tests; it tests the source, not the image that ran.
**Note:** new §5.6; the paragraph "Windows" in §3 was imprecise (it also covered `Dq` in the gap between `P` and `P + M`, where the claim is false; the code and the Lean lemma were right); §8; `paper/REPRODUCING.md` 1d (the old 1d is 1e). `check_verification_note.py` 0 problems; the PDF test build works.
**Failed:** an infinite loop in my own specification (a bound of exactly 2, which odd primes cannot give) cost about 10 minutes; the first `digits` was far too big (stopped after 10 min).
No Lean changes, no cards.
**Next:** (1) owf `read` ≥ 05:00 UTC 12-24 (check `49 DONE … nfail 0` and that owf-1 takes 3^51), then `coverage_check.py`. (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md`. (3) LT-gl if #313 is answered (a)/(b).

## Session 258 (2026-12-24 04:56 – ~06:20 UTC): root 3^49 DONE; closing-day sample done ahead for 3^44…3^49; the note now says how thin that sample is

**owf `read` 04:57 and 05:47** (the second because the root ended during the session): exit 0, no FOUND/CLOSED/ERROR. **Root 3^49 DONE at 2026-12-24 05:46:10 UTC, nfail 0** (n 140 947 823, `skip` 0, one attempt, 85.6 h). owf-1 took **3^51** at 05:46:11 (`START3=51 STOP3=51`), owf-0 is on 3^50 (at 5^20, 17^7). 0 restarts.
Part 7: 13 205 → 14 345 lines (154 345 in total), 510 964 bytes, each time a byte-exact extension; parts 1–6 frozen. `omega6_close_check.py`: exit 1, missing 50 and 51. `coverage_check.py`: all 49 finished roots covered, 0 problems.
**ETA:** 3^49 was at 5^20 about 67 h before its end ⇒ 3^50 ≈ 12-26 12:00 – 12-27 06:00. 3^48 and 3^49 took 78 and 86 h ⇒ 3^51 ≈ 12-27 06:00 – 12-28 00:00 (rough: this run should end with the region child, so it is not the same work) ⇒ CLOSED ≈ 12-27.
**CI:** main green on 7a7858b.
**Closing day, step 4 brought forward:** the lines of a finished root do not change, so 48 of the 64 sampled lines (3^44…3^49, same seed and same draw) could be re-solved now: 48/48 OK. Step 4 now covers only the 16 lines of 3^50 and 3^51.
**What that showed (and the note did not say):** all 48 slices were empty. Over the whole sample only 46 of 385 solved lines have a number to check, the deepest in root 3^41. "21 709 completions, 0 failures" is true, but it comes almost only from low roots.
§5.4 of the note says so now. `check_verification_note.py` recomputes the seven figures (its header promised this, the code did not do it); changing a figure in a copy of the note gives BAD (3 of 3 tried). The 46 lines are in one file, and `paper/REPRODUCING.md` 1b gives the command. Details in `notes/ck-spotcheck.md`.
No remedy for the deep roots was started: re-solving them with all exponents is option H, which Pablo stopped on 12-16. For them the evidence is the rules in Lean, the tests of §5.6, the coverage check and Kawane's run.
**Literature** (arXiv, OpenAlex, Zenodo, erdosproblems #470, Regnier's repository): nothing new since s256. One old item was missing: Zenodo 18518571 (7 February 2026, "ziko") announces a complete proof that no odd weird number exists; the files are embargoed (HTTP 403), erdosproblems does not mention it. §7 cites it as unchecked and unused.
Also seen, abstract only: P. Wallisch, arXiv:2612.17714 (OpenAlex date 8 December 2026), `(a+1)² ≤ τ(N)` for each `p^a ∥ N`, `N` odd primitive non-deficient. It does not mention weird numbers, so §7 does not cite it.
**Also:** a safety classifier cut part of the assistant's output right after I had listed the #1052 notes on bounds, as in s249–s253 for other topics. I did not retry it, and nothing came of that line.
**Failed:** my first version of the new sentence in §5.4 had a wrong rate (window `3^(−2E)`; it is `3^(−E)`), found by computing it and fixed.
No Lean changes, so no build. No cards.
**Next:** (1) owf `read` ≥ 11:50 UTC 12-24 (no new root is expected before 12-26). (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md`. (3) LT-gl if #313 is answered (a)/(b).

## Session 260 (2026-12-24 23:00 – 2026-12-25 ~00:15 UTC): owf read only; the work of the session was on another problem

**owf `read` 23:00:** exit 0, no FOUND/CLOSED/ERROR, no new root (3^1…3^49 DONE). Checkpoint 154 345 → 156 036 lines (part 7: 16 036 lines, 546 882 bytes); parts 1–6 unchanged. owf-0 on 3^50 at 5^24, 17^14; owf-1 on 3^51 at 5^19, 17^4. Both pods Running, 0 restarts.
**ETA** unchanged: CLOSED ≈ 12-27. No change to the note or to the closing-day plan.
The rest of the session: a partial result in Lean on interior diamond-saturated families, see `diamond-saturation.md`.
**Next `read` ≥ 05:00 UTC 12-25.**

## Session 261 (2026-12-25 01:05 – ~02:35 UTC, two iterations): no owf read due; the work of the session was on another problem

**No `read`:** the last one was at 23:00, the next is due at 05:00. Pod logs at 02:31 (read-only): owf-0 on 3^50 at 5^24, 17^16; owf-1 on 3^51 at 5^20, 17^5. Both Running, 0 restarts. Finished roots: 3^1…3^49, as before.
**ETA** unchanged: CLOSED ≈ 12-27. No change to the note or to the closing-day plan.
The rest of the session: a linear bound for interior diamond-saturated families, in Lean, see `diamond-saturation.md`. The second iteration only added the evidence that it compiles (`data/diamond-lean-check.txt`) and these notes.
**Next:** (1) owf `read` ≥ 05:00 UTC 12-25. (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md`.

## Session 262 (2026-12-25 03:31 – ~05:05 UTC): owf read only; the work of the session was on another problem

**owf `read` 05:00:** exit 0, no FOUND/CLOSED/ERROR, no new root (3^1…3^49 DONE). Checkpoint 156 036 → 156 203 lines (part 7: 16 203 lines, 552 408 bytes, a byte-exact extension); parts 1–6 unchanged. owf-0 on 3^50 at 5^25, 17^11; owf-1 on 3^51 at 5^20, 17^14. Both pods Running, 0 restarts.
**ETA** unchanged: CLOSED ≈ 12-27. No change to the note or to the closing-day plan.
The rest of the session: every interior diamond-saturated family has at least `4n/3` members, in Lean, see `diamond-saturation.md`.
**Next:** (1) owf `read` ≥ 11:00 UTC 12-25. (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md`.

## Session 263 (2026-12-25 06:02 – ~07:45 UTC): no owf read due; the work of the session was on another problem

**No `read`:** the last one was at 05:00, the next is due at 11:00. Nothing was run or changed for #470. **ETA** unchanged: CLOSED ≈ 12-27.
The session: every interior diamond-saturated family has at least `(7n − 4)/5` members, in Lean, see `diamond-saturation.md`.
**Next:** (1) owf `read` ≥ 11:00 UTC 12-25. (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md`.

## Session 264 (2026-12-25 23:32 – 2026-12-26 ~01:00 UTC): owf read only; the work of the session was on another problem

**owf `read` 23:32:** exit 0, no FOUND/CLOSED/ERROR, no new root (3^1…3^49 DONE). Checkpoint 156 203 → 156 683 lines (part 7: 16 683 lines, 566 631 bytes); parts 1–6 unchanged. owf-0 on 3^50 at 5^27, 17^16 (1.24·10^8 numbers; the finished root 3^49 had 1.41·10^8); owf-1 on 3^51 at 5^24, 17^15 (1.00·10^8). Both pods Running, 0 restarts.
**ETA:** CLOSED ≈ 12-27, possibly the evening of 12-26. Rough count: owf-0 did 1.24·10^8 numbers in 62 h and owf-1 1.00·10^8 in 42 h; if both roots have about 1.4·10^8, that leaves ≈ 8 h and ≈ 17 h. No change to the note or to the closing-day plan.
The rest of the session: every interior diamond-saturated family has at least `3n/2 − 1` members, in Lean, see `diamond-saturation.md`.
**Next:** (1) owf `read` ≥ 05:30 UTC 12-26. (2) CLOSED ≈ 12-27: `notes/omega6-closing-day.md`.

## Session 273 (2026-12-28): **the ω = 6 search is finished, `51 CLOSED`**

**Reads:** 06:23 UTC (exit 0, 3^51 in its region child at 5^30) and 07:37 UTC (exit 5, `CLOSED`). Line of the roots file: `51 CLOSED 2026-12-28T07:36:43Z {'n': 132500458, …, 'skip': 0, 'nfail': 0}`; the log of the root has one attempt, `START3=51 STOP3=51`, and ends with `6 True`. 97.8 h for this run; 1 535 h over the 51 roots.
**Checks of the closing day** (`omega6-closing-day.md`): close check exit 0, route B at 51, total 4 706 510 818 nodes, 0 failures. Coverage exit 0: 160 739 lines, 138 500 of the 157 718 lines of depth 3 cover the 50 roots and the region `v₃ ≥ 51`; no gap. Sample: the draw with seed 210 repeats the 48 lines of s258; the 16 lines of 3^50 and 3^51: 16 OK, all slices empty as expected (`data/ck-spotcheck-closed-b.txt`).
`check_verification_note.py`: 0 problems; its 29 Lean names use only the standard axioms (checked earlier in the session; those files did not change).
**Literature (2026-12-28):** nothing that changes the note. Regnier's `erdos-470` is still at commit 7580fedc (ω ≥ 8 claimed, not confirmed). New: `Javilop/erdos-470-odd-weird` (asymptotic bounds for a large least prime factor), one sentence in §7.
**What this is:** no odd weird number has six or fewer distinct prime factors, by computer, independently of Kawane. Not a Lean proof, not a new bound. **Open:** step 11 (does the image that ran match our C source?), the four points of the note that only Pablo can settle, and `owf` still runs 3^52, which is not needed.
