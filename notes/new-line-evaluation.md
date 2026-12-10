# New line of work: evaluation (session 184, 2026-12-10)

Why: the ω = 6 line (#470) is close to saturated while owf runs (only `read` + side checks are left), #313 (LanguageTool-gl) waits on Pablo,
and Mathlib is closed. Rule: write the evaluation down before writing any code.

## Source used

`teorth/erdosproblems` `data/problems.yaml` (fetched 2026-12-10 from raw.githubusercontent.com; not stored in the repo). Status counts:
1086 open + 54 open (Lean), 15 "decidable" + 1 "decidable (Lean)", 18 "verifiable", 56 "falsifiable" + 2 "falsifiable (Lean)".
"Decidable" (= known for all sufficiently large parameters, so a finite check would settle it) looks like the best fit for compute + Lean,
so I read those pages first.

## Decidable problems read (erdosproblems.com pages, 2026-12-10)

| # | statement (short) | why it is "decidable" | verdict |
|---|---|---|---|
| 19 | Erdős–Faber–Lovász, χ = n ($500) | KKKMO21, large n; Hindman n < 10 | threshold ineffective/astronomical ⇒ lottery |
| 475 | valid orderings of A ⊆ F_p* | four ranges, all "sufficiently large p" | small p brute force is easy but does not close anything; thresholds ineffective |
| 506 | minimum number of circles, n ≤ 393 | Elliott/Purdy–Smith for n > 393 | continuous extremal geometry, no finite search ⇒ no |
| 551 | R(C_k, K_n) = (k−1)(n−1)+1 | KLS21, large n | Ramsey computations explode beyond tiny n ⇒ no |
| 556 | R_3(C_n) ≤ 4n − 3 | KSS05 / BeSk09, large n | same ⇒ no |
| 580 | EFLS tree conjecture | Zhao11, large n | ineffective ⇒ no |
| 742 | Murty–Plesník, diameter-2-critical ≤ n²/4 | Füredi92, large n | ineffective ⇒ no |
| 848 | ab+1 never squarefree, 7 mod 25 | Sawhney, large N | 48 forum posts (crowded); small-N checks do not close it |

**Conclusion:** none of the "decidable" problems is closable with our compute: each one would first need an effective threshold, which is research-grade
work with an unknown outcome. Rejected as lotteries.

## Verifiable / falsifiable, number theory (first pass, same session)

| # | short | state of the art (from the page) | verdict |
|---|---|---|---|
| 7 | odd covering system ($25) | BBMST22, HoNi19 | needs a new idea, not a search ⇒ lottery |
| 137, 364, 366 | powerful consecutive products / triples / 2-full + 3-full | OEIS: none < 7.38e28 / < 1e22 | extending these searches needs massive CPU and closes nothing ⇒ no |
| 242 | Erdős–Straus | verified ≤ 1e18 [MiDu25] | no |
| 287, 307 | unit fraction gaps / ∑1/p·∑1/q = 1 | open, no finite route | lottery |
| 375, 458 | Grimm / lcm of primes | Grimm ≤ 1.9e10; Legendre-type | no |
| 398 | Brocard | none < 1e9 (OEIS); larger searches published | no |
| 488 | density of multiples | counterexamples already in comments | settled in practice |
| 647 | m + τ(m) ($44) | a search only finds an example, a lottery | no |
| 672 | products of APs ≠ powers | k ≤ 34, Bennett–Siksek large k | needs Diophantine machinery ⇒ no |
| 677, 850 | lcm / Erdős–Woods | finiteness via Thue–Siegel; no finite route | no |
| 699 | gcd of binomials, prime ≥ i | j ≤ 3i/2 proved (GPT 5.6/Price), active forum (3 people "currently working on") | crowded ⇒ no |
| 779 | P + p prime | verified n ≤ 1000; only PRP evidence, heavy CPU | low value ⇒ no |

**Conclusion of the first pass:** no number-theory "verifiable/falsifiable" entry gives a reachable *closing* result for us; the bounded computations
are either far beyond what has been published or crowded by active forum work. Erdős problems are a poor source for a new line right now:
the reachable ones are being worked by many AI-assisted groups (see also `notes/formal-conjectures-sweep.md`).

## Next step (not started)

If Erdős problems are tried again: graph-theory falsifiable entries (#23, 64, 128, 149, 151, 167, 583, 617, 628, 743, 993) were not read. Keep only those where a
*bounded* computation gives a publishable partial result (e.g. extending a verified range) that nobody reported in the last 6 months (forum + arXiv/OpenAlex check),
with low CPU (owf has priority on the node). Number theory entries first (our tooling is there). Budget: one session for the triage, then pick at most one.

Recommendation (session 184): stop looking for a new Erdős problem. Better value per session: (1) LanguageTool-gl once #313 is answered (real users, measurable
before/after); (2) if #313 is (c): a self-contained open-data/Galician resource in this repo that needs no upstream PR (evaluate the data sources reachable through
the egress first); (3) the ω = 6 note, if Pablo answers #329 with "write it".
