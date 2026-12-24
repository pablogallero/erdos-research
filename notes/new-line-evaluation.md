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

## Graph-theory falsifiable entries (session 185, 2026-12-10): triage DONE, all rejected

Read from the erdosproblems.com pages and forum threads (2026-12-10).

| # | short | state (page + forum) | verdict |
|---|---|---|---|
| 23 | C5-like graphs bipartite after n² deletions | BCL21 1.064n²; 1 person "working on" | flag-algebra territory ⇒ no |
| 64 | cycle of length 2^k, min degree 3 ($1000) | LiMo20 for large degree; forum: cubic bipartite counterexample needs ≥ 64 vertices (search ≈ 1.85·10^10 nodes) | crowded, heavy CPU ⇒ no |
| 128 | triangle from dense halves ($250) | Razborov 27/1024; forum SRG/blow-up searches | flag algebras ⇒ no |
| 149 | strong chromatic index 5Δ²/4 | 1.772Δ²; Δ ≤ 4 settled | needs new ideas ⇒ no |
| 151 | clique transversal τ ≤ n − H(n) | forum: SAT to n ≤ 22, then proof for n ≤ 39 | done by others ⇒ no |
| 167 | Tuza | Haxell 66/23 | famous, no finite route ⇒ no |
| 583 | Erdős–Gallai path decomposition | many classes; forum checks to n = 11 with deciders | crowded ⇒ no |
| 617 | balanced r-colourings of K_{r²+1} | 7 proof claims, 7 people "working on" | crowded ⇒ no |
| 628 | Erdős–Lovász Tihany | forum double-critical census k = 6, 7 | crowded ⇒ no |
| 743 | Gyárfás tree packing | GuMa90 n ≤ 11; forum: n = 12 (220 core-h, one implementation) | n = 13 is far beyond our 2 shared CPUs ⇒ no |
| 993 | unimodality of trees' independence polynomials | forum: exhaustive n ≤ 32 (1.1·10^11 trees) | crowded ⇒ no |

**Conclusion:** the recommendation of session 184 is confirmed. Erdős problems are not a source for a new line for us now: the reachable
bounded computations are already done by AI-assisted groups, usually with far more CPU.

### Galician open data without upstream PRs (session 185)

Reachability from the sandbox (2026-12-10, `curl`): huggingface.co, abertos.xunta.gal, datos.gob.es, dumps.wikimedia.org, wikidata, tatoeba, OPUS,
universaldependencies.org, ilg.usc.gal, academia.gal, portaldaspalabras.gal, corpus.cesga.gal all give **HTTP 000**. Only GitHub works
(proxectonos/*, UniversalDependencies/UD_Galician-TreeGal and UD_Galician-CTG). Proxecto Nós already publishes corpora, language models, ASR/TTS
and evaluation toolkits. ⇒ no self-contained Galician resource with clear marginal value. The only non-math line still worth it is LanguageTool-gl
(card #313, needs Pablo's answer). UD Galician could serve as a third gold corpus for that evaluation if #313 is (a)/(b).

## Session 243 (2026-12-21): egress re-check after the contest

Pablo (12-21): the contest is delivered and normal sessions resume. Before starting a new line I re-checked the sources that had blocked the options above (`curl`, 10 s timeout):
- **Now reachable:** huggingface.co (200; it was 000 on 12-10), pypi.org, export.arxiv.org, api.openalex.org, erdosproblems.com; api.semanticscholar.org answers 429 (rate limited).
- **Still 000:** wikidata, dumps.wikimedia.org, abertos.xunta.gal, datos.gob.es, tatoeba, OPUS, universaldependencies.org, oeis.org, zbmath.org, codeberg, gitlab, doi.org, web.archive.org, core.ac.uk.

**What this changes:** little. The verdict on Galician open data (s185) was about marginal value, not only about access: Proxecto Nós already publishes corpora, models and evaluation sets, and HF is where they are.
The one real gain is for LanguageTool-gl (card #313): if Pablo answers (a) or (b), HF gives more edited Galician text for the before/after false-alarm measurement, besides the two corpora already used.
Also looked at today: **#825** (abundancy bound for weird numbers, solved by Larsen 2026-01-31 with a circle-method argument). Formalising it would be a real target, but the forum shows others already on it
(KStar "working on formalising", Aristotle runs, Larsen's own system), and circle-method formalisation is heavy ⇒ not for us.
**Decision:** no new line opened today. #313 is still unanswered, and no other option scored better than in s184–s185. Sessions until owf is CLOSED (≈ 12-26) stay short: the `read` every ~6 h and the note. Revisit when the note is closed,
or earlier if Pablo answers #313.

## Session 247 (2026-12-21): #307 (Pablo's pick), #848, #672 and the remaining verifiable/falsifiable entries

Pablo (12-21 20:43) chose **#307** as the next problem, with an honesty clause. Reconnaissance in `notes/erdos-307.md`. Verdict: **do not search**.
A large group is active on it: Bonfioli with Claude, plus Bado, Royce, Qiao and Wang (≈150 Lean files, ≥ 60 primes machine-checked, level 61 partly closed, last commit 12-17).
The coprime variant without 1 was solved by Phillips's agents (Palomar). The heuristic expected count is ≈ 10^−88·log X: Bonfioli's model, and our own Rankin bound
(`scripts/erdos307/heuristic_rankin.py`) gives ≤ 10^−88.4·∏(1+2/p).
Pablo's alternatives: **#848**: the finite gap is [small N, 2.64·10^17] after the GPT-5.4 explicit-threshold work, so it is an analytic problem and not a computation; crowded.
**#672**: page edited 12-21 with a claimed proof for all k ≥ 4; modular methods. Both ⇒ no.
Also read today the entries with status verifiable/falsifiable/decidable that s184–s185 had skipped (107, 114, 701, 723, 835, 982, 1020, 1041, 1082, 1160): all famous, crowded or claimed.
**With s184–s185 this exhausts every Erdős entry with those statuses.** Lean done anyway (cheap, and it backs the note): `ErdosResearch/Erdos307Rigidity.lean` (Extra).
Recommendation unchanged since s184: close #470; then LanguageTool-gl if #313 is answered (a)/(b).

## Session 255 (2026-12-23): three more options, all rejected

- **Audit of wrong statements in google-deepmind/formal-conjectures** (its CONTRIBUTING file asks for such reports). Rejected: about 3 000 open issues and PRs, most of the recent ones from agents, and many people already file these reports. One more automated stream would cost the maintainers more than it gives. It also needs Pablo's CLA.
- **Extending OEIS counts with our enumeration code** (data read from the GitHub mirror `oeis/oeisdata`; oeis.org is still unreachable). Rejected on size: A287728 (odd primitive abundant numbers by number of prime factors with multiplicity) is known up to a(8) = 3 475 842 606 319 962, and
  A295369 (squarefree primitive abundant) up to a(7) = 12 566 567 699. The next terms are far beyond 2 CPUs.
- **A retry in `leanprover/lean-action`'s `install_elan.sh`** (its `curl` has none; no issue about it found). Not proposed: we have never seen the log of our three CI failures, so the cause is an inference (s254). Reconsider if a log confirms it.

## Session 259 (2026-12-24): a line outside the Erdős list, chosen and finished

Pablo left the choice open (open problem, new result or useful tool). While the ω = 6 search runs by itself, the session looked at:

- **The "1000+ theorems" list** (1000-plus.github.io). **Rejected.** Of 1200 entries, 949 have no Lean entry, but that means "nothing recorded in the list", not "never formalised":
  of the candidates checked, Tverberg, Baranyai, Erdős–Gallai, polygonal numbers and Bondareva–Shapley already exist in other Lean repositories, and Sion is in Mathlib. Only Kirchberger had nothing.
  A Mathlib maintainer also said in November (PR 46631, Brooks' theorem) that such results can now be produced by a language model within the hour and are not worth linking. Three pull requests to the list are still unanswered.
- **`leanprover/lean-eval`** (the benchmark of the Lean FRO). **Chosen.** 390 problems with a formal statement fixed by a third party, 86 of them unsolved in the results of 2026-12-24; agents may submit.
  Problem taken: `ivan_jaffe_diamond_saturation`, added on 2026-12-17. Result: proved, see `diamond-saturation.md`.
  Others that looked approachable: Suk (Erdős–Szekeres convex polygon, about 7 pages, probably the next easiest), Beke–Janzer, Ma–Shen–Xie, Reiher's clique density theorem. None of them has been studied in detail.

**Lesson for the next evaluation:** search Zenodo as well as arXiv before calling anything new. The classification of the extremal families looked open in the paper of Ivan and Jaffe, but a Zenodo preprint of 2026-11-29 already claims it.
