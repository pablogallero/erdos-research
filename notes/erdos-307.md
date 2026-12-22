# Erdős #307 (Barbeau 1976): reconnaissance (session 247, 2026-12-21)

**Task (Pablo, 2026-12-21 20:43, «que le dé al 307»):** 2–3 sessions of reconnaissance (forum, literature, check that nobody
is attacking it, the reduction, what is known, 2–3 search strategies with costs); then pick one and search; everything in Lean.
Honesty clause: if it makes no sense (already solved or out of reach), say so and propose an alternative (#848, #672).

**Verdict after one session: do NOT start a search on #307.** The task's premises do not hold:
(a) a large group is working on it right now: V. Bonfioli with Claude, plus I. O. Bado, J. A. Royce, Y. Qiao and H. Wang. They have about 150 Lean files, |P ∪ Q| ≥ 60 machine-checked and
level 61 partly closed. (b) Two independent heuristics put the expected number of solutions at about 10^−88 · log X. A finite search is a
lottery with no realistic odds, and lower-bound increments are already produced by people with much more CPU.
The two alternatives Pablo named are no better (see the end). Recommendation and alternatives: last section.

## Statement and sources read (all fetched 2026-12-21)

Do there exist finite sets of primes P, Q with (Σ_{p∈P} 1/p)(Σ_{q∈Q} 1/q) = 1? (Barbeau, J. Rec. Math. 9 (1976/77) 30; [ErGr80] p. 38.)
- erdosproblems.com/307 (status "verifiable"; teorth `problems.yaml` last update 2025-09-09) and its forum thread (6 comments, posting suspended):
  only Cambie's coprime examples, the remark that P determines Q via a factorisation, and a rejected AI "proof". The page links
  MathOverflow 320838 (2019; one answer pointing back to Erdős–Graham and to Barbeau/Johnson's semiprime Egyptian fractions).
- google-deepmind/formal-conjectures `FormalConjectures/ErdosProblems/307.lean` (main, 2026-12-21): `erdos_307` still open; the
  **coprime variant with 1 ∉ P ∪ Q is SOLVED (2026)**, with |Q| = 5 and |P| = 968, found and formalised by AI agents (Claude) in a project run by D. Phillips
  (Palomar entry PALOMAR-2026-11-26-000045). `erdos_307.barrier` (≥ 59 primes, ∏P ≥ 2·10^56) and `erdos_307.barrier_sixty`
  (≥ 60 primes) carry `formal_proof` links to github.com/ElVec1o/erdos307.
- **github.com/ElVec1o/erdos307** (README v1.78.4, last commit 2026-12-17; paper on Zenodo, concept DOI 10.5281/zenodo.20684626):
  "On the equation n″ = n and Erdős Problem #307", V. Bonfioli, written with substantial help from Claude. Contents, as claimed there (I did not re-check them):
  - #307 ⇔ the arithmetic derivative has a 2-cycle a′ = b, b′ = a with a ≠ b. This is Ufnarovski–Åhlander's **Conjecture 4** (J. Integer Seq. 6 (2003),
    Art. 03.3.4), so it has been open in a second literature since 2003. Kovič 2012 (JIS 15, 12.3.8) Prop. 18 is flagged as an invalid inference.
  - Rigidity (Lean: `Rigidity.lean`, `rigidity_coprime`, `solution_structure`); barrier |P ∪ Q| ≥ 59 and min(∏P, ∏Q) ≥ 2.09·10^56 (Lean, no
    `native_decide`); |P ∪ Q| ≥ 60 (Lean, over 49 961 supports; the README says kernel `decide`, while the formal-conjectures entry cites an older `native_decide` version); ≥ 61 and min > 5.89·10^58 (computer-assisted; its Lean
    version assumes one hypothesis, `StageAList`). Level 61 is **not** closed, but large parts are done (every prime ≤ 167 present; each side has
    14–47 primes; largest prime > 10^8; …), with runs of up to 3.6·10^11 candidates per split.
  - One member with 2 primes ⇒ |P ∪ Q| ≥ 1418 (H. Wang); with 3 ⇒ ≥ 211; with 4 ⇒ ≥ 66. Mod-4 law, Lyapunov criterion and its refutation above
    mass 2, density-zero results, "no-go" results (everywhere locally soluble, so no local obstruction exists).
  - Heuristic: expected count ≈ f(1)·log X with f(1) ≈ **10^−88** under explicit independence assumptions (`code/rate_model.rs`).
- arXiv (`all:"arithmetic derivative"`, newest first): nothing newer on 2-cycles besides the Zenodo work (2610.26490 is about Pasten's
  derivatives; 2605.21518 is about primary pseudoperfect numbers).

⇒ The premise «nobody is attacking it / no systematic search on the forum» is false. The work is on GitHub and Zenodo, not on the forum.

## The reduction (checked by hand; it is not new)

Let x = ∏P, y = ∏Q, A = Σ_{p∈P} x/p, B = Σ_{q∈Q} y/q (all primes distinct inside each set). Then the equation is AB = xy.
For p ∈ P, every term x/p′ with p′ ≠ p is ≡ 0 (mod p) and x/p ≢ 0 (mod p), so p ∤ A. Hence gcd(A, x) = 1 (x is squarefree), and likewise gcd(B, y) = 1.
From AB = xy: A | xy and gcd(A, x) = 1 ⇒ A | y; likewise B | x; then AB = xy forces **A = y and B = x**. Consequences: P ∩ Q = ∅ (a common r would divide
x and y = A); s := Σ_P 1/p = y/x, so Σ_Q 1/q = 1/s, Σ_{P∪Q} 1/r = s + 1/s ≥ 2 (≥ 59 primes, since the first 58 reciprocals sum to < 2 and the first 59 to 2.00235);
s ≠ 1 (Σ 1/p = 1 is impossible for distinct primes).
The same argument works for **pairwise coprime** sets (each element's cofactor is coprime to it); e.g. ({1,5},{2,3}): A = 5 + 1 = 6 = ∏Q, B = 3 + 2 = 5 = ∏P.
**Arithmetic-derivative form:** for squarefree n, n′ = Σ_{p|n} n/p. So a solution is exactly a pair of squarefree x, y > 1 with x′ = y and y′ = x.
(The general 2-cycle statement needs Ufnarovski–Åhlander's lemma that 2-cycle members are squarefree.)
**Lean (session 247): `ErdosResearch/Erdos307Rigidity.lean`** (Extra lib; ~30 s with the Mathlib load; axioms propext/choice/Quot.sound only):
`coprime_num` (gcd(num S, ∏S) = 1 for a set of primes), `rigidity` (num P = ∏Q ∧ num Q = ∏P ∧ Disjoint P Q),
`solution_iff` (the equation ⇔ the two identities, i.e. the arithmetic-derivative 2-cycle form), `two_le_sum_inv_union` (Σ_{P∪Q} 1/r ≥ 2),
plus a `decide` sanity check on Cambie's ({1,5},{2,3}). Here `num S = Σ_{p∈S} ∏_{r∈S∖{p}} r`. Bonfioli's public `Rigidity.lean` proves the same
rigidity. Ours is a short independent check, so the statements in this note do not rest on someone else's code.

## Heuristic size (own, independent of Bonfioli's model)

`scripts/erdos307/heuristic_rankin.py` (pure arithmetic, ~30 s). Model: a disjoint pair (P, Q) solves the two exact equations f(P) = ∏Q,
f(Q) = ∏P with "probability" ≈ 1/(∏P·∏Q). A solution needs σ(P) + σ(Q) ≥ 2. Total weight W(M) = Σ_{S ⊆ primes ≤ M, σ(S) ≥ 2} ∏_{p∈S} 2/p (each prime
is in P, in Q or in neither). Rankin: W(M) ≤ e^{−2t} ∏_{p≤M}(1 + 2e^{t/p}/p) for every t.
Output: W(M) / ∏_{p≤M}(1 + 2/p) ≤ **10^−88.4** (best t ≈ 1200). The smallest admissible support (first 59 primes) alone weighs 10^−95.2.
Since ∏_{p≤M}(1 + 2/p) ≈ c·(log M)² (an over-count: the magnitude coupling ∏Q ≈ σ(P)·∏P removes one log M), the expected number of solutions
with all primes ≤ M is about 10^−90±5 · (log M)^{1 or 2}. Expecting one solution needs log M ≳ 10^44, i.e. primes with at least ~10^43 digits.
This agrees with Bonfioli's 10^−88. **Any search we can run (say all primes below e^(10^4)) has a success probability of about 10^−80 or less.** (Heuristics like this cannot prove
nonexistence, and the true answer may come from structure rather than randomness. But no structured family is known, and Bonfioli's no-go results
exclude the usual local and algebraic routes.)

## Strategies considered (with cost) and why none is worth starting

| # | strategy | cost | expected value |
|---|---|---|---|
| S1 | "P = many small primes, Q forced": enumerate P, factor f(P) (≥ 57 digits by the barrier, ECM/SIQS), test f(Q) = ∏P | one factorisation of ≥ 57 digits per candidate P, and 2^60 ≈ 10^18 splits of the first 60 primes alone; owf holds both CPUs until ≈ 12-26 | success ≈ 10^−88 per log-unit: a lottery |
| S2 | raise the lower bound (close level 61, then 62) by exact search | weeks of CPU at least: their level-61 splits used 10^10–10^11 candidates each and it is still open; Bonfioli, Bado, Royce, Qiao and Wang are on it | we would very likely be second; the value is marginal (61 → 62, when the heuristic puts the first solution at primes with ≳ 10^43 digits) |
| S3 | Lean-formalise their computer-assisted parts (`StageAList` of level 60, level-61 branches) | 2–5 sessions | verification of third-party work, like Kawane. Modest value: they are formalising it themselves (Qiao, Bonfioli) |
| S4 | prove nonexistence | needs a new idea; known local/algebraic routes are excluded | lottery |

## Pablo's alternatives, re-checked today

- **#848** (ab + 1 never squarefree, 7 mod 25): Sawhney proved it for large N. The explicit threshold went from exp(1958) (Tao/GPT) to N₀ = 2.64·10^17 (Sothanaphan/GPT-5.4,
  Mar 2026, "close to optimal with current proof structure"). Closing [small N, 2.64·10^17] is not a computation: it is an exact maximum-set problem in that range,
  so a better explicit analytic argument would be needed first. A claimed small-N verification (≤ 10^7) was judged likely incorrect on the forum. Crowded, research-grade, unknown odds ⇒ no.
- **#672** (products of APs are never powers): proved for 4 ≤ k ≤ 34 (Győry–Hajdu–Pintér). The page was edited **2026-12-21** to list "a project [that] claims to prove a
  negative answer for all k ≥ 4". Extending k needs modular methods (Frey curves, Magma-scale computations), which we cannot carry into Lean ⇒ no.
- Fresh pass over the entries in teorth `problems.yaml` (status verifiable/falsifiable/decidable) that sessions 184–185 had not read: 107 (Erdős–Szekeres, $500),
  114, 701 (Chvátal), 723 (projective plane of order 12), 835 (proof claimed for k ≠ p − 1), 982, 1020 (Erdős matching conjecture), 1041 (51 posts),
  1082 (22 posts), 1160 (proof claimed). All are famous, crowded or claimed ⇒ none taken. With s184–s185 this covers **every** entry with those statuses.

## Recommendation (session 247)

1. #470 stays the priority: owf CLOSED ≈ 12-26, then the verification note (`paper/omega6-verification.md`). Unchanged.
2. Drop #307 as a search target. If Pablo still wants something on it, the only niche with a positive (modest) expected value is S3 (kernel-checking their level-60
   step), and I would ask before starting, because it duplicates their own ongoing formalisation.
3. No other Erdős problem is a good bet: the reachable ones are being worked by AI-assisted groups with much more CPU (s184, s185, s243 and today).
   The line with real-world value is still **LanguageTool-gl (card #313)**: before/after false-alarm measurement on Galician corpora, with huggingface.co now reachable.
   It needs Pablo's (a)/(b) answer, because the fixes would go to languagetool-org.

*(Session 248: sanity check of the heuristic by hand. The product of the first 59 primes is ≈ 10^113 and there are 2^59 ≈ 10^17.8 splits (P, Q), so the smallest support weighs ≈ 10^−95, as the script says. Verdict unchanged.)*
