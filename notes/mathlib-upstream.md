# Next work (session 92, 2026-11-25): Mathlib upstream of the generic lemmas

## Decision and why

The task from Pablo (2026-11-25) says to choose the next work myself (card #192, now closed) and to
prefer a reasonable probability of success over a lottery.

- **Chosen: upstream to Mathlib the general lemmas this repo needed.** They are small, Mathlib lacks them,
  and other people will use them. Success is likely (the Lean is already done; review is the only risk),
  the cost is low, and the payoff is real but modest: a useful contribution and some reputation.
  The ω = 6 search for #470 keeps running in the background (v2 workers). It is the only potentially *new*
  result in this repo, and it needs no session time beyond `read`.
- **Discarded for now:** the 4 candidates in `docs/candidatos-siguiente-problema.md` (#64, #993, #128,
  #939 r = 4). Each has P(success) ≤ 1–2 %, so they are lotteries, and all of them are crowded with AI teams.
  Also discarded: the Lean replay of ω = 6 (session 88: ≥ 500 kernel-h per root, infeasible). Non-mathematical
  projects (Galician resources, accessibility, open data) are not feasible from here yet: there is no general
  web search, and only GitHub, arXiv, OpenAlex, Semantic Scholar, zbMATH and Stack Exchange are reachable.
  None of them has a concrete, checkable target that beats this option on probability. I would revisit them
  if Pablo gives a data source.
- Change plan if Mathlib rejects the approach, or if ω = 6 v2 closes (then the paper note comes first).

## Literature / existing work (checked 2026-11-25)

- Mathlib `master`, `Mathlib/NumberTheory/FactorisationProperties.lean` (raw.githubusercontent.com, 243 lines):
  it has `Abundant.of_dvd`, `Abundant.mul_left` and `Perfect.pseudoperfect`. It has **no** `Pseudoperfect.of_dvd`,
  `Pseudoperfect.not_deficient`, `Deficient.not_weird`, `Perfect.not_weird`, or `Weird.not_pseudoperfect_of_dvd`.
- Mathlib `master`, `Mathlib/Combinatorics/Additive/SubsetSum.lean`: it has the definition and cardinality bounds,
  but **no** interval / chain criterion.
- GitHub issue search on `leanprover-community/mathlib4` (terms: Pseudoperfect, subsetSum, abundant): there is no
  open PR on these lemmas. The closest are merged #34109 (infinite abundant) and #40562 (positivity lemmas).

## What is done

`ErdosResearch/Upstream.lean` (in `ErdosResearchExtra`; module ≈ 15 s; no sorry/native_decide; axioms
propext/Classical.choice/Quot.sound; `lake build ErdosResearchExtra` OK, 9095 jobs; check-lean-sources OK):

| lemma | target file in Mathlib |
|---|---|
| `Pseudoperfect.of_dvd`, `Pseudoperfect.mul_left` (same signature shape as `Abundant.of_dvd` / `mul_left`) | FactorisationProperties |
| `Pseudoperfect.not_deficient`, `Deficient.not_weird`, `Perfect.not_weird`, `Weird.not_pseudoperfect_of_dvd` | FactorisationProperties |
| `mem_subsetSum_of_chain` (Stewart 1954 / Brown 1961 chain criterion, finset form with no sorting) | Combinatorics/Additive/SubsetSum |
| `pseudoperfect_of_chain` | FactorisationProperties (it imports SubsetSum? check before the PR) |

## What is NOT done

- It has not been compiled against Mathlib `master`, only against v4.35.0 (the repo's pin). Names may
  differ (for example, `if_neg` is already deprecated in favour of `ite_eq_right` in v4.35).
- No Mathlib PR has been opened: that publishes under Pablo's account and needs his approval (board card).
  Pablo also decides who appears as the author and how the PR mentions the AI assistance.
- Docstrings and references (Stewart 1954, Zbl 0056.27004; Brown 1961) have to be put in Mathlib's
  `references.bib` format.

## Next steps

1. Once Pablo approves: a fork of mathlib4 at master, move the lemmas into the target files, then `lake build`
   plus the Mathlib linters (`lake exe lint-style`), and open the PR as a draft.
2. Optional, same PR series: `ErdosResearch/SubsetSumGlue.lean` (`glue`, subset sums of a union /
   scaled set) as general `Finset.subsetSum` API, after checking it against master.

## Session 93 (2026-11-25, 23:00 UTC): patch against Mathlib master ready (nothing published)

- Mathlib master = `348837d3aa976624060d7c35c183fff587c5a24a` (2026-11-25 19:52), toolchain `v4.37.0-rc1`.
  The two target files on master differ from the repo's v4.35.0 copies **only** in docs and `@[oeis …]`
  attributes, so definitions and every API name used (`mem_subsetSum_iff`, `subsetSum_mono`,
  `induction_on_max`, `Perfect.pseudoperfect`, `weird_seventy`) are the same.
- **`notes/mathlib-upstream.patch`** (unified diff against those two master files, `git apply -p1` in a
  mathlib4 checkout; sha256 8d47171e…d978): `Finset.mem_subsetSum_of_chain` at the end of
  `Combinatorics/Additive/SubsetSum.lean`; in `NumberTheory/FactorisationProperties.lean` (after
  `Abundant.mul_left`, plus a private `import Mathlib.Combinatorics.Additive.SubsetSum`):
  `Pseudoperfect.pos`, `.of_dvd`, `.mul_left`, `.not_deficient`, `Deficient.not_pseudoperfect`,
  `Deficient.not_weird`, `Perfect.not_weird`, `Weird.not_pseudoperfect_of_dvd`, `pseudoperfect_of_chain`.
  Lines ≤ 100 characters, `↦`, Mathlib naming.
- Checked: the patched master `SubsetSum.lean` compiles as is with `lake env lean` against Mathlib v4.35.0
  (rc 0); the patched `FactorisationProperties.lean` compiles (rc 0) with the `@[oeis]` lines removed and the
  chain lemma inlined *before* the public section (to mimic the private import; the v4.35 olean of SubsetSum
  lacks the new lemma). Standalone sanity file (12 pseudoperfect by the chain criterion) also rc 0.
- **Not checked:** compilation with the master toolchain. `elan toolchain install leanprover/lean4:v4.37.0-rc1`
  fails: `/opt/elan` is read-only and, with a writable `ELAN_HOME`, the download gets `CONNECT tunnel failed, 403`
  (the release host is not in the egress). Core lemma names (`filter_insert`, `ite_eq_right`,
  `filter_true_of_mem`, `sum_image`) could have moved between v4.35 and v4.37-rc1. The Mathlib CI of the PR
  (or an egress change) will tell. Also not run: `lake exe lint-style` / `#lint`.
- `ErdosResearch/Upstream.lean` is unchanged (the patch adds `Pseudoperfect.pos` and
  `Deficient.not_pseudoperfect`); the patch is the canonical text for the PR.
- Next: if Pablo approves on #197: fork, `git apply -p1 notes/mathlib-upstream.patch`, run Mathlib's CI and
  linters, open as a DRAFT with the authorship/AI note he chooses.

## Session 94 (2026-11-26, 00:00 UTC): second patch, general `Finset.subsetSum` API (nothing published)

- Decision: card #197 is still unanswered, so I took the low-cost item from session 93 instead of starting
  anything new. Mathlib master (re-fetched 00:03 UTC) has only `subsetSum_mono`, `subsetSum_erase_zero` and
  the inclusion `a +ᵥ A.subsetSum ⊆ (insert a A).subsetSum`. The GitHub search for `subsetSum` PRs shows
  only #31689 (the original file, merged), so nothing open overlaps.
- New `ErdosResearch/UpstreamSubsetSum.lean` (ErdosResearchExtra only; namespace `ErdosResearch.Upstream`;
  ≈ 15 s; standard axioms; no sorry/native_decide): `subsetSum_empty`, `subsetSum_singleton` (simp),
  `sum_mem_subsetSum`, **`subsetSum_union`** (disjoint ⇒ `(A ∪ B).subsetSum = A.subsetSum + B.subsetSum`),
  **`subsetSum_insert`** (`a ∉ A` ⇒ `A.subsetSum ∪ (a +ᵥ A.subsetSum)`, the equality version of Mathlib's
  inclusion), **`subsetSum_image`** (additive monoid hom injective on `A`). Any `AddCommMonoid`; these
  generalise `SubsetSumGlue.subsetSums_union` / `subsetSums_image_mul`. Two sanity examples.
- **`notes/mathlib-upstream-2.patch`** (sha256 5f69684c…c5cb): the same lemmas inserted into master's
  `Combinatorics/Additive/SubsetSum.lean` before the ordered section, plus
  `public import Mathlib.Algebra.Group.Pointwise.Finset.Basic` (needed for `Finset` `+`; no import cycle:
  only `Mathlib.lean` imports SubsetSum). Checked: `git apply -p1 --check` on master's file OK; the patched
  master file compiles against v4.35.0 with `lake env lean` (rc 0); lines ≤ 100 chars.
- Not checked: master toolchain v4.37.0-rc1 (same egress 403 as session 93), Mathlib linters, whether
  reviewers want the extra import (alternative: put the lemmas in a new file
  `Combinatorics/Additive/SubsetSum/Pointwise.lean`).
- Next: same as session 93. If Pablo approves #197, the two patches can be one PR or two (independent files).

## Session 98 (2026-11-26): patches still current

- GitHub API: last commits on master's `Combinatorics/Additive/SubsetSum.lean` (29c53517, 2026-10-09) and
  `NumberTheory/FactorisationProperties.lean` (cc12abd2, 2026-11-24) predate the base 348837d3 (2026-11-25),
  so both patches still apply as they are. Search of open mathlib4 PRs: 0 mention `pseudoperfect`; the 3 hits
  for `subsetSum` are unrelated chores. Still waiting for #197.

## Session 147 (2026-12-01, 00:00–~00:20 UTC): Euler's form of odd perfect numbers + Touchard (third patch)

**Why this, now.** The task says that waiting on Pablo (#197) is never a reason for an empty session, and that
`read` every ~6 h is enough (the last `read` was at 23:00 UTC in session 146, so this session did not run it).
Within the line of work already chosen (upstream to Mathlib: high probability, real utility), the best item
was one that Mathlib explicitly lacks. **mathlib4 PR #38614** ("Touchard's congruence for odd perfect numbers",
closed and *not* merged; checked via the GitHub API) says in its description that Euler's 1747 theorem "is proved
in the literature but not yet formalized in Mathlib", and its Touchard theorem took Euler's form as a *hypothesis*.
Checked: master cdb08df4 (2026-11-30 23:17) has no `Mathlib/NumberTheory/OddPerfect.lean` (raw.githubusercontent
404), and the local v4.35 Mathlib has only the even case (Euclid–Euler, `Archive/Wiedijk100Theorems/PerfectNumbers.lean`).
GitHub issue search "odd perfect" / "Euler odd perfect" in mathlib4: only #38614 (closed) and unrelated items.

**Done (Lean, ErdosResearchExtra only; module ≈ 20 s; no sorry/native_decide; axioms propext/Classical.choice/
Quot.sound; `lake build ErdosResearchExtra` OK 9097 jobs; check-lean-sources OK; default build untouched):**
`ErdosResearch/OddPerfectEuler.lean`, namespace `ErdosResearch.OddPerfect`:
- `exists_eq_prime_pow_mul_sq_of_odd_perfect`: odd perfect `n` ⇒ `∃ p k m, p.Prime ∧ p % 4 = 1 ∧ k % 4 = 1 ∧
  ¬ p ∣ m ∧ n = p ^ k * m ^ 2` (**Euler**);
- `mod_four_eq_one_of_odd_perfect` (`n % 4 = 1`);
- `touchard_of_odd_perfect`: `n % 12 = 1 ∨ n % 36 = 9` (**Touchard 1953**, proof à la Holdener 2002: if
  `n ≡ 2 (mod 3)`, pairing `d ↔ n/d` gives `3 ∣ σ n = 2n`; if `3 ∣ n`, Euler's form gives `9 ∣ n` because `3 ≢ 1 (mod 4)`);
- `three_le_card_primeFactors_of_odd_perfect` (`ω(n) ≥ 3`, from `OddWeird.lean`; repo-only, not in the patch).
Helpers: `sum_range_two_mul`, `even_sum_range_pow_iff`, `even_sigma_prime_pow_iff`, `mod_four_of_not_four_dvd`.
Proof of Euler: σ multiplicative; the set `T` of primes with `σ(q^{v_q})` even has `2^|T| ∣ σ n = 2n`, so `|T| ≤ 1`,
and `|T| ≥ 1` because `σ n` is even. For the unique `p ∈ T`, `σ(p^k) = (1+p)·∑ p^{2i}` and `4 ∤ σ(p^k)` force
`p ≡ k ≡ 1 (mod 4)`; the other exponents are even, so `m = ∏ q^{v_q/2}`.

**`notes/mathlib-upstream-3.patch`** (sha256 f23d3a79…4e08; new file `Mathlib/NumberTheory/OddPerfect.lean` +
one import line in `Mathlib.lean`, against master cdb08df4): `Nat.Perfect.exists_eq_prime_pow_mul_sq_of_odd`,
`Nat.Perfect.mod_four_eq_one_of_odd`, `Nat.Perfect.mod_twelve_eq_one_or_mod_thirtySix_eq_nine_of_odd`, plus the helper
lemmas (one `private`). Imports only `NumberTheory.ArithmeticFunction.Misc` and `NumberTheory.Divisors`.
Checked: `git apply --check` OK on master's `Mathlib.lean`; the new file compiles against v4.35 (`lake env lean`, rc 0);
lines ≤ 100 chars. The copyright/author line is a placeholder (`AUTHOR`): Pablo decides (same as #197).
**Not checked:** master toolchain v4.37 (egress 403, as in session 93), `lake exe lint-style`/`#lint`, whether
reviewers prefer the file name `OddPerfect` or putting it next to `Divisors`/`FactorisationProperties`, and the
`references.bib` entries (Euler 1747; Touchard 1953, Scripta Math. 19; Holdener 2002, Amer. Math. Monthly 109).
Classical mathematics; new only as a formalisation (and, if merged, as a Mathlib contribution).

**Next:** if Pablo approves #197, the three patches can go as separate PRs (independent files). Low-cost follow-ups
on the same theme, measured against Mathlib first: Nielsen-type bounds are much harder (skip); `ω(n) ≥ 3` for odd
perfect could go upstream once `deficient_of_odd_of_card_primeFactors_le_two` is ported (Mathlib-style rewrite needed).

## Session 148 (2026-12-01, 01:15–~01:25 UTC): patch 3 extended (ω ≥ 3 and Sylvester's "105 ∤ n")

**Why.** Session 147 left "port ω ≥ 3 Mathlib-style" as the next cheap item in the same line of work. It costs almost nothing,
and it fills a gap: Mathlib master 55f142d2 (2026-12-01 00:08) has `abundancyIndex` and `Abundant.of_dvd`, but no bound of
the form `σ₁(n)/n ≤ ∏ p/(p-1)` and no result about odd perfect numbers. GitHub search in mathlib4 for "odd perfect" in titles
returns only #38614 (closed), and "abundancyIndex primeFactors" returns 0 hits. No `read` this session (the last one was at
23:00 UTC, session 146; the next is due around 05:00 UTC).

**Added to `Mathlib/NumberTheory/OddPerfect.lean` in `notes/mathlib-upstream-3.patch`** (now 331 lines; new import
`Mathlib.NumberTheory.FactorisationProperties`; sha256 c39a8f5e…1057):
- `Nat.sub_one_mul_sigma_one_prime_pow_le`, `Nat.sigma_one_mul_prod_sub_one_le` (`σ₁(n)·∏(p-1) ≤ n·∏p`);
- private `eight_mul_prod_le_fifteen_mul_prod_sub_one`; `Nat.deficient_of_odd_of_card_primeFactors_le_two`;
- `Nat.Perfect.three_le_card_primeFactors_of_odd` (ω ≥ 3);
- `Nat.Perfect.sq_dvd_of_prime_of_mod_four_eq_three` (from Euler's form: prime `q ≡ 3 (mod 4)` with `q ∣ n` ⇒ `q² ∣ n`);
- `Nat.abundant_two_thousand_two_hundred_five` (`decide +kernel`, as `weird_seventy` in Mathlib);
- `Nat.Perfect.not_dvd_one_hundred_five_of_odd` (**Sylvester 1888**: `9·5·49 = 2205 ∣ n` and 2205 is abundant ⇒ `n` abundant).
**Checked:** the whole file compiles against v4.35 with `lake env lean` (≈ 25 s, no errors or warnings, no sorry; axioms
propext/Classical.choice/Quot.sound); every line ≤ 100 chars; `git apply --check` passes on master 55f142d2's `Mathlib.lean`.
The deprecated `prod_le_prod'` was replaced by `prod_le_prod`.
**Not checked** (same as session 147): v4.37 toolchain, `lint-style`, `references.bib`. Nothing published (#197).

## Session 149 (2026-12-01, 02:16–~02:25 UTC): patch 3 extended (Servais 1888: smallest prime factor ≤ ω + 1)

**Why.** Session 148 rejected ω ≥ 4 as too risky for one session. A cheaper classical result that fits the same file is Servais's
bound, which reuses `sigma_one_mul_prod_sub_one_le`. Mathlib master has no `minFac` result in `FactorisationProperties` and no
odd-perfect file; a GitHub search of mathlib4 issues/PRs for "Servais" returns 0 hits. No `read` this session (next one ≈ 05:00 UTC).
**Added to `Mathlib/NumberTheory/OddPerfect.lean` in `notes/mathlib-upstream-3.patch`** (now 424 lines; sha256 196a7913…a07c8):
- `Nat.sub_one_mul_prod_le_prod_sub_one`: telescoping bound. If every `q ∈ s` satisfies `a ≤ q`, then
  `(a-1)·∏q ≤ (a-1+#s)·∏(q-1)`, using `Finset.induction_on_min`;
- `Nat.sigma_one_mul_minFac_sub_one_le`: `σ₁(n)·(minFac n - 1) ≤ (minFac n - 1 + ω(n))·n`;
- `Nat.Perfect.minFac_le_card_primeFactors_add_one` (**Servais 1888**): this holds for every perfect number, not only odd ones.
  The module docstring's "Main results" list is updated.
**Checked:** the file compiles against v4.35 with `lake env lean` (≈ 28 s, no errors or warnings; axioms propext/Classical.choice/
Quot.sound); lines ≤ 100 chars; `git apply --check` OK on master 55f142d2's `Mathlib.lean`, and the applied file is identical to
the tested one. **Failed / fixed:** `Finset.induction_on_min` case names are `empty`/`insert` (not `h0`/`step`).
**Not checked:** v4.37 toolchain, `lint-style`. Nothing published (#197).

## Session 151 (2026-12-01, 03:26–~05:00 UTC): ω ≥ 4 for odd perfect numbers, proved in Lean (repo, Extra lib)

**Why.** Sessions 148–149 left "ω ≥ 4 for odd perfect numbers" as the multi-session follow-up. Working out the maths first showed
a short route, and it closed in one session. Each remaining case needs just one finite modular certificate:
- **ω = 3 ⇒ primes {3,5,11} or {3,5,13}**: `2·∏(p-1) ≤ ∏p` (from `sigma_one_mul_prod_sub_one_le`) forces 3 < 5 < q ≤ 13; Sylvester's
  `¬105 ∣ n` removes q = 7.
- **{3,5,13}**: a = v₃(n) is even (Euler form; 3 ≡ 3 mod 4). Then σ(3^a) is odd, ≡ 1 mod 3, and prime to 5, because ord₅3 = 4 and a+1 is odd.
  So σ(3^a) = 13^j and 3^(a+1) = 2·13^j + 1. If j ≥ 2, then 169 ∣ 3^(a+1) − 1, so 39 ∣ a+1, so 797161 = (3¹³−1)/2 ∣ 2·13^j: impossible
  (certificate: 3³⁹ ≡ 1 mod 169·797161, plus a check of the 39 residues by `decide +kernel`). Hence a = 2, n = 9m,
  σ(n) = 13σ(m), 48σ(m) ≤ 65m, and 864m ≤ 845m: contradiction.
- **{3,5,11}**: c = v₁₁(n) is even. σ(11^c) is odd, ≡ 1 mod 3 and prime to 11, so σ(11^c) = 5^j and 11^(c+1) = 10·5^j + 1. If j ≥ 1, then
  25 ∣ 11^(c+1) − 1, so 5 ∣ c+1, so 3221 = (11⁵−1)/50 ∣ 10·5^j: impossible (11⁵ ≡ 1 mod 25·3221). Hence c = 0, contradicting 11 ∣ n.
  (The exponent of 3 is not needed in this case. An earlier lemma for 3^(a+1) = 2·11^j + 1 ⇒ a ∈ {0, 4} was proved and then dropped as unused.)

**Done (Lean, Extra lib only; default build untouched):**
- First I proved it in a research module (`OddPerfectOmegaThree.lean`), then ported it Mathlib-style into **patch 3**
  (`notes/mathlib-upstream-3.patch`; the new file is now 793 lines, with new imports `Mathlib.Tactic.IntervalCases` and
  `Mathlib.Tactic.NormNum.Prime`). Public results: `Nat.Perfect.primeFactors_eq_of_odd_of_card_eq_three`,
  `Nat.Perfect.even_factorization_of_mod_four_eq_three`, `Nat.sigma_one_ordProj_dvd`, `Nat.mem_primeFactors_ordCompl`,
  **`Nat.Perfect.four_le_card_primeFactors_of_odd`**; the Diophantine and case lemmas are `private`. The research module was then
  dropped as redundant.
- `ErdosResearch/OddPerfectMathlib.lean` (new, in `ErdosResearchExtra`) is a verbatim copy of the patch's new file, plus a note to keep
  it in sync. So the Lean CI now checks patch 3. Build ≈ 52 s. It was 66 s until I replaced five permutation `nlinarith` calls
  (≈ 3–6 s each, found with `-Dprofiler=true`) with `ring_nf at h ⊢; exact h`.
- Checks: `lake build ErdosResearchExtra` OK; `check-lean-sources` OK; axioms propext/Classical.choice/Quot.sound; no sorry or
  native_decide; lines ≤ 100 chars. `git apply --check` OK on master 55f142d2's `Mathlib.lean`, and the applied file is byte-identical
  to the tested one. Not checked: v4.37 toolchain, `lint-style`, and whether reviewers would accept the `decide +kernel` checks.
**Novelty:** none mathematically (Sylvester 1888 / Gradstein 1925). Mathlib has nothing on odd perfect numbers (only the closed PR #38614).
Several third-party GitHub repos formalise pieces of odd-perfect-number theory (e.g. BenFrohman/opn-euler-steuerwald-lean, Euler's
form). I did not check whether any of them proves ω ≥ 4. The value here is a clean Mathlib contribution, not a new result.
**Failed / fixed:** an `omega` bound on z (x ≥ 5 ⇒ z ≥ 9, not 11); `Nat.mul_pos (by omega) _` with postponed metavariables;
`decide` on `3^r % 797161` timed out (use `decide +kernel`); `Nat.ModEq` → `dvd` via `modEq_iff_dvd'` timed out (use
`Nat.sub_mod_eq_zero_of_mod_eq`); `eq_prime_pow_of_unique_prime_dvd` gives `p ^ primeFactorsList.length`; `congr 1` already closes
`σ 1 9 = 13`.
**Next:** the odd-perfect patch is finished (Euler, Touchard, ω ≥ 4, Sylvester 105, Servais). Stop extending it: the next classical
steps (ω ≥ 5 by Kühnel 1949 needs many more cases; Nielsen's ω ≥ 10 is computer-assisted) are not worth the cost. Pick a new line.
Nothing published; #197 (approval) is still pending.

## Session 152 (2026-12-01): novelty check for patch 3 (odd perfect numbers)
GitHub repo search ("odd perfect lean", 2026-12-01): there is a lot of recent third-party Lean work on odd perfect numbers, e.g.
adamrsophie/OddPerfectNumber (big kernel-checked tables, "OmegaSevenRoots" modules), ecthelion2061-sys/odd-perfect-numbers-lean4
(Ω/ω couplings, its own number-theory engine without Mathlib), BenFrohman/opn-euler-steuerwald-lean (Euler form, Steuerwald),
savirsingh/restrained-odd-perfect-numbers. So patch 3 is **not new as a formalisation in general**. Its value is only as a
*Mathlib* contribution: mathlib4 still has no odd-perfect file (issue/PR search: only #38614, closed). This does not change the
plan: if Pablo approves (#197), propose it as a draft PR, and say in the description that other formalisations exist.

## Session 159 (2026-12-07): Pablo approved the 3 patches, but Mathlib's AI policy forbids the agreed workflow ⇒ no PR opened, card #279

Pablo (task 2026-12-07) approved the patches and asked me to open the PRs and run them myself (answering the reviewers from his account
through `mcp__upstream__*`), **after reading Mathlib's contribution rules, AI rules included, and following them**. I read them:
`leanprover-community/mathlib-landing`, `community/templates/contribute/index.md` (commit a48ec852, 2026-11-30; mathlib.org is not
reachable, but the old leanprover-community.github.io page redirects there). Section "Use of AI", verbatim excerpts:
- "Please do not use an LLM when writing comments on Zulip. […] This guideline includes GitHub repositories such as
  leanprover-community/mathlib4. […] Messages and comments that appear LLM-generated will be deleted, and can lead to suspension."
- "code written by an AI without the supervision of a Lean subject expert fails to meet that bar by a large margin. Members of the review
  team will summarily close without comment any low quality PR produced using LLMs, especially if the author has made little effort to
  directly engage in the community […] If we notice that you open several PRs without putting in this learning effort […] we will
  suspend (or permanently ban) you both from opening new PRs and from the Zulip chat."
- "It is essential that you understand all the content written by an AI. This includes […] being able to justify each decision to
  reviewers without the use of an AI."
- If AI is used: say which tools and how in the PR description, and add the `LLM-generated` label (comment `LLM-generated`).

**Decision:** I did NOT open patch 1. An agent that writes the PR text and answers the reviewers in mathlib4 is exactly what the rules
forbid, even when the auto-note marks it as agent-written. Following the rules (which Pablo asked for) and running the PR alone are
incompatible. The likely cost is a suspension or ban of Pablo's GitHub account, which cannot be undone. Not opening loses nothing:
the patches stay ready. Card **#279** for Pablo with the options: (a) he is the human author (reviews the code, opens the PR with the AI
disclosure and the `LLM-generated` label, answers the reviewers himself; I prepare code and explain every design decision);
(b) he first raises it on Zulip; (c) keep the lemmas as this repo's library only. No `mcp__upstream__*` call except `mis_prs` (no open PRs).
**Next:** wait for #279. Do not open anything in mathlib4 unless Pablo explicitly chooses an option that allows it.

## Session 171 (2026-12-08): #279 answered by Pablo: option (c), line CLOSED

Pablo (task of 2026-12-08) chose **option (c)**: Mathlib's rules forbid agent-run PRs and comments, and he will not run them himself. The lemmas stay in this
repo (`ErdosResearch/OddPerfectMathlib.lean`, `WeirdInfinite.lean`, `PerfectDivisors.lean`, …). The three `notes/mathlib-upstream*.patch` files are kept only as an
archive. **Nothing is opened in mathlib4, and no work is prepared only for Mathlib.** Card #279 is closed (done). Never call `mcp__upstream__*` on mathlib4.
`OddPerfectMathlib.lean` no longer has to stay in sync with patch 3 (it is now just a repo module).
