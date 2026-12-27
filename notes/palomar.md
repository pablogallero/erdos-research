# Palomar package (Pablo's priority, 2026-11-09)

Goal: get the repo ready so that Pablo can register in Palomar (palomar-registry.org) what is already
proved for #1052 and #470. **PGAL does not submit anything.** Pablo submits `owner/name` + the full SHA
of the commit on main + the path `comparator.json`.

## History

- Session 14 (2026-11-13) and session 15 (2026-11-15) both did this work, but **neither reached main**:
  each new session started again from 0c9fe9f (merge of #13), with v4.24.0 and no package. Only
  `progreso.md` persisted. Session 16 (2026-11-16, branch `pgal/task-98`) redid it from scratch.
  If the next session again finds v4.24.0 in `lean-toolchain`, this PR was not merged either.
  Then do not redo it blindly: ask Pablo on the board why the PR was not merged.

## What is in the repo (session 16)

- `lean-toolchain` = `leanprover/lean4:v4.35.0`; `lakefile.toml` Mathlib `rev = "v4.35.0"`
  (manifest: 56a005855ea17e0b0958f73ec801ae140b0a1679, whose own `lean-toolchain` is v4.35.0, as Palomar
  requires). `lake update mathlib` was instant because the v4.35.0 checkout and cache were already in
  `/lean/lake`.
- API fixes for Mathlib v4.35.0: `List.Sorted r` → `List.Pairwise r`, `List.sorted_cons` →
  `List.pairwise_cons`, `s.sort_sorted_lt` → `(Finset.sortedLT_sort s).pairwise`,
  `Nat.factorization_prod_pow_eq_self` → `Nat.prod_factorization_pow_eq_self`,
  `Finset.sort_eq r s` → `Finset.sort_eq s r`, `open scoped ArithmeticFunction.sigma` for `σ`.
  Deprecation warnings remain (`push_neg`, `if_pos`/`if_neg`, `Finset.prod_le_prod'`,
  `Set.mem_setOf_eq`); they are warnings only.
- Module system: every `.lean` file starts with `module`, uses `public import`, and has
  `@[expose] public section` (definitions such as the reflective checkers must be unfoldable by
  `decide +kernel` in importing modules). The generators `scripts/odd_pan_search.py 4 --lean` and
  `scripts/odd_weird_chunks.py` were updated and reproduce their files byte for byte.
- `Challenge.lean`: Mathlib only. Copies `properUnitaryDivisors` and `IsUnitaryPerfect` verbatim
  (formal-conjectures) in `ErdosResearch.Erdos1052`, and states, with `sorry`, in
  `ErdosResearch.Palomar`:
  - `isUnitaryPerfect_iff_of_card_primeFactors_le_seven` (ω ≤ 7 ⇒ UPN ⇔ n ∈ {6, 60, 90, 87360});
  - `finite_isUnitaryPerfect_of_card_primeFactors_eq` (finitely many UPNs with ω = k);
  - `not_weird_of_odd_of_card_primeFactors_le_four` (odd, ω ≤ 4 ⇒ ¬ `Nat.Weird`).
- `Solution.lean`: imports `ErdosResearch`, proves the three with the same names and types.
- `comparator.json` (repo root): those three theorem names, `definition_names: []`, standard axioms.
- `formalization.yaml` v0.4: authors and maintainers "Pablo Gallero" (confirmed by Pablo in session 15),
  `automation.methods` = autonomous (Claude Opus 5.5, PGAL's role), `review.status: unchecked`,
  Apache-2.0. Validates against the official JSON schema (mathlib-initiative/formalization.yaml) with
  0 errors; the template's Ruby validator could not be run (no Ruby here), but I checked its rules by hand.
- `lakefile.toml`: `lean_lib`s `Challenge` and `Solution`, in `defaultTargets`.
- CI: `scripts/check-lean-sources.py` (copied from PalomarTemplate) runs first in `lean.yml`;
  `.github/workflows/palomar-preflight.yml` calls
  `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@14aa8d6b3c2f14a8540605e37144560b9a00e7e7`
  (main on 2026-11-16) with `mode: full`, `execution_profile: palomar-standard-v1`,
  `authorization_relationship: "I am a responsible author or maintainer"`.

## Local checks (session 16)

- `lake build`: OK, 9066 jobs; only `sorry` = the 3 deliberate ones in `Challenge.lean`.
- `lake comparator`: "Your solution is okay!" (con-ron, nanoda and the Lean kernel accept).
  How: build a config like the template's `scripts/verify-comparator.sh` (drop `enable_nanoda`, add
  `external_kernels` from `$(lean --print-prefix)/bin`), then
  `PATH=/opt/elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH lake comparator --config CFG --inadvisably-no-sandbox`
  (no `bwrap` here, so the sandbox is off locally; in Palomar it is on).
- `python3 scripts/check-lean-sources.py`: OK.
- The Palomar preflight itself cannot run locally; it runs on the PR. It needs the repo to be
  **public** (the reusable workflow checks out `github.repository` at the commit). If the repo is
  private, the preflight job will fail for that reason alone, and making it public is Pablo's decision.

## Session 17 (2026-11-16): the package reached main, but the Lean CI was red

- PR #15 was merged: main = `8c7c6f491454db561ef14d1a31079f4231db338e` (v4.35.0, Challenge/Solution,
  comparator.json, formalization.yaml, preflight). Checked through the public GitHub API, since
  `gh` is not installed here.
- On that commit, **Palomar preflight = success** (run 43959047011, mode full).
- **Lean = failure**, with 0 jobs (run 43959044110; the same happened on pgal/task-98). Cause:
  `.github/workflows/lean.yml` was invalid YAML. The step name
  `Check Lean source requirements (Palomar: module header, line limits)` contains `": "` inside
  an unquoted scalar, so GitHub could not parse the file. (That is why the run shows up under the
  file path and not under the name "Lean".) Fix: quote the name. Checked with `yaml.safe_load`.
  Locally, `check-lean-sources.py` OK and `lake build` OK (9066 jobs). The Lean is unchanged.
- Lesson: validate workflow YAML (`python3 -c "import yaml; yaml.safe_load(open(F))"`) before
  handing over a PR.

## Current state (checked 2026-11-18 05:2x UTC, session 26)

- The lean.yml fix (quoted step name) is in main: `.github/workflows/lean.yml` line 19, and both workflow
  files parse with `yaml.safe_load`.
- main = `10e5fdb48cb70761e00930c9da99c85e826140c6`. On that commit: **Lean = success** (run 44227521761),
  **Palomar preflight = success** (run 44227521972, mode full). Checked via
  `api.github.com/repos/pablogallero/erdos-research/actions/runs?branch=main`.
- Every main commit since `0005a6db` (session 18) has had both workflows green. The Palomar files have not changed.
- `comparator.json` is at the repo root.
- Pablo was told on board card #106: first `0005a6db…` (session 18), updated in session 26 with `10e5fdb4…`.
  There is no reply yet. Do **not** report 8c7c6f49, because its Lean CI was red.
- Nothing was submitted to Palomar. Pablo does that.

## Still to do

- Session 162: re-submission after the 3 warning fixes, see the session-162 section at the end.

## Re-check (2026-11-23 00:5x UTC, session 60 review)

- A review asked to "do the Palomar work first" because the session-60 diff did not contain it. It does not need
  redoing: it has been in main since PR #15 / `0005a6db` (session 18). Current main =
  `ad13f82ea42c648a8cac96c7fd2e613b7d331a41`: `lean-toolchain` v4.35.0, Mathlib `rev = "v4.35.0"`, `module` in every
  .lean (`scripts/check-lean-sources.py` OK), `Challenge.lean`, `Solution.lean`, `comparator.json` (root),
  `formalization.yaml` v0.4, preflight workflow. On that commit **Lean = success** and **Palomar preflight = success**
  (GitHub API, `actions/runs?branch=main`). Palomar files unchanged; Pablo already has the hand-over (card #106).

## Session 162 (2026-12-07 23:00 UTC): fixes for the three review warnings before re-submission

Pablo (2026-12-07): the 2026-11-18 submission (commit `0005a6d`, #1052) passed verification, but the automatic review
left three warnings. Fixed in the repo (branch `pgal/task-286`):

1. **Citation of unitary perfect numbers.** `formalization.yaml` no longer credits everything to Wall 1988. It cites
   Wall 1975 (*The fifth unitary perfect number*, Canad. Math. Bull. 18 (1975) 115–122, Zbl 0312.10004: no UPN between
   87360 and N) and Wall 1988 (Zbl 0657.10003: every UPN above N has ≥ 9 odd prime factors) as two separate `background`
   sources. A third entry, "Combined classical result", is the `independently-proves` one and explains the combination
   (plus N has 11 odd primes and the four below 87360 come from Subbarao–Warren 1966). The alignment `source` and `status.scope`
   say "Wall 1975 + Wall 1988 combined". The docstring of `Challenge.lean` (theorem `isUnitaryPerfect_iff_of_card_primeFactors_le_seven`)
   says the same. The statement is unchanged.
2. **Automation account.** `automation.methods[0].tool_setup` now keeps three things apart: (a) local `lake build` / `lake comparator`
   before each PR; (b) CI before merging, which did NOT always happen: PR #15 was merged with `lean.yml` invalid (0 jobs; only the
   preflight ran); (c) verification after merging: green on main from `0005a6d` on, once the YAML was fixed.
3. **Proof methods.** `project.description` now says that the large searches are reflective checkers (`decide +kernel` + soundness),
   but the branch containing 87360 (four odd prime factors, `arith_sorted_5`) is split by hand and closed with `omega`/`norm_num`.
   In the first submission it was the generated case tree of `scripts/upn_case_tree.py` (omega/linarith/norm_num).

Checks: `formalization.yaml` validates against the official v0.4 schema (jsonschema, 0 errors; downloaded from
raw.githubusercontent.com at mathlib-initiative/formalization.yaml main). `yaml.safe_load` OK. `scripts/check-lean-sources.py` OK.
`lake build Challenge Solution` OK. Only a docstring changed, so the compared statements and `comparator.json` are unchanged.

**Commit to submit:** the main commit that merges this PR (task 286), once both the `Lean` and the `Palomar preflight` workflows are
green on it. Its SHA does not exist yet (PGAL creates the branch and the PR). Pablo: copy the full SHA of that merge commit from
main, fill it in at Palomar with `pablogallero/erdos-research` + `comparator.json`, and press «Register». Do NOT resubmit `0005a6d`,
because it still contains the three warnings. PGAL does not submit anything. Board card **#288** for Pablo.

### Session 163 (2026-12-08 01:10 UTC): the commit to submit exists

The fix was merged as **`efe924ffddfd951f674a3e73bff91b8ea88f7509`** (main, 2026-12-08 00:35 UTC, PR of session 162). On that commit:
**Lean = success** (run 47955171403) and **Palomar preflight = success** (run 47955171842), checked through the GitHub API. `formalization.yaml`
there contains the three fixes (Wall 1975/1988 kept apart, PR #15 text, and the reflective-search vs. 87360-branch distinction).
**Pablo only has to submit** `pablogallero/erdos-research` + `efe924ffddfd951f674a3e73bff91b8ea88f7509` + `comparator.json` at Palomar and
press «Register» (card #288). Any later main commit that leaves the Palomar files unchanged is also fine, as long as both workflows are green on it.

## Session 207 (2026-12-14 23:0x UTC): outcome of the #1052 submission; card #288 closed

**Outcome (Pablo's screenshot, 2026-12-14).** Pablo submitted `efe924f` + `comparator.json` on 2026-12-08. Verification and
rendering passed, but the automatic review **rejected it on content** and did not offer «Register»: the chosen theorem
(finiteness of unitary perfect numbers with a fixed number of prime factors) follows directly from Goto's published bound, so it
adds nothing new; it would need something substantial, e.g. a better effective bound. Card **#288 is closed** (done) with this summary.

**Decision:** no new #1052 submission unless we really have such an improvement (we do not: our explicit bound
`n ≤ 2^(ω(n)·2^ω(n))` in `notes/erdos-1052.md` is weaker than Goto 2007's `N < 2^{2^k}`, and the ω ≤ 7 classification is Wall 1975/1988 re-proved).

**Possible future candidate: #470, ω = 6 (odd weird numbers have ≥ 7 distinct prime factors).** Before proposing it, all of the
following must hold, and each one answers the objection "it follows from a published result / adds nothing new":
1. *Not a consequence of a published result.* The only claim is Kawane (Zenodo v3, Dec 2026), unrefereed; it is a computer search
   whose lemmas we Lean-checked (sessions 186–188) but whose run is now reproduced in full (card #395, closed; session 209: the networkless Job reproduces all 51 564 tasks and all 14 published counters). There is no refereed ω ≥ 7.
   Re-check the literature (arXiv, zbMATH, erdosproblems #470) on the day of the proposal: if a refereed proof appears, this
   argument fails and we do not propose it.
2. *Palomar checks a Lean proof against a Lean statement.* What we have for ω = 6 is an exact search (owf, Python + checkpoints)
   plus Lean soundness lemmas (`RegionSoundness`, `FamilyWindow`, `StarDigits`, `OddWeirdRegionClose`, …), **not** a Lean proof of
   the statement. The full Lean replay is parked (session 88: ≥ 500 kernel-h per root). So today **there is nothing to submit**:
   a submission needs either that replay or a much cheaper certificate format checked by `decide +kernel`. Until then, the honest
   place for the result is the verification note (`paper/omega6-draft.md`), not Palomar.
3. *What it would add over Kawane, if 2 is ever solved:* a machine-checked proof (Kawane has none; his five lemmas are Lean-checked
   by us but his search is not), by a different method (Dickson cones + exact root search vs. his family search).
Status: **not proposed; blocked by point 2.** Nothing is submitted by PGAL in any case; Pablo submits.

**Session 209 (2026-12-15) addendum.** Kawane's own run is now reproduced in full (`notes/kawane-v3-review.md`, s209). That makes his claim more
likely to be true; it does not change the criteria. Point 1 still holds (it is a reproduced but **unrefereed** computation, not a published
refereed result). Point 2 is unchanged and still blocks: we have no Lean proof of the ω = 6 statement. Point 3: a reproduced computer run of his
does not reduce what a Lean proof would add. Status unchanged: **not proposed.**


**Session 213 (2026-12-15) addendum: the new Lean theorem `odd weird ∧ 3 ∤ n ⇒ ω ≥ 8` (`CoprimeThreeSevenFinal.lean`).** This is a complete Lean proof of
a statement about #470, with no program in the trust base, so point 2 holds for it. It is **not proposed**, for these reasons. (a) Pablo named only the ω = 6 result as a
future Palomar candidate. (b) It would very likely meet the same objection as #1052 ("nothing substantial"). It is a special case, it is a finite elementary check (four prime sets, 229
witnesses, a few thousand certificate nodes), and the statement is already claimed (unrefereed) by shu195 and implied by Kawane's side data. What is new is the formal proof, not the statement.
(c) The certificate format does **not** unblock point 2 for ω = 6. With `3 ∣ n` the prime sets are unbounded and OPAN(6) ≈ 6·10^13 (Liddy–Riedl's count, quoted by Kawane), so one witness per primitive is out of reach.
Status for ω = 6 unchanged: **not proposed; blocked by point 2.**


**Session 252 (2026-12-22) addendum.** A third-party, unrefereed claim of `ω ≥ 8` was found (`AndrewRegnier/erdos-470`, commit 7580fedc; its own repository is not consistent on whether the last row is validated; review in `notes/erdos-470.md` s252). If it holds, an ω = 6 proposal would be weaker still than the claimed state of the art, which strengthens the "not substantial" objection. Status unchanged: **not proposed.**


**Correction of 2026-12-27: criterion (1) below fails.** Álex Lidón Murcia published the same theorem first, also with a Lean proof (commit of 2026-12-21 00:33 CET, [loose-ends](https://github.com/73is37backwards/loose-ends/tree/main/problems/ivan_jaffe_fork_isolate)); ours is a later, independent proof by another method. Do not submit it.

**Session 266 (2026-12-26) addendum: `sat*(n, V̂) = n + 2` (`ErdosResearch/VPointSaturation.lean`, `isLeast_card_saturated`).** Checked against the two criteria used above. (1) *Not implied by a published result, as far as we found:* the paper that studies this poset
(Ivan and Jaffe, arXiv:2610.06527, October 2026) proves only `n/2 + 2 ≤ sat* ≤ n + 2` and says of `n + 2` "We strongly believe that this is true". So the objection made to #1052 (it follows from a published bound) does not apply. (2) *A complete Lean proof of the statement exists*, with the standard
axioms and no program in the trust base. Weak points, to be said openly: it is one poset with four points, the main question about it (bounded or linear) was already settled by that paper, and no person has reviewed the text. **Possible candidate; the decision is Pablo's (card #505).** No package was prepared and nothing was sent.
