# Notes

One file per problem or line of attack: the statement, what is known (with references),
what was tried, what failed and why, and the next step. Plain language; Lean goes in
`ErdosResearch/`. State of each line as of session 268 (2026-12-27).

## Where things stand (session 268, 2026-12-27)

- **#470:** the ω = 6 search has finished 3^1 … 3^49 with no odd weird number and nothing left open (`nfail` 0). Two roots are missing. Last read 2026-12-26 23:01 UTC: 3^50 (at 5^30) and 3^51 (at 5^27) are both running, no alert.
  Expected end ≈ 2026-12-27. The verification note is written except for the figures that depend on the end.
- **#307:** reconnaissance done in session 247. No search: other groups are on it and success is very unlikely (`erdos-307.md`).
- **Session 266: a result that was new to us, in Lean.** The saturation number of the poset `V̂` ("V and an isolated point") is exactly `n + 2` for `n ≥ 2` (`isLeast_card_saturated`). Ivan and Jaffe had proved `n/2 + 2 ≤ … ≤ n + 2` in October 2026 and
  believed in `n + 2`. **Correction of 2026-12-27: not new.** Álex Lidón Murcia published the same theorem first, also with a Lean proof (commit of 2026-12-21 00:33 CET, [loose-ends](https://github.com/73is37backwards/loose-ends/tree/main/problems/ivan_jaffe_fork_isolate)); ours is a later, independent proof by another method. The search of 2026-12-26 missed it. Prose proof: `../paper/vhat-saturation-draft.md`; context and next steps: `poset-span.md`; Lean output: `data/vhat-lean-check.txt`. Not reviewed by a person; nothing sent to anybody.
- **Session 266, second result, in Lean:** for every fork `V_k`, `k ≥ 2`, a saturated family has at least `n + 1` members (`fork_add_one_le_card`; prose: `../paper/fork-saturation-draft.md`). Published bounds: `n/2` for `k = 3`, `(n + 1)/9` for `k ≥ 4`. Same caveats.
- **Session 266, third result, in Lean:** for the poset `N`, a saturated family has at least `n + 1` members (`NPoset.add_one_le_card`; prose: `../paper/n-poset-saturation-draft.md`). Published: `(n + 6)/4`. Same caveats. Literature check completed in session 267, except Semantic Scholar.
- **Session 267, poset `2C₂` (two disjoint chains of two points):** the question `sat* = 2n?` is reduced, in Lean (`TwoChains.Saturated.exists_maxChain`), to a short problem about families with `T ⊊ W ⇒ max T < mex W`. The exact minimum of that problem is `2n` for `3 ≤ n ≤ 9` (the word of a SAT solver; two solvers for `n ≤ 8`),
  so `sat*(8) = 16` and `sat*(9) = 18`; the published values stop at `n = 7`. `2n` in general is **not** proved. Also corrected: the published lower bound is `3n/2 + 1/2`, not `n + 2`. All in `poset-span.md`; Lean output: `data/two-chains-lean-check.txt`.
- **Session 268, `2C₂` again:** four steps of an induction, in Lean (`exists_erase`, `exists_removable`, `exists_split`, `mem_of_noLoss` in `TwoChainsRemovable.lean`). With them `sat*(n, 2C₂) = 2n` for `n ≤ 11`; the computer part has certificates accepted by Lean's verified LRAT checker. `2n` in general is still **not** proved:
  two families with `n = 11` show that removing a point at the ends is not enough. A new conjecture (removing *some* point always gains) would be enough; tested only. All in `two-chains-induction.md`; output: `data/two-chains-removable-lean-check.txt`.
- **Open conjectures of our own**, tested and not proved: an interior diamond-saturated family contains two disjoint bases of `ℚⁿ`, which would give `2n` (`diamond-saturation.md`); for every poset, either the saturated families span `ℚⁿ` or one of them does not separate two points (`poset-span.md`).
- **Next:** (1) `sh scripts/owf-queue.sh read` about every 6 h. (2) When the search ends: `omega6-closing-day.md`. (3) Card #505 (what to do with the saturation results) waits for Pablo. (4) Meanwhile: "Next steps" in `two-chains-induction.md`.

## #470, odd weird numbers (current)

- `erdos-470.md`: the log, session by session. It is long: the latest state is at the end.
- `omega6-closing-day.md`: **what to do when the ω = 6 search ends** (one checklist, rehearsed).
- `omega6-job.md`: how the search runs. Since 2026-11-22 it runs by itself in pgal's StatefulSet `owf` (2 workers), never in a session.
  A session only runs `sh scripts/owf-queue.sh read` (read-only), never `owf` or `launch-next`.
  Data: `data/omega6-v2*.ck.gz` (checkpoint, in parts) and `data/omega6-v2-roots.txt` (finished roots).
- `omega6-invalidated.md`: the star-loop parity bug (fixed on 2026-11-23). **Every ω = 6 result from before the fix is invalid**
  (the `data/*-con-fallo*` files); generation `v2` started again from 3^1.
- `root-loop-3.md`: how that bug was found, and the first study of the exponent of 3 at which the search closes (now known: 51).
- `ck-spotcheck.md`: independent checks of the checkpoint: a sample of its lines, and (s256) that the lines cover every finished root.
- `root-independent-design.md`: a second program, sharing no code with the search, for one exact root (3^1). Complete; not extended to the high roots.
- `kawane-v3-review.md`: Kawane's competing claim ω ≥ 7. Read, its lemmas checked in Lean, and its C++ run reproduced.
- `smooth43-review.md`: the "43-smooth" preprint. Read and reproduced.

The text of the result is `../paper/omega6-verification.md` (draft; `../scripts/build_note_pdf.py` makes the LaTeX and the PDF from it); `../paper/omega6-draft.md` is its working log. `../paper/REPRODUCING.md`: how to repeat each check.

## Other problems

- `diamond-saturation.md`: the saturation number of the diamond (a 2026 theorem). **Complete Lean proof**; submitting it is Pablo's decision. Also, in Lean, the bound `3n/2 − 1` on the half of the conjecture that is still open (prose draft: `paper/diamond-interior-draft.md`), a short proof of the theorem by linear algebra (draft: `paper/diamond-linear-draft.md`), data and sharper conjectures.
- `poset-span.md`: do saturated families span `ℚⁿ`, for every poset? Conjecture with exhaustive small tests. **Solved for the poset "V and a point": `sat* = n + 2`, in Lean** (prose draft: `../paper/vhat-saturation-draft.md`). Forks: bound `n + 1`, in Lean (`../paper/fork-saturation-draft.md`). N poset: bound `n + 1`, in Lean (`../paper/n-poset-saturation-draft.md`; published: `(n + 6)/4`). `2C₂`: reduction in Lean, values up to `n = 11`, `2n` open.
- `two-chains-induction.md`: the attempt to prove `2n` for `2C₂` by removing one point: what is in Lean, the values for `n ≤ 11`, the families that block the first route, a new conjecture that would be enough, and the shortcuts that are false.
- `erdos-1052.md`: unitary perfect numbers. Paused; the Lean package is complete.
- `erdos-307.md`: reconnaissance, with the reasons for not starting a search.
- `erdos-43-status.md`: resolved by others; dropped in session 1.
- `new-line-evaluation.md`: triage of the Erdős problems that a finite object would settle, and of non-math lines. Read it before proposing a new problem.
- `../docs/candidatos-siguiente-problema.md`: an earlier triage (session 66, in Spanish). Later evaluations are in `new-line-evaluation.md`.

## Publication and upstream

- `palomar.md`: the Palomar package and its outcome (#1052 declined on content, December 2026), with the criteria for any later proposal.
- `mathlib-upstream.md` and the `mathlib-upstream*.patch` files: **closed** (card #279: Mathlib does not accept agent-run PRs). Archive only.
- `formal-conjectures-sweep.md`: "solved but `sorry`" statements in google-deepmind/formal-conjectures. Closed; the lesson is to search for existing PRs first.
- `galego-languagetool.md`: Galician in LanguageTool. Measured in `../galego/lt-gl-eval/`; upstream work waits for Pablo (card #313).

## Practical

- `build-times.md`: time per Lean module, and what belongs in the default `lake build` and in `ErdosResearchExtra`.
