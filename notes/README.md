# Notes

One file per problem or line of attack: the statement, what is known (with references),
what was tried, what failed and why, and the next step. Plain language; Lean goes in
`ErdosResearch/`. State of each line as of session 261 (2026-12-25).

## Where things stand (session 261, 2026-12-25)

- **#470:** the ω = 6 search has finished 3^1 … 3^49 with no odd weird number and nothing left open (`nfail` 0). Two roots are missing. From the pod logs at 02:31 UTC: 3^50 is at 5^24, 17^16 and 3^51 at 5^20, 17^5; both workers run, 0 restarts.
  Expected end ≈ 2026-12-27. The verification note is written except for the figures that depend on the end. The last checkpoint copy is from 12-24 23:00.
- **#307:** reconnaissance done in session 247. No search: other groups are on it and success is very unlikely (`erdos-307.md`).
- **Session 261 worked on** interior diamond-saturated families, because #470 only has to wait and must not share the CPU. Result: at least `9n/8` members, in Lean (`data/diamond-lean-check.txt`).
- **What failed:** a SAT search for families with only `n + c` members (none; the reason became the proof). The conjecture `2n − c` is still open.
  The first review of the session rejected it: nothing in the change showed that the new Lean file compiles, since the default build leaves it out.
- **Next:** (1) `sh scripts/owf-queue.sh read` from 05:00 UTC on 12-25, then about every 6 h. (2) When the search ends: `omega6-closing-day.md`. (3) Card #505 (what to do with the diamond results) waits for Pablo.
  (4) Meanwhile: a better constant than `9/8` ("Next steps" in `diamond-saturation.md`).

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

- `diamond-saturation.md`: the saturation number of the diamond (a 2026 theorem). **Complete Lean proof**; submitting it is Pablo's decision. Also, in Lean, the bound `9n/8` on the half of the conjecture that is still open (prose draft: `paper/diamond-interior-draft.md`), with data and sharper conjectures.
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
