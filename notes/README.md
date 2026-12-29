# Notes

One file per problem or line of attack: the statement, what is known (with references),
what was tried, what failed and why, and the next step. Plain language; Lean goes in
`ErdosResearch/`. State of each line as of session 273 (2026-12-28).

## Where things stand (session 273, 2026-12-28)

- **#470: the ω = 6 search is finished: `51 CLOSED` on 2026-12-28 at 07:36:43 UTC.** 51 runs, 4 706 510 818 nodes, 0 failures, no odd weird number with `ω ≤ 6`. The close check passes (route B), and a separate program confirms from the checkpoint alone that every case is covered.
  It is a check by computer of Kawane's claim `ω ≥ 7`, not a new result and not a Lean proof. The verification note `../paper/omega6-verification.md` is complete, with PDF; nothing has been sent or uploaded. Closing-day steps 1–10 are done; step 11 (repeat root 3^1 with a program built from the repository) needs Pablo's OK.
- **#307:** reconnaissance done in session 247. No search: other groups are on it and success is very unlikely (`erdos-307.md`).
- **Session 266: a result that was new to us, in Lean.** The saturation number of the poset `V̂` ("V and an isolated point") is exactly `n + 2` for `n ≥ 2` (`isLeast_card_saturated`). Ivan and Jaffe had proved `n/2 + 2 ≤ … ≤ n + 2` in October 2026 and
  believed in `n + 2`. **Correction of 2026-12-27: not new.** Álex Lidón Murcia published the same theorem first, also with a Lean proof (commit of 2026-12-21 00:33 CET, [loose-ends](https://github.com/73is37backwards/loose-ends/tree/main/problems/ivan_jaffe_fork_isolate)); ours is a later, independent proof by another method. The search of 2026-12-26 missed it. Prose proof: `../paper/vhat-saturation-draft.md`; context and next steps: `poset-span.md`; Lean output: `data/vhat-lean-check.txt`. Not reviewed by a person; nothing sent to anybody.
- **Session 266, second result, in Lean:** for every fork `V_k`, `k ≥ 2`, a saturated family has at least `n + 1` members (`fork_add_one_le_card`; prose: `../paper/fork-saturation-draft.md`). Published bounds: `n/2` for `k = 3`, `(n + 1)/9` for `k ≥ 4`. Same caveats.
- **Session 266, third result, in Lean:** for the poset `N`, a saturated family has at least `n + 1` members (`NPoset.add_one_le_card`; prose: `../paper/n-poset-saturation-draft.md`). Published: `(n + 6)/4`. Same caveats. Literature check completed in session 267, except Semantic Scholar.
- **Session 267, poset `2C₂` (two disjoint chains of two points):** the question `sat* = 2n?` is reduced, in Lean (`TwoChains.Saturated.exists_maxChain`), to a short problem about families with `T ⊊ W ⇒ max T < mex W`. The exact minimum of that problem is `2n` for `3 ≤ n ≤ 9` (the word of a SAT solver; two solvers for `n ≤ 8`),
  so `sat*(8) = 16` and `sat*(9) = 18`; the published values stop at `n = 7`. `2n` in general is **not** proved. Also corrected: the published lower bound is `3n/2 + 1/2`, not `n + 2`. All in `poset-span.md`; Lean output: `data/two-chains-lean-check.txt`.
- **Session 268, `2C₂` again:** four steps of an induction, in Lean (`exists_erase`, `exists_removable`, `exists_split`, `mem_of_noLoss` in `TwoChainsRemovable.lean`). With them `sat*(n, 2C₂) = 2n` for `n ≤ 11`; the computer part has certificates accepted by Lean's verified LRAT checker. `2n` in general is still **not** proved:
  two families with `n = 11` show that removing a point at the ends is not enough. A new conjecture (removing *some* point always gains) would be enough; tested only. All in `two-chains-induction.md`; output: `data/two-chains-removable-lean-check.txt`.
- **Session 269, `2C₂`, a rank conjecture:** give each member `G` the vector `Σ (e_u − e_g)`, `g = mex G`, over the later points `u` of `G`; these vectors seem to have rank `n − 1` always, and that would give `sat*(n, 2C₂) = 2n`. Checked on every maximal family for `n ≤ 6` and on samples up to `n = 15`; **not proved**. It allows a weight for each point `u`; with weights that also depend on `g` it is false for `n = 6`.
  A simpler form, also open: one edge `{g, u}` for each member, with `u` chosen by one order of priority on the points, connects `[n]`.
  In Lean (`TwoChainsRank.lean`): the conjecture is enough, the case where the function has its least or greatest value at the first point, a lemma on the members through a point, and a swap lemma (`b ∈ G`, `a ∉ G`, `a < b` ⇒ some member has `a` and not `b`). All in `two-chains-rank.md`; output: `data/two-chains-rank-check.txt`.
- **Session 270, `2C₂`, cut the ground set in two:** new conjecture, the best open step now. After a point `c`, the members on each side can be completed to maximal families on `[c]` and on `(c, n]`; the conjecture says that for some `c` these two have together fewer members. That gives `sat*(n, 2C₂) = 2n` by induction. **Not proved.** It holds in every test, also on 200 new families with `n = 11` of the kind that killed the earlier conjectures (two of them need least completions).
  In Lean (`TwoChainsCut.lean`): the conjecture is enough, the completions on both sides with the count, the case of one crossing member, and a case without induction: if every member crosses one cut, there are at least `n − 1`. Also a weaker form of the rank conjecture, about partitions: in Lean for three classes, true for all families with `n ≤ 7` (solver). A smaller goal, also open, would already improve the published bound: `sat*(n, 2C₂) ≥ 5n/3 − O(1)`. All in `two-chains-cut.md`; output: `data/two-chains-cut-check.txt`.
- **Session 271, `2C₂`: a better lower bound, proved in Lean from the definition** (`TwoChains.Saturated.card_ge`): `sat*(n, 2C₂) ≥ (50n + 14)/33`. Published: `3n/2 + 1/2` (Martin and Veldt); no better one found on 2026-12-28. No conjecture is used. The proof reads each member `G` as the edge `{mex G, max G − 1}` of a graph and shows that components with only one edge are rare.
  It replaces the "smaller goal" of session 270. `2n` is still open. Proof, tests, next steps: `two-chains-bound.md`; prose draft: `../paper/two-chains-bound-draft.md`; output: `data/two-chains-bound-check.txt`. Not reviewed by a person; nothing sent to anybody.
- **Session 272, `2C₂`: no new bound; a form of the conjecture that allows induction.** A *system* is a pair of families, one that blocks sets from above and one from below; the conjecture is that it has at least `n − 1` sets, which gives `sat*(n, 2C₂) = 2n`. No counterexample for `n ≤ 11` (solver; `n = 9, 10, 11` by induction). In Lean (`TwoChainsSystem.lean`): it implies `2n`, and systems stay systems when the last point, or with one exception the last but one, is taken out.
  By hand: true if a certain space has dimension at most 1, and strong conditions on a smallest counterexample. These conditions alone, without counting, close `n ≤ 9` but not `n = 10`; together with the number of sets they also close `n = 10` and `n = 11`. All in `two-chains-system.md`, with an error of this session that must not be repeated (taking out a point inside); output: `data/two-chains-system-check.txt`.
- **Session 273, `2C₂`: the bound is now `sat*(n, 2C₂) ≥ (5n + 1)/3`, proved in Lean from the definition** (`TwoChains.Saturated.five_mul_card_le`, `TwoChainsMixed.lean`). It replaces `(50n + 14)/33` with a shorter proof. Published: `3n/2 + 1/2`; no better one found on 2026-12-28. `2n` is still open.
  New and more important for `2n`: two statements that each give `2n` for every `n`, both **tested, not proved**. The *good-set statement* is a claim about a few sets (exhaustive for `N ≤ 6`). The *degree conjecture* says that a certain signed count of chains is `±1` (about 2 900 systems, `N ≤ 7`), as in Sperner's lemma. All in `two-chains-mixed.md`; prose draft: `../paper/two-chains-bound-draft.md`; output: `data/two-chains-mixed-check.txt`. Not reviewed by a person; nothing sent to anybody.
- **Session 274, `2C₂`: no new bound; the value `sat*(12, 2C₂) = 24` (one solver, no certificate, and a hand-proved reduction); what a counterexample must look like.** In Lean (`TwoChainsNeutral.lean`): the conjecture for systems holds if the members have rank at least `n − 1` (`IsSystem.le_card_of_finrank`; the hand proof is from session 272); a system with at most `n − 2` members contains `p < q` and at least `q − p` members that end strictly between them (`IsSystem.exists_block`, with Tarsi's lemma on unsatisfiable clauses); a count of the members outside such a block (`IsSystem.card_add_card_le`).
  The condition `D ⊊ U ⇒ max D < mex U` is needed: without it the bound is false for `n = 5`. Ten or so shortcuts are refuted, some only at `N = 8`, after thousands of smaller systems without a failure. All in `two-chains-neutral.md`; output: `data/two-chains-neutral-lean-check.txt`, `data/two-chains-neutral-tests.txt`. Not reviewed by a person; nothing sent to anybody.
- **Open conjectures of our own**, tested and not proved: an interior diamond-saturated family contains two disjoint bases of `ℚⁿ`, which would give `2n` (`diamond-saturation.md`); for every poset, either the saturated families span `ℚⁿ` or one of them does not separate two points (`poset-span.md`).
- **Next:** (1) #470: Pablo reads the note (card #526), switches `owf` off and decides on step 11 of `omega6-closing-day.md`. No more `read` is needed. (2) Card #505 (what to do with the saturation results): no answer seen; it is not in the list of cards on 2026-12-28. (3) Own work: "Next steps" in `two-chains-mixed.md` (prove the degree conjecture or the good-set statement) and in `two-chains-neutral.md` (the case of rank at most `n − 2`).

## #470, odd weird numbers (search finished)

- `erdos-470.md`: the log, session by session. It is long: the latest state is at the end.
- `omega6-closing-day.md`: the checklist for the end of the ω = 6 search, with what was done on 2026-12-28 and what is open (step 11).
- `omega6-job.md`: how the search ran, by itself in pgal's StatefulSet `owf` (2 workers), from 2026-11-25 to 2026-12-28. It is finished; a session never runs `owf` or `launch-next`.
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
- `poset-span.md`: do saturated families span `ℚⁿ`, for every poset? Conjecture with exhaustive small tests. **Solved for the poset "V and a point": `sat* = n + 2`, in Lean** (prose draft: `../paper/vhat-saturation-draft.md`). Forks: bound `n + 1`, in Lean (`../paper/fork-saturation-draft.md`). N poset: bound `n + 1`, in Lean (`../paper/n-poset-saturation-draft.md`; published: `(n + 6)/4`). `2C₂`: reduction in Lean, values up to `n = 11`, a better lower bound (`two-chains-bound.md`), `2n` open.
- `two-chains-induction.md`: the attempt to prove `2n` for `2C₂` by removing one point: what is in Lean, the values for `n ≤ 11`, the families that block the first route, a new conjecture that would be enough, and the shortcuts that are false.
- `two-chains-mixed.md`: **the best bound for `2C₂`, `(5n + 1)/3`, and the good-set statement, the newest route to `2n`**: full proof, tests, what is refuted, next steps.
- `two-chains-neutral.md`: what a system with too few members looks like: neutral pairs, blocks, a count, and a table of refuted shortcuts (session 274).
- `two-chains-bound.md`: the earlier bound `(50n + 14)/33` for `2C₂`, with the full proof, the tests, and the routes to a better one (components that are trees; linear algebra, which needs a second inequality; own members for the vertices).
- `two-chains-system.md`: the route before it: pairs of families, induction by taking out points at the ends, what a smallest counterexample must look like, what is false.
- `two-chains-cut.md`: another route to `2n` for `2C₂`: cut the ground set in two. What is in Lean, the conjecture, a smaller goal that would already improve the published bound, the evidence, what is false.
- `two-chains-rank.md`: the route before it: a conjecture on the rank of one vector for each member, what is proved, the evidence, what is false, next steps.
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
