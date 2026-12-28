# Closing day of the ω = 6 search (#470): one checklist

> **Done on 2026-12-28 (session 273), steps 1–10.** `51 CLOSED` at 07:36:43 UTC; results in `erdos-470.md` (session 273). **Only step 11 is open; it needs Pablo's OK.** If it is done, change the sentence on the source of the program in §4 of the note and build the PDF again (step 9).

Written in session 251 (2026-12-22). It replaces the pieces in `notes/erdos-470.md` (sessions 198, 209, 210 and 248). All steps were rehearsed on a throwaway copy with made-up roots (last section).
Every step is read-only for owf. Nothing is published: the result is a draft plus a message to Pablo.

## What the end looks like

- The run for `3^E` tries the region child `(3, ≥ E)` first and the exact child `(3, E)` only if the region fails. So for 3^51 the expected line in the roots file is **`51 CLOSED …`**, not `51 DONE`. No `51 DONE` line will appear in that case.
- `CLOSED` at 48, 49 or 50 is **impossible** if the program is right (the `E* > 50` witness blocks the region child). `omega6_close_check.py` reports it as a PROBLEM (exit 2). Do not announce it: look for the bug.
- `51 DONE` (region failed, exact root closed) is also a valid end, by Lemma D and `E* = 51` (route A). Then the text of the note needs changes: abstract, §3 "What this means for the last step", §4 row `v₃ ≥ 51`.
- **Order of the last two runs:**
  1. *3^50 ends first* **(this is what happened: `50 DONE` on 12-27 at 04:35 UTC, so case 2 is out).** owf-0 then took **3^52**, which is not needed, and works on it for days, even after `51 CLOSED`: a worker looks at the roots file only between roots. It does no harm; the checkers ignore roots above the closing one.
  2. *51 CLOSED comes before 50 DONE.* `read` exits 5, but the search is **not finished**: the close check says `NOT YET … [50]` and exits 1. Wait for `50 DONE`. Danger: if owf-0 is restarted in this window, it sees `CLOSED`, prints "queue stopped" and
     never resumes 3^50. Sign: the last `progress` line of 3^50 stops moving, and the pod log says "queue stopped". Then make a card for Pablo: 3^50 has to be finished with `run-root.sh run 50` on the same volume (it resumes from the checkpoint).

## Steps

1. `sh scripts/owf-queue.sh read` (exit 5 is expected). Keep the checkpoint parts and the roots file in the change. If part 7 has reached 20 000 lines, check that part 8 opened.
2. `python3 -I scripts/omega6_close_check.py --table` ⇒ **exit 0**, `route B … YES at E = [51]`. Exit 1: not finished. Exit 2: problem, tell Pablo.
   Then `python3 -I scripts/ck_spotcheck/coverage_check.py notes/data/omega6-v2*.ck.gz` ⇒ **exit 0** with `CLOSED at 51: region 3^(>= 51) covered: True` (s256, ≈ 3 min; it does not use the logs). If it reports a gap although step 2 passes, do not announce anything: find the missing line first.
3. In the log of root 51 (`/lean/state/owf/v2/logs/root-51.log`, or `mcp__cluster__logs`), check that every attempt line says `START3=51 STOP3=51` and that the last output line starts with `6 True`.
4. Sample of the final checkpoint. **Roots 3^44 … 3^49 were done in s258** (`notes/data/ck-spotcheck-closed-a-in.txt`, `…-closed-a.txt`: 48/48 OK). Only the 16 lines of 3^50 and 3^51 are left. The draw is the same (seed 210), so its first 48 lines have to be the ones already done:
   `python3 -I scripts/ck_spotcheck/make_strat_input.py 210 8 3 /tmp/closed-in.txt 44,45,46,47,48,49,50,51 notes/data/omega6-v2*.ck.gz`, then
   `grep -v '^#' /tmp/closed-in.txt | head -48 | cmp - <(grep -v '^#' notes/data/ck-spotcheck-closed-a-in.txt)` (no output = same lines) and
   `grep -v '^#' /tmp/closed-in.txt | tail -16 > notes/data/ck-spotcheck-closed-b-in.txt`, then
   `timeout 3000 nice python3 -I scripts/ck_spotcheck/spotcheck.py relist notes/data/ck-spotcheck-closed-b-in.txt 2 100000 > notes/data/ck-spotcheck-closed-b.txt` (in the background; 40 lines took 18 min in s258, next to owf). 0 FAIL needed.
   Lines of root 51 are region lines; the sample checks their `v₃ = 51` part. **Expect empty slices** (`pp=0`): on these roots this step is a formality, not evidence (note §5.4). Add `'closed-b'` to the second `spot(…)` call of `scripts/check_verification_note.py`; it then says which figures of §5.4 have to change.
5. Fill the note `paper/omega6-verification.md`: every `[CLOSED…]` placeholder, i.e. abstract, theorem in §1, §3 (outcome for 3^51, number of checkpoint lines), §4 (two table rows, end date, and the hours that `python3 -I scripts/owf_wall_time.py` prints: 1 260 h up to 3^48, 1 345 h up to 3^49, 1 437 h up to 3^50), the sentence on the source of the program below the table (step 11) and both placeholders of §5.4 (the coverage figures come from step 2). Remove the "State on" block and the sentence about placeholders in the header.
   The row `3^1 … 3^50` is already filled in (s269). The table total has to be the total that `--table` prints.
6. `python3 -I scripts/check_verification_note.py` ⇒ exit 0. Once the search is closed it also fails if a placeholder is left. Then once with `--axioms /tmp/Ax.lean`, `lake build ErdosResearchExtra`, `lake env lean /tmp/Ax.lean` (≈ 4 min).
7. Literature: "odd weird" and `σ(m) = 2m + c` on arXiv, OpenAlex, Zenodo and erdosproblems #470 (zbMATH if reachable). Update the date and §7.
   Also GitHub `AndrewRegnier/erdos-470` (s252): if its `RESULTS.md` now says the last rank-7 row is validated, the claim is `ω ≥ 8`; then rewrite the abstract and §1 so that our result is a check of the weaker `ω ≥ 7`, and re-run `accounting_check.py` on its new inventory.
8. Update `README.md` (the #470 row; the paragraph "Not proved in Lean" stays true), the #470 section of `notes/README.md`, `paper/omega6-draft.md` §4–5 (table and state only) and `notes/palomar.md` if the verdict changes (today: not a Palomar candidate).
9. PDF, once the text is final: `python3 -I scripts/build_note_pdf.py /tmp/note --date "DATE"` (s255; downloads pandoc and TinyTeX, about 90 MB, 1 min) ⇒ exit 0. It lists what is left ("to do"). Only Pablo can settle four of those: the author line (`--author`), the wording on AI assistance (§8),
   and the two remarks "before submission" in the references (Liddy–Riedl's text, Menber's paper). Until they are settled the first page says DRAFT, as it should. Look at the pages once (`pip install pymupdf` in a venv renders them): the checks see lost digits and bad lines, not bad layout.
   Put the final `.tex` and `.pdf` (≈ 0.4 MB) in `paper/` in that day's change, not before.
10. Tell Pablo in the summary: result, what is and is not proved, draft ready, nothing uploaded. One card for him: read the note and decide what to do with it, with the PDF and its four open points, **and set the StatefulSet `owf` to 0 replicas** (pgal repo) to free the CPU that 3^52 uses. Keep the volume.
11. **Only with Pablo's OK** (put the question on the card of step 10), once `owf` is at 0 replicas: repeat root `3^1` with a program built from the repository, in a temporary directory (`paper/REPRODUCING.md` §1c, ≈ 1 min), and compare the counters and the 698 checkpoint lines.
    It is the only direct check that the image (`erdos-owf:98d98ea605ab`, a tag that is not a commit of this repository) was built from our C file. It needs his OK because the standing rule is that a session never runs `owf` (`notes/omega6-job.md`). He can also answer it himself: from which commit did pgal build that image?
    Without this step, the note has to say that the point was not checked.

