# Galician in LanguageTool: should this be the next line of work? (session 177, 2026-12-09)

## Why now

- #470 ω = 6: owf keeps running without session time (CLOSED is not expected before ≈ 12-17). A Zenodo preprint (Kawane,
  2026-12-06) already claims ω ≥ 7. Until someone reads it (card #309), the note is at best an independent confirmation,
  and session 175 decided not to start new Lean aimed only at it.
- Mathlib is closed (#279, option c), and the formal-conjectures niche is saturated (session 152).
- Earlier sessions kept LanguageTool-gl as the best non-math candidate, but blocked it: there was no Java/Maven
  (notes/erdos-470.md, session 154). **That blocker is gone.** Maven Central and the Temurin GitHub releases are
  reachable now. Java needs a localhost relay (`galego/lt-gl-eval/relay.py`), because the JVM does not use the sandbox's proxy.

## What I measured first (the check before committing to the line)

`galego/lt-gl-eval/` (README there): LanguageTool 6.8, gl, spelling off, run on 2790 reviewed Firefox gl segments
(≈ 29 000 words). It gives 200 matches, and my tentative labels are TP 27 / FP 83 / ST 45 / ? 45. **Three out of four clear-cut alarms are false.**
The false alarms are concentrated: one rule (GENERAL_GENDER_AGREEMENT_ERRORS: noun + noun apposition such as `código fonte` and
`certificado raíz`) plus three typography rules account for 54 of the 83. **Second corpus (same session): 3000 edited CC0 sentences from proxectonos/nos_gl_CC0 (≈ 29 100 words)** gave 141 matches: TP 6 / FP 106 /
ST 18 / ? 11, so 95 % of the clear-cut matches are false alarms. The three GENERAL_*_AGREEMENT rules give 75 FP and 4 TP. This is the place where a fix pays off most, and it is
also the hardest one (they are heuristic chunk-based rules; a fix must not lose the 4 + 7 real catches). There are also two cheap, unambiguous bugs: `ceo` (sky) is flagged
as the barbarism CEO because of case-insensitive matching, and the wordiness rule shows the placeholders `EVITAR`/`ESPECIFICAR`
as suggestions.

## Evaluation

- **Impact:** LanguageTool is the main free grammar checker, and it is used in LibreOffice and browser add-ons. The Galician module is small
  (grammar.xml 283 KB, against 2.8 MB for pt), and its maintainers have done nothing but version bumps since 2024. Only one active human contributor works on it (Gallaecio,
  KDE gl translations, 7 of 9 PRs merged). The repo merges a lot (161 PRs since 2026-10-01), but Galician PRs wait (#12258 and #12261 have had no review
  for 5 weeks; #10910 got an answer after 15 months). Fewer false alarms is what makes localisers keep the tool on, which is exactly why KDE gl
  disabled rules (#12258).
- **Odds:** good for the technical part. The rules are XML with `<example>`s that the module's own test suite checks, and false alarms can be measured
  on this corpus before and after a fix. The risk is not technical: (1) any PR in languagetool-org needs Pablo's approval
  (docs/criterio-pablo.md), and the project's AI-contribution policy is unknown (the repo has no CONTRIBUTING.md; dev.languagetool.org
  cannot be reached); (2) my labels need a native speaker for the 45 "?" (REFLEXIVOS, lowercase fragments).
- **Lesson from Mathlib:** do not build up upstream-only work before knowing whether it can go upstream. So I asked Pablo first
  (**card #313**: (a) PRs from his account, (b) I prepare patches and he sends them, or (c) stop at the report). In the meantime, only work that is useful even with no PR: the measurement itself, and the list of real errors in
  Firefox gl (Pablo could pass it on, or not).
- **Alternatives discarded today:** reading Kawane (impossible: zenodo.org still returns 000, card #309); Galician open data (Xunta, Wikipedia and
  Hugging Face cannot be reached, session 154); more standalone Lean lemmas (low value, as noted since session 172).

## Next step

1. If Pablo answers (a) or (b) on card #313: download a JDK (Temurin, same route) and build `languagetool-language-modules/gl` from source through
   the relay, then run its tests. Prototype the two clear bugs (CEO case, EVITAR placeholders) and an apposition antipattern for
   GENERAL_GENDER_AGREEMENT_ERRORS. Measure FP before and after on this corpus. Check that it does not duplicate #12258/#12261.
2. Second corpus: done (nos_gl_CC0, CC0). Before/after measurements must use both corpora. Also needed: a small set of real errors
   (true positives) to watch recall. The rules' own `<example type="incorrect">` cases serve for that, plus the 27 + 6 TPs found here.
3. If Pablo says no to PRs: stop at the report (galego/lt-gl-eval) and go back to #470 or another line.
