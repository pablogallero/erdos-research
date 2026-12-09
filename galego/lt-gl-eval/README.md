# LanguageTool-gl: false alarms on reviewed Galician text

The question: how often do LanguageTool's Galician rules (module `language-gl`, version 6.8, Maven Central)
flag text that is already correct, and which rules cause it? Pablo's goal (2026-11-25) lists
"recursos para el gallego". This measurement decides whether improving the Galician rules is worth a line of work
(evaluation: `notes/galego-languagetool.md`).

## How it is checked

- Corpus: Firefox's Galician localisation (`mozilla-l10n/firefox-l10n`, commit `56e6f4b4ed27`, 2026-12-08),
  which is reviewed by the Galician localisation community. `extract.py` keeps Fluent values with ≥ 5 words and no
  placeables or markup: **2790 segments, ≈ 29 000 words**. The corpus is not stored here (it is downloaded again).
- Second corpus (edited prose, not UI strings): **3000 sentences, ≈ 29 100 words**, sampled deterministically
  (`sample_nos.py`, 1000 per file) from three sources of `proxectonos/nos_gl_CC0` (commit `1f1deb205daf`, CC0;
  Galaxia books, Consello da Cultura Galega, Nós Diario), which Proxecto Nós grammar-corrected for Common Voice.
- Tool: the LanguageTool 6.8 command line, `-l gl`, **spelling off** (hunspell has no native library for
  linux-aarch64), so only grammar, style and typography rules are measured.
- Reproduce: `sh galego/lt-gl-eval/run.sh /tmp/ltenv` (≈ 5 min from scratch, ≈ 330 MB in /tmp, nothing in the repo).
  It was checked twice (from cache and from an empty directory), and both runs gave the same 200 + 141 matches.
- `matches-firefox-56e6f4b.tsv` / `matches-nos-1f1deb2.tsv`: all 200 / 141 matches with context, suggestions and a **tentative** label
  (`labels.py` / `labels_nos.py`): TP = a real error in the source text, FP = a false alarm, ST = style advice that localisers
  deliberately do not follow, ? = needs a native speaker. PGAL (an AI assistant, not a native speaker) wrote the labels.

## Result (session 177, 2026-12-09)

200 matches in ≈ 29 000 words: **TP 27, FP 83, ST 45, ? 45**. Among the clear-cut matches (TP or FP), 75 % are false alarms.

| rule | TP | FP | ST | ? | main false-alarm pattern |
|---|---|---|---|---|---|
| GENERAL_GENDER_AGREEMENT_ERRORS | 1 | 20 | | | noun + noun apposition (`código fonte`, `certificado raíz`, `puntos clave`, `modo imaxe`, `lapelas contedor`); adjective agreeing with an earlier head (`código … da mensaxe incorrecto`, `versión do protocolo escollida`) |
| DASH_RULE | | 12 | | 1 | `Título - Subtítulo` window titles |
| UNPAIRED_BRACKETS | | 12 | | | the symbol `(»)`, `Microsoft’s`, quoted single characters (`')'`) |
| SEMICOLON_COLON_SPACING | | 10 | | | `about:config`, `«javascript:»`, IPv6 `::1` |
| GENERAL_NUMBER_AGREEMENT_ERRORS | 6 | 9 | | | `sen distraccións`, `Garda os datos`, `Arrastre os` (imperative + plural article) |
| GL_BARBARISM_REPLACE | | 7 | 29 | 1 | **`ceo` (sky) → "director executivo"** (the entry `CEO=` matches case-insensitively); `.zip` → "fecho de correr"; English names inside quotes |
| GENERAL_VERB_AGREEMENT_ERRORS | | 4 | | | an infinitive or singular head as the subject (`Borrar todos os rastros pode…`) |
| GL_WORDINESS_REPLACE | | 3 | 16 | | the suggestions shown are the literal placeholders `EVITAR` / `ESPECIFICAR` |
| SPACE_BEFORE_PUNCTUATION | 6 | 2 | | | `.xpi` file extensions, IPv6 |
| REFLEXIVOS | 1 | | | 21 | passive/impersonal *se* (`cargouse`, `Esperábase`): needs a native judgement |
| UPPERCASE_SENTENCE_START | | 1 | | 17 | lowercase UI fragments (NSS messages) |
| WHITESPACE_RULE, WORD_REPETITION, … | 13 | 3 | | 5 | |

**Edited prose (nos_gl_CC0 sample):** 141 matches in ≈ 29 100 words: **TP 6, FP 106, ST 18, ? 11**, so 95 % of the
clear-cut matches are false alarms. The three general agreement rules produce **75 FP against 4 TP**:

| rule | TP | FP | ST | ? | main false-alarm pattern |
|---|---|---|---|---|---|
| GENERAL_VERB_AGREEMENT_ERRORS | 1 | 29 | | 1 | a nearby noun phrase that is not the subject (`Entre os seus colaboradores atopamos`, `Nos meus textos hai`, `Para nós é`), and first-person plural with a 3rd-person NP (`Os historiadores deberiamos`) |
| GENERAL_NUMBER_AGREEMENT_ERRORS | 3 | 27 | | 1 | noun or adjective followed by a verb (`lendas figura`, `renovables pasa`), `sen` + plural, numerals (`o sete e medio`), titles |
| GENERAL_GENDER_AGREEMENT_ERRORS | | 19 | | 2 | adjective agreeing with an earlier head (`historiador da música italiano`), noun + proper name, `verbo de`, `anos luz`, `momento chave` |
| GL_WORDINESS_REPLACE | | 11 | 11 | | placeholders `EVITAR` / `ARTICULAR` shown as the suggestion, for phrases like `en si mesmo` and `a realidade` |
| GL_WIKIPEDIA_COMMON_ERRORS | | 13 | | 1 | surnames and first names (`Iglesias`, `Victoria`, `Isla`, `Romero`), the verb `resume` (resumir), the journal `Grial` |
| other | 2 | 7 | 7 | 6 | `ceo` → "director executivo" again; `racha` (verb rachar) |

The real errors found in this sample are `Nos traballamos` (→ `Nós`), `O principais problema`, `actuación musicais`, `á novas xeracións` and `Os traballos podería`.

Real errors found in Firefox gl (these could go to Mozilla's Galician team through Pontoon): `notificarlle ao ao usuario`,
`Este páxina cargouse`, `palabras sinxela`, `polo usuarios`, `do sitios` (×2), `do usos`, `do certificados`,
`archivo`, `apariencia`, `séntase`, 8 double spaces, 6 `palabra ...` (space before the ellipsis).

Caveats: both corpora are presumed correct, so this measures false alarms and says nothing about recall (errors missed). In the Firefox
corpus, most of the typography false alarms come from UI and technical strings; the agreement-rule false alarms show up in both corpora.
Gallaecio's open PRs (#12258, #12261, Nov 2026, not reviewed yet) already target some typography false alarms
(entities, `.xml` extensions, command-line options), but not the agreement rules or the CEO entry.
