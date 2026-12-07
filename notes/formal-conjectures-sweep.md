# formal-conjectures: which "solved but sorry" statements have no PR yet (sweep of session 152, 2026-12-01)

Source: google-deepmind/formal-conjectures main (tarball 2026-12-01 05:43 UTC). Universe: Erdős statements with
`@[category research solved …]`, body still `sorry`, no `formal_proof` link (1160), then filtered to short statements without
asymptotics/ordinals/measure (184). For each one, `api.github.com/search/issues?q="<theorem name>"+repo:google-deepmind/formal-conjectures`
(unauthenticated, 7 s apart). **0 hits only means "no PR/issue mentions the full theorem name"**: a PR might still use another title.
Before starting one, also search by problem number (`q=<N>+repo:google-deepmind/formal-conjectures`) and check plby/lean-proofs.
Totals: 71 with 0 hits, 99 with ≥ 1 hit, 6 rate-limited (ERR), the rest unparsed.

Already done elsewhere (do not redo): 292 mul/prime_pow/two_mul (PRs #7059 and #8193), 1136 multiples_of_three (#6870),
1148 weaker (#8327 and several more).

Zero-hit names (problem file, theorem):
- 1 `erdos_1.variants.least_N_9`
- 1022 `erdos_1022.variants.lt_two`
- 1066 `erdos_1066.variants.pollack`
- 1066 `erdos_1066.variants.swanepoel`
- 1100 `erdos_1100.variants.erdos_tenenbaum_g`
- 1136 `erdos_1136.variants.mueller`
- 1136 `erdos_1136.variants.upper_bound`
- 1182 `erdos_1182.variants.befrs_lower`
- 1186 `erdos_1186.variants.prs_bounds`
- 1221 `erdos_1221.variants.mu_ge`
- 150 `erdos_150.variants.seymour`
- 210 `erdos_210.lower_bound`
- 210 `erdos_210.variants.csima_sawyer`
- 210 `erdos_210.variants.seven`
- 214 `erdos_214.variants.juhasz`
- 214 `erdos_214.variants.egmrss`
- 214 `erdos_214.variants.juhasz_twelve_points`
- 214 `erdos_214.variants.csizmadia_toth`
- 214 `erdos_214.variants.bounds`
- 232 `erdos_232.variants.hexagonal_lower_bound`
- 232 `erdos_232.variants.croft_lower_bound`
- 283 `erdos_283.variants.van_doorn_linear`
- 283 `erdos_283.variants.van_doorn_quadratic`
- 318 `erdos_318.parts.ii`
- 329 `erdos_329.variants.kruckeberg_1961`
- 345 `kthPowers_isAddComplete`
- 346 `erdos_346.variants.f_isAddStronglyCompleteNatSeq`
- 393 `erdos_393.variants.berend_osgood`
- 413 `erdos_413.variants.hasPosDensity_barrier_expProd`
- 418 `erdos_418.variants.soln`
- 436 `erdos_436.variants.three_two`
- 436 `erdos_436.variants.four_two`
- 436 `erdos_436.variants.five_two`
- 436 `erdos_436.variants.six_two`
- 436 `erdos_436.variants.seven_two`
- 436 `erdos_436.variants.three_three`
- 436 `erdos_436.variants.ge_four`
- 441 `erdos_441.variants.lower_bound`
- 441 `erdos_441.variants.erdos_upper_bound`
- 5 `erdos_5.variants.goldston_pintz_yildirim`
- 5 `erdos_5.variants.hildebrand_maier`
- 5 `erdos_5.variants.pintz`
- 513 `erdos_513.variants.upper_bound`
- 560 `erdos_560.variants.lower_bound`
- 593 `erdos_593.variants.common_pair_not_obligatory`
- 596 `erdos_596.variants.C4_free_countable_escape`
- 596 `erdos_596.variants.C4_C6_finite_ramsey`
- 629 `erdos_629.variants.ert_bounds`
- 629 `erdos_629.variants.n_three`
- 629 `erdos_629.variants.hmt_recursion`
- 650 `erdos_650.variants.erdos_selfridge`
- 652 `erdos_652.variants.elekes`
- 675 `erdos_675.variants.squarefree`
- 696 `erdos_696`
- 724 `erdos_724.variants.bose_parker_shrikhande`
- 727 `erdos_727.variants.k_1`
- 757 `erdos_757.variants.lowerBound`
- 757 `erdos_757.variants.upperBound`
- 782 `erdos_782.variants.no_four_term_ap`
- 787 `erdos_787.variants.integers`
- 821 `erdos_821.variants.erdos`
- 821 `erdos_821.variants.lichtman`
- 827 `erdos_827.variants.n_four_le`
- 835 `chromaticNumber_johnson_2k_k_lower_bound`
- 876 `erdos_876.variants.density_zero`
- 876 `erdos_876.variants.recip_sum_bounds`
- 934 `erdos_934.variants.h_three_three`
- 934 `erdos_934.variants.upper`
- 934 `erdos_934.variants.kmp_h_three_four`
- 934 `erdos_934.variants.ccjk_conjecture_false`
- 944 `erdos_944.variants.dirac_conjecture.k_eq_5`
- 955 `erdos_955.variants.pollack_primes`
- 955 `erdos_955.variants.troupe_sum_of_two_squares`

First assessment (session 152, by reading the statements): most are research-level (Fermat's four squares = 782
`no_four_term_ap`; Balakran = 727 `k_1`, where n+1 prime does NOT work because v_p C(2p−2,p−1) = 1; 675 `squarefree` needs a sieve; the 436 values
are big computations). None looked like a one-session elementary proof. If this line is picked up again, start with 675 `squarefree`
(elementary sieve) or 787 `integers` (Choi's observation), after checking by problem number.

**Session 154 (2026-12-06): line CLOSED.** I proved 787 `integers` (Choi: `g ℤ n = g ℝ n`) in Lean: v4.35, about 7 s, standard axioms,
using a ℚ-linear functional `ℝ → ℚ` from `Module.exists_dual_forall_apply_ne_zero` and then clearing denominators. Then I found that
`lefttosolve2/open-math-agents` (lefttosolve.com) had already merged it: PR #76 on 2026-11-26, the same idea, later shortened to 657 characters
(#62089, #123740). The proof was deleted, so the repo is unchanged. That project systematically covers the formal-conjectures "solved"
statements: a statement with no PR in google-deepmind/formal-conjectures is NOT unproved. Always search ALL of GitHub
(`api.github.com/search/issues?q=<full theorem name>`, without a repo filter) before starting. With this saturation, the
formal-conjectures sweep is not worth continuing.
