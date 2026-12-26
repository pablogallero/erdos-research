# Build times of the Lean modules (measured 2026-11-23, session 60 follow-up 2)

Why: the PGAL checker runs a clean `lake build` with a 1200 s limit, and it timed out (also on main, with no Lean
changes, in session 59 at 600 s). Here lake builds **one module at a time** (`/opt/lean-locked/bin/lake`, flock + nice),
so the wall time is about the **sum** of the module times. Each module pays about 15–20 s just to load Mathlib.

Per-module time (`lake env lean FILE`, sequential, Lean v4.35.0, this machine):

| module | s | needed by `Solution` (Palomar) |
|---|---|---|
| OddWeirdPlans (40 generated certificates) | **471** | no → **removed from the root import** |
| OddWeirdFourChunks (72 `decide +kernel`) | 279 | yes |
| UnitaryPerfectFourOdd (generated case tree) | 235 | yes |
| UnitaryPerfect | 95 | yes |
| UnitaryPerfectSixOdd | 67 | yes |
| UnitaryPerfectFiveOdd | 65 | yes |
| OddWeirdThree | 46 | yes |
| OddWeirdFourData | 41 | yes |
| SubsetSumRaise / Steps / Late | 38 / 36 / 33 | no |
| OddWeirdFourCore | 35 | yes |
| OddWeird | 33 | yes |
| UnitaryPerfectFinite / Bound | 31 / 29 | yes / no |
| SubsetSumPrimeStep / PrimePow / Cert | 27 / 24 / 24 | no |
| OddWeirdFour | 23 | yes |
| SubsetSumGreedy / BitsFast / DivsDesc / Chain / Glue / LastOK | 21 / 19 / 19 / 18 / 18 / 18 | no |
| Challenge / Solution | 20 / 17 | yes |
| OddWeirdLastPrime / Sidon | 17 / 5 | no |

Sums: everything 1804 s; default build without OddWeirdPlans **1333 s**; the modules `Solution` needs alone **≈ 990 s**.

## Changes (this follow-up)

- `ErdosResearch.lean` no longer imports `ErdosResearch.OddWeirdPlans`. The file stays in the repo and builds on demand
  with `lake build ErdosResearch.OddWeirdPlans` (~8 min). Same rule as for OddWeirdRealPrefix: heavy certificates stay
  out of the default targets.
- `Solution.lean` imports only `UnitaryPerfectSixOdd`, `UnitaryPerfectFinite` and `OddWeirdFour` instead of the whole root.
  It no longer pulls in research modules. Names and types are unchanged.

- Then (same follow-up) the research modules not needed by `Solution` (all `SubsetSum*` plus `OddWeirdPlans`, ≈ 770 s
  serial) moved to a new **non-default** lib `ErdosResearchExtra` (root `ErdosResearchExtra.lean`, declared in
  lakefile.toml). `.github/workflows/lean.yml` builds it explicitly after the default `lake build`, so the GitHub CI still
  checks every module. Default build now ≈ 1040 s serial by the table (Palomar chain + Sidon, UnitaryPerfectBound,
  OddWeirdLastPrime). Incremental `lake build` OK (9066 jobs), `lake build ErdosResearchExtra` OK (9061 jobs),
  check-lean-sources OK, lean.yml parses.

## Result and what is left

- **After the split: clean serial `timeout 1200 lake build` OK in 1065 s (9066 jobs, rc 0)**, 2026-11-23 02:27–02:45 UTC on
  this machine. The margin is only ~11 %.

- Before the split: a clean serial `timeout 1200 lake build` on this machine **still timed out** (rc 124 at 1200 s, at job 9067/9078).
  After that, an incremental `lake build` finished OK (9078 jobs, 75 s). check-lean-sources OK.
- The floor is the Palomar chain itself (≈ 990 s serial, with FourOdd + FourChunks = 514 s). So a 1200 s serial
  clean-build limit cannot be met with real margin without either (a) a higher checker limit or a parallel / olean-cached
  checker (Pablo/PGAL, outside the repo), or (b) speeding up OddWeirdFourChunks and UnitaryPerfectFourOdd (for example, a
  reflective checker like `fchk` instead of the generated tree in FourOdd). That would take a session of its own.
- On GitHub (4 cores, 60 min) the Lean CI is green on main.

## Session 61 (2026-11-23): UnitaryPerfectFourOdd made reflective

- `arith_sorted_5` now uses `upnCheck` (moved from FiveOdd) instead of the generated case tree (`notes/erdos-1052.md`,
  session 61). Same theorem names and statements; comparator OK (con-ron, nanoda, Lean kernel).
- **Clean serial `timeout 1200 lake build`: OK in 965 s** (rc 0, 9066 jobs, 04:23–04:39 UTC; was 1065 s). The margin is now ~20 %.
  Per module in that build: OddWeirdFourChunks 287 s, UnitaryPerfect 92, SixOdd 65, **FourOdd 63 (was 235)**,
  OddWeirdFourData 59, FiveOdd 48, OddWeirdThree 40, OddWeirdFourCore 36, the rest ≤ 25 s each.
- Next target if more margin is needed: OddWeirdFourChunks (287 s, 72 `decide +kernel` chunks).
- Session 68: new `ErdosResearch/SubsetSumFifthLoop.lean` in **ErdosResearchExtra only** (≈ 25–38 s); the default build is
  unchanged (9066 jobs, incremental 48 s).
- Session 86: four new GENERATED modules in **ErdosResearchExtra only** (star leaves and the star sub-tree theorem):
  SubsetSumPairGenStar 30 s, SubsetSumQuadGenAStar 48 s, SubsetSumQuadGenBStar 43 s, SubsetSumLateTreeStar 44 s
  (+ SubsetSumRowStar rebuilt, ≈ 40 s). Extra OK (9093 jobs); default build unchanged (9066 jobs).
- Session 151: new `ErdosResearch/OddPerfectMathlib.lean` (a copy of patch 3's new file, including ω ≥ 4) in **ErdosResearchExtra
  only**, ≈ 52 s. Extra OK (9098 jobs); default build unchanged.
- Session 163 (2026-12-08): `ErdosResearch/ThreePowAbundancy.lean` (Extra) builds in 17 s; `ErdosResearchExtra` link 12 s. Default build unchanged.
- Session 169 (2026-12-08): `ErdosResearch/WeirdInfinite.lean` (Extra) builds in ≈ 15 s (`lake env lean` 21 s cold); `ErdosResearchExtra` link 14 s. Default build unchanged.
- Session 170 (2026-12-08): `ErdosResearch/PerfectDivisors.lean` (Extra) builds in ≈ 15 s (`lake env lean` 23 s); `ErdosResearchExtra` link 12 s. Default build unchanged.
- Session 172 (2026-12-08): `ErdosResearch/SubsetSumSymChain.lean` (Extra) builds in ≈ 15 s (`lake env lean` 20 s); `ErdosResearchExtra` link 13 s. Default build unchanged.
- Session 173 (2026-12-08): `ErdosResearch/OddWeirdCoprimeThree.lean` (Extra) builds in ≈ 24 s (`lake env lean` 32 s); `ErdosResearchExtra` link 14 s. Default build unchanged.
- Session 174 (2026-12-09): `ErdosResearch/OddWeirdRegionClose.lean` (Extra) builds in ≈ 15 s (`lake env lean` 22 s); `ErdosResearchExtra` link 14 s. Default build unchanged.
- Session 179 (2026-12-09): `ErdosResearch/RegionSoundness.lean` (Extra) builds in ≈ 19 s; `ErdosResearchExtra` link 14 s. Default build unchanged.
- Session 180 (2026-12-09): `ErdosResearch/FamilyWindow.lean` (Extra) builds in ≈ 19 s; `ErdosResearchExtra` link 14 s. Default build unchanged.
- Session 181 (2026-12-09): `ErdosResearch/StarDigits.lean` (Extra) builds in ≈ 32 s; `ErdosResearchExtra` link 12 s. Default build unchanged.
- Session 184 (2026-12-10): `ErdosResearch/SquarefreeCoprimeThree.lean` (Extra) builds in ≈ 30 s (`lake env lean` ≈ 10 s user); `ErdosResearchExtra` link 13 s. Default build unchanged.
- Session 185 (2026-12-10): `ErdosResearch/KawaneCGE.lean` (Extra) `lake env lean` ≈ 24 s (≈ 6 s user); `lake build ErdosResearchExtra` 2 min 7 s wall, link 14 s. Default build unchanged.
- Session 186 (2026-12-10): `ErdosResearch/KawaneCGEPow.lean` (Extra) builds in ≈ 38 s (`lake env lean` 45 s wall, ≈ 13 s user); `ErdosResearchExtra` link 12 s. Default build unchanged.
- Session 186: `ErdosResearch/KawaneModKill.lean` (Extra) builds in ≈ 14 s. Default build unchanged.
- Session 187 (2026-12-10): `ErdosResearch/KawaneStability.lean` (Extra) builds in ≈ 33 s (`lake env lean` ≈ 31 s wall, ≈ 7 s user); `ErdosResearchExtra` link 18 s. Default build unchanged.
- Session 188 (2026-12-10): `ErdosResearch/KawaneDualBound.lean` (Extra) builds in ≈ 38 s; `ErdosResearchExtra` link 14 s. Default build unchanged.
- Session 208 (2026-12-15): `ErdosResearch/KawanePareto.lean` (Extra) builds in 22 s (`lake env lean` ≈ 10 s user); `lake build ErdosResearchExtra` 2 min 27 s wall, link 11 s. Default build unchanged.
- Session 210 (2026-12-15): `ErdosResearch/KawaneParetoRec.lean` (Extra, 886 lines) builds in 49 s (`lake env lean` ≈ 47 s wall, ≈ 14 s user); `lake build ErdosResearchExtra` 1 min 57 s wall, link 16 s. Default build unchanged.
- Session 210: `ErdosResearch/KawaneHoles.lean` (Extra) builds in 14 s; `lake build ErdosResearchExtra` 1 min 18 s wall.
- Session 210: `ErdosResearch/KawaneMultiRay.lean` (Extra) builds in 17 s; `lake build ErdosResearchExtra` 1 min 19 s wall.
- Session 211 (2026-12-15): `ErdosResearch/OwfSearchRules.lean` (Extra) builds in 30 s (`lake env lean` ≈ 35 s wall, ≈ 10 s user); `lake build ErdosResearchExtra` 1 min 34 s wall, link 14 s. Default build unchanged.
- Session 212 (2026-12-15): `ErdosResearch/CoprimeThreeSevenData.lean` (Extra, generated, 36 KB with the witnesses) builds in 24–46 s; `ErdosResearch/CoprimeThreeSeven.lean` (Extra: `chk_sound`, `chk23` by `decide +kernel` ≈ 9 s CPU,
  `small_sets`, `primeFactors_of_abundant`, `sigma_powProd`, `witOK_sound`, `wits{q}_ok`) builds in 69–73 s wall (Data 46 s with the witnesses) (≈ 20 s CPU, loaded node); `lake build ErdosResearchExtra` 3 min 47 s wall (9 122 jobs). Default build unchanged.
  NOT added: `chk37` (≈ 66 s CPU), `chk31` (killed, rc 137), `chk29` (3.9 GB RSS, stopped). These kernel checks are too big for one module; see `notes/erdos-470.md` (Session 212).
- Session 213 (2026-12-15): `ErdosResearch/CoprimeThreeSevenCert.lean` (Extra, `ichk_sound`) 19 s; `ErdosResearch/CoprimeThreeSevenCertData.lean` (Extra, generated certificates, 46 KB) 33 s;
  `ErdosResearch/CoprimeThreeSevenFinal.lean` (Extra: `ichk23…37` by `decide +kernel`, assembly) 24 s (kernel ≈ 2.6 s for q = 23 + 37). `chk23` removed from `CoprimeThreeSeven.lean` (≈ 9 s CPU less).
  `lake build ErdosResearchExtra` OK (9 125 jobs). Default build unchanged.
- Session 247 (2026-12-21): `ErdosResearch/Erdos307Rigidity.lean` (Extra, Erdős #307 rigidity) `lake env lean` ≈ 30 s wall including the Mathlib load. Default build unchanged.
- Session 261 (2026-12-25): `ErdosResearch/DiamondInteriorLinear.lean` (Extra, bound `9n/8`) 22 s in `lake build`, 26 s with `lake env lean` including the Mathlib load. Default build unchanged.
- Session 262 (2026-12-25): `ErdosResearch/DiamondInteriorThird.lean` (Extra, bound `4n/3`) 38 s in `lake build`; `DiamondInteriorLinear.lean`, with more general lemmas, 25 s; `lake build ErdosResearchExtra` 3 min 11 s with most modules cached (9 130 jobs). Default build unchanged.
- Session 263 (2026-12-25): five new Extra modules for the bound `(7n − 4)/5`, in `lake build`: `DiamondInteriorTree.lean` 18 s, `DiamondInteriorHalf.lean` 11 s, `DiamondInteriorChain.lean` 12 s, `DiamondInteriorTrunk.lean` 6 s, `DiamondInteriorTwin.lean` 23 s (9 135 jobs). Default build unchanged.
- Session 264 (2026-12-26): `DiamondInteriorCut.lean` (Extra, bound `3n/2 − 1`) 13 s in `lake build`. `DiamondInteriorLinear.lean`, `DiamondInteriorThird.lean` and `DiamondInteriorTrunk.lean` deleted (25 + 38 + 6 s), `DiamondInteriorTwin.lean` 23 → 11 s, `DiamondInteriorHalf.lean` 11 → 8 s. In all about 70 s less for `lake build ErdosResearchExtra` (9 133 jobs). Default build unchanged.
- Session 265 (2026-12-26): three new Extra modules, in `lake build`: `DiamondLinear.lean` 39 s (with the searches of another process on the same CPUs), `DiamondTwoLevels.lean` and `PosetSaturationSpan.lean` 13 s. `lake build ErdosResearchExtra`: 9 136 jobs. Default build unchanged.
