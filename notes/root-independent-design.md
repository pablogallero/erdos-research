# Option H: an independent re-check of one exact ω = 6 root (design note, session 198, 2026-12-13)

Status: **design only, nothing implemented.** This is the next line recommended in `notes/erdos-470.md` (session 198, options table).

## Why

`paper/omega6-draft.md` §5 lists "an independent check of the exact roots" as the main open trust gap. The Lean replay is parked (≥ 500 kernel-hours per root),
`validate-owf.sh` only ties the C port to the Python of the **same** algorithm, and the spot-checks (`notes/ck-spotcheck.md`) only cover the bounded slice
(extra exponents ≤ 2) of sampled checkpoint lines. A second program that decides a whole small root, sharing no code with owf, would close that gap for that root
and would test owf's case split (which subtrees are pruned as deficient or non-primitive), not just its certificates.

## Statement to check for root 3^E

Every odd `n = 3^E·m` with `3 ∤ m`, `ω(m) = 5`, `n` primitive non-deficient, is pseudoperfect (no odd weird numbers in the root).
Equivalently: for every minimal non-deficient exponent/prime configuration (multiples of pseudoperfect numbers are pseudoperfect, so only the minimal ones matter).

## Proposed method (different organisation from owf, same mathematics where unavoidable)

1. Primes `5 ≤ p2 < … < p5` by depth-first search with the exact (Fraction/GMP) bound `ρ(prefix)·Π p/(p−1) > 2` over the remaining slots (as in `scripts/three_e0_exact.py`, own code).
2. Exponents of a fixed prime set: the **cone partition** of `scripts/smooth43_check/cone_check.py` (Lemma 2.1 multi-jump + single jump, witnesses shared by upward closure).
   That code is already independent of owf and checked (P ≤ 43 identical to a third party). Reuse its functions, not owf's.
3. The last prime `q = p6` is free: for a deficient prefix `M` (all five other prime powers fixed by the cone leaf), `M q^e` is non-deficient only for `q` in a window
   `q < σ(M)/(2M − σ(M))`-type bound (exact integer bisection, as in `scripts/ck_spotcheck/spotcheck.py`'s q-window). Inside the window:
   - small windows: test every prime `q` directly (subset-sum witness for `σ(N) − 2N`, re-checked);
   - large windows: Lemma B (`kq ∈ P ∪ (P + M)`), proved in Lean (`OddWeirdLastPrime.lean`), with a **plain bitset** of subset sums of the divisors of `M` (no `Pstruct` compression) when
     `σ(M)` is small enough, else the interval lemma (Lean `SubsetSumSymChain.lean`) re-implemented from the statement.
   - unbounded `e` for `q`: stop when `ρ(M)·q/(q−1) ≤ 2`-type bounds close the cone (Lean `RegionSoundness.lean`).
4. Output: a ledger of (prime set, cone leaf, outcome, witness hash), and a count of minimal non-deficient numbers per root.

## Calibration before any ω = 6 run

- ω = 5 roots (K = 5: closing exponent 24, Liddy–Riedl; Regnier's Lean, replayed in sessions 166–168): the new program must report no weird number for roots 3^1…3^24 of K = 5,
  and its count of minimal non-deficient numbers must match a brute force below some bound.
- Negative control: allowing the prime 2 must find 70 (as in `cone_check.py 7 --with2`).

## Cost and risks

- owf's root 3^1 had 2.3 M nodes (most roots ≈ 1.3·10^8). Only the shallow roots are within reach of Python on a node whose 2 CPUs belong to owf: start with 3^1, chunked by `(p2, p3)`,
  with checkpoints in `notes/data/` (< 1 MB parts) and `nice`, ≤ 25 min per session run.
- Risk: the window for `q` can reach ~10^9 and more (prefixes with `ρ(M)` very close to 2); there, only Lemma B with an interval description is feasible, so the bitset route
  will not always apply. Estimate the window sizes for root 3^1 first (cheap, read-only), then decide.
- Not a proof: it is a second program. It counts as evidence of the same kind as owf, but independent.

## First measurement (session 198): q-window sizes for root 3^1 (`scripts/root_indep/window_est.c`, long double, estimate only)

Prefix exponents ≤ CAP, q-exponent b ≤ BMAX; "PRIM=1" adds the primitivity bound `ρ(n/p_i) < 2` (raises the lower end of the window). ~6 min CPU at CAP 6 (nice 10).

| CAP, BMAX | prefixes | max upper end U | windows by log10(width), PRIM=1 |
|---|---|---|---|
| 3, 2 | 12 349 | 4.6·10^6 | 0: 20 694, 1: 2 212, 2: 1 293, 3: 412, 4: 73, 5: 11, 6: 3 |
| 6, 3 | 334 787 | 1.2·10^8 | 0: 979 855, 1: 14 573, 2: 7 142, 3: 2 176, 4: 490, 5: 100, 6: 15, 7: 2 |

(PRIM=0 at CAP 6: widths up to 10^8.) The prefix count grows ×2–3 per unit of CAP, so the cone partition of step 2 (not a fixed cap) is essential; owf's own
root 3^1 needed only 2.3 M nodes. ≈ 98 % of the windows are narrower than 10 (direct per-prime witnesses are cheap there), but a few hundred are 10^4–10^7 wide:
for those, Lemma B with an interval description of the subset sums is needed (testing every prime would be 10^5–10^6 witnesses each). **Next step for H:** implement step 1–2
(prime DFS + cone leaves, reusing `cone_check.py` functions) for K = 5 first, with direct witnesses only, and calibrate on the K = 5 roots before touching K = 6.
