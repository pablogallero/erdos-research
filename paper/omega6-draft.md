# DRAFT (not for publication): odd weird numbers have at least 7 distinct prime factors

> **Status (2026-12-06, session 154): the result is NOT established yet.** The ω = 6 search (generation v2) has
> finished roots 3^1 … 3^36 with no failure. The loop over the exponent of 3 cannot close before 3^42
> (`notes/root-loop-3.md` §0.2). This file is a skeleton, prepared ahead of time so that the write-up is quick if the search
> ends with CLOSED. Nothing here may be uploaded (arXiv, Zenodo, erdosproblems.com) or sent anywhere without Pablo's approval.
> Authorship and AI-assistance wording are Pablo's decision.

## 1. Statement (conditional on the search closing)

**Claim.** Every odd weird number `n` has `ω(n) ≥ 7`.

A number is *weird* if it is abundant (`σ(n) ≥ 2n`) and not pseudoperfect, which is Mathlib's `Nat.Weird`. Erdős Problem
#470(i) (Guy B2, $10) asks whether odd weird numbers exist. The previously known bound is `ω ≥ 6` (Liddy–Riedl 2018).

## 2. Reduction

1. A multiple of a pseudoperfect number is pseudoperfect. So if `n` is odd and weird, every odd primitive non-deficient
   divisor `m ∣ n` is weird. It suffices to show: **every odd primitive abundant number `m` with `ω(m) = 6` is
   pseudoperfect**, and the same for `ω ≤ 5`.
   - TODO: state the precise primitive and perfect-divisor case. An odd perfect divisor is pseudoperfect, so that case
     is harmless; check the wording.
2. `ω ≤ 4`: proved in Lean (`not_weird_of_odd_of_card_primeFactors_le_four` in `Solution.lean`, default build, CI green).
3. `ω = 5`: Liddy–Riedl 2018. Independently re-checked by our search (`validate-owf.sh`: 706995 nodes, True, after the
   parity fix). Not in Lean.
4. `ω = 6`: the computer search described below.

## 3. The search (to be written from `notes/erdos-470.md`, `notes/root-loop-3.md`, `scripts/odd_weird_family.c`)

- Tree over prime-power prefixes `p1^a1 · … · pj^aj` with increasing odd primes, rooted at the exponent of 3
  ("root 3^E"). A node is closed when every completion is deficient, or when it is non-deficient and pseudoperfect
  (subset-sum certificate), or when it is non-primitive.
- *Families*: the last prime `q` is handled in bulk (interval of `q`, subset-sum test independent of `q`). Isolated `q`
  values are tested one by one (`qchk`), plus the "star" loop for primes above `qtop`.
  - Soundness bug found and fixed on 2026-11-23: a parity error in the star loop. Every earlier ω = 6 datum was discarded
    (`notes/omega6-invalidated.md`); generation v2 restarted from scratch. Regression test: `scripts/star_parity_repro.py`.
- *Region test* `3^≥E`: one subtree covering every exponent of 3 that is ≥ E at once. The search closes ("CLOSED") when this
  test is True. Lower bound for the closing exponent: `E0(m) = ⌈log_3(σ(m)/(3σ(m) − 4m))⌉`, which reaches 42 for
  `m = 5^24·17^18·257^7·65537^3·4294967231` (Fermat family). Calibration: at ω = 5 the bound is exact (E* = 24).
- Checkpointing: append-only list of subtrees decided True, stored in `notes/data/omega6-v2*.ck.gz` (5 parts,
  111249 lines on 2026-12-06).

## 4. Data so far (generation v2, from `notes/data/omega6-v2-roots.txt`)

| Roots | Outcome | Nodes (sum over the final run of each root) | Failures |
|---|---|---|---|
| 3^1 … 3^36 | DONE | 3 755 962 127 | 0 |

Roots 27–30 were resumed after a worker restart (`skip` > 0), so their node counts cover only the resumed part.
Roots 37 and 38 were in progress on 2026-12-06. At least six more roots (37–42) come before the region test can close.

## 5. Trust and verification (what is checked how; be explicit in the paper)

- Lean (kernel-checked): ω ≤ 4. The ω = 6 replay in Lean was **parked** (session 88: ≥ 500 kernel-hours per root).
- Computer only: ω = 5 (matches Liddy–Riedl) and ω = 6 (C program). `validate-owf.sh` checks that the C program and a
  Python version of the **same algorithm** give identical counters and byte-identical checkpoints for ω = 4 and ω = 5,
  and that resuming works across them. That tests the implementation, not the algorithm: it is not an independent check.
- TODO before any submission: independent re-check of the closing region test, ideally with a second implementation, and
  publication of the checkpoint so that any subtree can be re-verified.

## 6. Related work (TODO: read in full before claiming novelty)

- Benkoski–Erdős 1974 (density of weird numbers). Fang, arXiv:2207.12906 (no odd weird number below 10^21).
- Liddy & Riedl 2018 (ω ≥ 6; Univ. of Akron honors project, not read: source not reachable).
- Amato–Hasler–Melfi–Parton, JNT 2019 (odd primitive abundant numbers by Ω).
- Zenodo preprint doi 10.5281/zenodo.24589880 (2026-11-27), "Unconditional 43-Smooth Exclusion … Odd Weird Numbers
  (Erdős #470)". **Must be read and compared** (Zenodo is not reachable from the egress; ask Pablo). Also the 2026 Zenodo
  "complete proof" deposit listed by OpenAlex (not refereed; erdosproblems still lists #470 as open).
- Before writing: search arXiv, zbMATH and erdosproblems #470 again for "ω ≥ 7" / "seven distinct prime factors" / odd weird.
