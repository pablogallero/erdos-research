# DRAFT (not for publication): odd weird numbers have at least 7 distinct prime factors

> **Status (2026-12-06, session 154): the result is NOT established yet.** The ω = 6 search (generation v2) has
> finished roots 3^1 … 3^36 with no failure. The loop over the exponent of 3 cannot close before 3^51
> (`notes/root-loop-3.md` §7; the earlier figure 42 came from the Fermat family only). This file is a skeleton, prepared ahead of time so that the write-up is quick if the search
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

## 3. The search (draft written in session 155 from `scripts/odd_weird_family.py`, of which the `.c` is a line-by-line port)

**Nodes.** A node is a prefix `f = [(p1, e1), …, (pi, ei)]` of odd primes `3 ≤ p1 < … < pi`. Each prime is either *exact*
(exponent exactly `ei`) or *in region* (exponent `≥ ei`). It also carries `M = ∏ pi^ei`, `σ(M)`, the number `j = K − i` of primes
still to choose, a lower bound `q0` for the next prime, and an upper bound `U = un/ud` for the abundancy index of every completion
(factor `σ(p^e)/p^e` for an exact prime, `p/(p − 1)` for a region prime). The node stands for the set of odd `n` with exactly `K`
prime factors that match the prefix. Its answer is **True** only when one of these reasons holds for every such `n`:

1. *Deficient by the bound:* `U · ∏_{i<j} (q0 + 2i)/(q0 + 2i − 1) < 2` (the stride-2 bound over the smallest possible remaining
   primes). For `j = 0` this is just `U < 2`.
2. *Non-deficient prefix:* `σ(M) ≥ 2M` with `ω(M) < K`. Then `M` has a primitive non-deficient divisor, which is pseudoperfect
   by the result for smaller `ω` (§2), so every multiple of `M` is pseudoperfect. TODO: state the primitive/perfect case precisely.
3. *Family certificate* (`j = 1`, below).

Otherwise the node returns **False**, and its parent refines it. For the next prime `q ≥ q0` and `e = 1, 2, …`, the parent first tries the
region child `(q, ≥ e)`. If that is True, every exponent `≥ e` is covered and it stops. If not, it requires the exact child `(q, e)` to be True and moves
on to `e + 1`. The loop over `q` stops when the bound (1) holds for all larger `q`. A False exact child makes the parent False.
A False at the top proves nothing. **True at the top is a proof for `ω = K`** (given `ω < K`), modulo bugs.

**Families (`j = 1`).** With one prime left, the node is the family `{M·q^e : q ≥ q0 prime, e ≥ 1}` (exponents of region primes
included), and it is decided without enumerating every `q`. Let `D = 2M − σ(M)` and `qtop = ⌊σ(M)/D⌋` (so `Mq` is abundant iff `q ≤ qtop`).
Let `P` be the set of subset sums of the proper divisors of `M`. If `U ≥ 2` already (the prefix itself may be non-deficient
for larger region exponents), the family is False and the parent splits the exponents further.
- `P` is computed exactly in compressed form (`Pstruct`): the exact bits below `C = 2^15`, an interval `[c, σ(M) − M − c] ⊆ P`
  (certified by the chain condition over the sorted divisors), and the symmetry `x ↔ σ(M) − M − x`. If this description does not
  exist, the family is False (`nostruct`).
- `q ∈ [q0, qtop]`: `Mq` is abundant, and it is pseudoperfect iff there are `a ∈ P` and `k = D + a` with `kq ∈ P` or `kq − M ∈ P`
  (TODO: write out the proof). For `q` such that `Dq` stays at least `C` away from the boundaries of `P` and `P + M`, the interval part
  answers for all of them at once. Only the primes in three windows near the boundaries are tested one by one (counter `qchk`).
  Every `n` in the family with such a `q` is a multiple of `Mq`.
- `q > qtop` (the *star* loop, counter `star`): `Mq` is not abundant. For each prime `q` (odd `q` only: this is the 2026-11-23 parity
  fix) and `e = 1, 2, …`: if `M q^e` is abundant, it must be certified pseudoperfect by an exact digit DFS (`σ(N) − 2N` written in
  base `q` with digits in the subset sums of the divisors of `M`; a capped DFS that gives up returns False). Otherwise
  `U·σ(q^e)/q^e < 2` must hold (every `n` with exponent exactly `e` is deficient), or the family is False. The loop over `q` ends
  with True as soon as `U·q/(q − 1) < 2`, and with False if it would pass `qtop + 10^4`.
- Primality: deterministic Miller–Rabin with the 12 prime bases up to 37 (exact for `n < 3.3·10^24`; a sieve below `2^24`). It never
  rejects a prime, so it never skips a `q`. A composite accepted as prime only adds work.

**Roots and the region test.** The top-level loop is the one over the exponent `E` of 3. The *root* `3^E` is the exact child
`(3, E)`, and the *region test* is the child `(3, ≥ E)`. The search ends (CLOSED) when the region test is True. By §2's argument, the
region test is False for every `E < E0(m)`, for every `m` coprime to 6 with `ω(m) = K − 1`, where
`E0(m) = ⌈log_3(σ(m)/(3σ(m) − 4m))⌉`. For `K = 6` this reaches **51** at `m = 5^5·17^7·251·570407·3235871116301` (general scan
`scripts/three_e0_general.py`; the Fermat family `5^24·17^18·257^7·65537^3·4294967231` gives only 42). The same scan on `K = 5` gives
24, which is exactly the measured closing exponent. So at least the roots `3^1 … 3^50` have to be done.

**Checkpoint and workers.** Every subtree of depth ≤ 3 decided True is appended to the checkpoint (repr of the node key) and
skipped on resume. Two workers take roots from a shared queue (`scripts/owf-queue.sh`). The checkpoint is stored in
`notes/data/omega6-v2*.ck.gz` (5 parts, 111249 lines on 2026-12-06). Helper runs (`START3`) record only subtrees, never a root answer.

**Known bug, fixed.** Before 2026-11-23 the star loop started at an even `q` when `qtop` was odd, so it tested no prime and
returned True (`scripts/star_parity_repro.py`). All earlier ω = 6 data was discarded (`notes/omega6-invalidated.md`), and
generation v2 restarted from 3^1 with the fix.

## 4. Data so far (generation v2, from `notes/data/omega6-v2-roots.txt`)

| Roots | Outcome | Nodes (sum over the final run of each root) | Failures |
|---|---|---|---|
| 3^1 … 3^36 | DONE | 3 755 962 127 | 0 |

Roots 27–30 were resumed after a worker restart (`skip` > 0), so their node counts cover only the resumed part.
Roots 37 and 38 were in progress on 2026-12-06. The region test 3^≥E is False for every E < 51, so at least the exact roots 37–50 must be done first.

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
