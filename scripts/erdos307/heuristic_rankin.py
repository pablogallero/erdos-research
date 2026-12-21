#!/usr/bin/env python3
"""Erdős #307: crude size of the heuristic expected number of solutions (session 247).

Model (unproved independence assumptions, as in any such heuristic): a disjoint pair (P, Q) of prime
sets is a solution with "probability" about 1/(prod P * prod Q) (two exact integer equations,
f(P) = prod Q and f(Q) = prod P, where f(S) = sum_{p in S} prod S / p).  A solution needs
sigma(P) + sigma(Q) >= 2 (sigma = sum of reciprocals), because sigma(P) * sigma(Q) = 1.
Each prime is in P, in Q or in neither, so the total weight of the pairs with mass >= 2 is
    W(M) = sum_{S subset primes <= M, sigma(S) >= 2} prod_{p in S} 2/p
and Rankin's trick gives, for every t > 0,
    W(M) <= exp(-2t) * prod_{p <= M} (1 + 2 e^{t/p} / p).
We print exp(G(t)) = exp(-2t) * prod_p (1 + 2e^{t/p}/p) / (1 + 2/p), i.e. W(M) divided by the
unconstrained weight prod_{p<=M}(1 + 2/p) ~ c (log M)^2, minimised over t.  This over-counts
(it ignores the magnitude coupling prod Q ~ sigma(P) prod P, which removes one log M factor), so it
is an upper-bound-type heuristic.  It also prints the weight of the smallest admissible support
(the first 59 primes).  Pure arithmetic, a few seconds, no external input.
"""
import math

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

PR = primes_upto(2_000_000)

def G(t):
    g = -2.0 * t
    for p in PR:
        x = t / p
        if x < 1e-9 and p > 10 * t:
            # tail: log((1+2e^x/p)/(1+2/p)) ~ 2x/p; sum over p > 2e6 of 2t/p^2 is negligible
            g += 2.0 * x / p
        elif x > 30:
            # log(1 + 2e^x/p) = x + log(2/p) + log1p(p e^{-x} / 2), no overflow
            g += x + math.log(2.0 / p) + math.log1p(p * math.exp(-x) / 2.0) - math.log1p(2.0 / p)
        else:
            g += math.log1p(2.0 * math.exp(x) / p) - math.log1p(2.0 / p)
    return g

best = None
for t in [100, 300, 700, 1000, 1200, 1500, 2000, 3000, 5000, 10000]:
    g = G(t)
    print(f"t = {t:6d}  log10 exp(G) = {g / math.log(10):9.2f}")
    if best is None or g < best[1]:
        best = (t, g)
print(f"best t = {best[0]}, W(M) / prod(1+2/p) <= 10^{best[1] / math.log(10):.1f}")

s = 0.0; logprod = 0.0
for k, p in enumerate(PR, 1):
    s += 1.0 / p; logprod += math.log10(p)
    if s >= 2:
        print(f"first {k} primes (up to {p}): sum 1/p = {s:.5f}, log10 prod = {logprod:.2f}, "
              f"log10(2^k / prod) = {k * math.log10(2) - logprod:.2f}")
        break
