#!/usr/bin/env python3
"""Sanity / non-vacuity for ErdosResearch/KawaneDualBound.lean (session 188).

For odd deficient m < M and odd primes q ∤ m (q < Q), with s = σ(m), D = 2m - s:
  (a) 2m ≤ qD           ⇒ m q^e deficient for e = 1..4          (deficient_mul_prime_pow_of_code)
  (b) s ≤ qD            ⇒ m q not abundant                       (not_abundant_mul_prime_of_code)
  (c) some e ≤ 6 with m q^e abundant and m q not abundant ⇒ s ≤ qD < 2m and q = ceil(s/D)
                                                                  (eq_of_window / eq_ceil_of_window)
Counts how often each hypothesis is met (non-vacuity) and reports any mismatch. Exact integers.
Usage: python3 -I dual_bound_instances.py M Q
"""
import sys

def sigma(n):
    s, p, r = 1, 2, n
    while p * p <= r:
        if r % p == 0:
            t, pk = 1, 1
            while r % p == 0:
                r //= p; pk *= p; t += pk
            s *= t
        p += 1
    if r > 1:
        s *= r + 1
    return s

def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

M, Q = int(sys.argv[1]), int(sys.argv[2])
primes = [q for q in range(3, Q, 2) if isprime(q)]
cnt = {"a": 0, "b": 0, "c": 0}
bad = 0
for m in range(1, M, 2):
    s = sigma(m)
    if s >= 2 * m:
        continue
    D = 2 * m - s
    for q in primes:
        if m % q == 0:
            continue
        sq = q + 1
        if 2 * m <= q * D:
            cnt["a"] += 1
            for e in range(1, 5):
                if s * sigma(q ** e) >= 2 * m * q ** e:
                    bad += 1; print("BAD a", m, q, e)
        if s <= q * D:
            cnt["b"] += 1
            if s * sq > 2 * m * q:
                bad += 1; print("BAD b", m, q)
        if s * sq <= 2 * m * q and any(s * sigma(q ** e) > 2 * m * q ** e for e in range(2, 7)):
            cnt["c"] += 1
            ceil = -(-s // D)
            if not (s <= q * D < 2 * m and q == ceil):
                bad += 1; print("BAD c", m, q)
print("instances", cnt, "mismatches", bad)
sys.exit(1 if bad else 0)
