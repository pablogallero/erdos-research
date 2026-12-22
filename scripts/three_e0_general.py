#!/usr/bin/env python3
"""Erdős #470, ω = 6: GENERAL scan for large closing exponents E0(m) (not only the Fermat family).

See notes/root-loop-3.md §2. For m coprime to 6 with 3σ(m) > 4m,
    E0(m) = min{e : 3^e·(3σ(m) − 4m) ≥ σ(m)},
and the root loop over the exponent of 3 cannot close before E* = sup{E0(m) : ω(m) = 5}.
scripts/three_e0_fermat.py only scans m = 5^a·17^b·257^c·65537^d·q. This script enumerates
m = p1^e1·p2^e2·p3^e3·p4^e4·q^h (5 ≤ p1 < … < p4 < q primes) in general:

  * p1, p2, p3 and their exponents by depth-first search, pruned with the limit bound
    (ρ can only reach the window around 4/3 if ρ_k·∏(next primes p/(p−1)) ≥ (4/3)/(1+DELTA));
  * p4 SOLVED for each exponent e4: the primes p4 > p3 with ρ4 = ρ3·σ(p4^e4)/p4^e4 within a factor
    (1 + DELTA) of 4/3 (an interval of a few integers; checked exactly);
  * q: if ρ4 < 4/3, for each h ≤ 3 the LARGEST prime q with 3σ(m) > 4m (this minimises G for that
    prefix and h, so nothing is lost by taking only it); if ρ4 ≥ 4/3 (or some ρ_k ≥ 4/3 already for
    k ≤ 3) the remaining primes can be taken arbitrarily large, and the supremum of E0 is the value
    for the prefix alone ("q → ∞", reported as such).

Every reported E0 is recomputed with exact integers. This is a LOWER BOUND for E* within the caps
(primes p1..p3 ≤ PMAX, exponents ≤ EMAX and p^-(e+1) ≥ 1e-30, prefixes with ρ4 within DELTA of 4/3).
It is not a proof that E* is not larger.

Usage: python3 -I scripts/three_e0_general.py [PMAX] [EMAX] [DELTA]
  defaults 70000 70 1e-8 1e-3 (4th argument EPS3: the window for the third-to-last prime p3 is
  ρ3 ∈ [(4/3)/(1+EPS3), 4/3), a heuristic cap). Env KM=4: the same scan for ω(m) = 4 (calibration on ω = 5).
  Prints the top results and a count per family (p1, p2, p3, p4).
"""
import math
import sys
import time

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 70000
EMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 70
DELTA = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-8
EPS3 = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-3
# KM = ω(m): 5 for the ω = 6 search (default), 4 for the ω = 5 calibration (known closing exponent 24)
import os
KM = int(os.environ.get("KM", "5"))
assert KM in (4, 5)
T = 4.0 / 3.0
TINY = 1e-30


def isprime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True  # deterministic for n < psi_12 = 3.18e23 (s248)


def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(5, n + 1) if b[i]]


def sig(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def f(p, e):  # σ(p^e)/p^e in floating point
    return (1.0 - p ** -(e + 1.0)) / (1.0 - 1.0 / p)


def exps(p):
    e = 1
    while e <= EMAX:
        yield e
        if p ** -(e + 1.0) < TINY:
            break
        e += 1


def e0(m, s):
    D = 3 * s - 4 * m
    if D <= 0:
        return None
    e = 0
    while 3 ** e * D < s:
        e += 1
    return e


PR = sieve(PMAX)
results = []  # (E0, description)
stats = {"wide": 0, "pref2": 0, "pref3": 0, "p4cand": 0, "q": 0, "inf": 0}
fam = {}


def record(E, desc, key):
    results.append((E, desc))
    if E >= fam.get(key, (0, ""))[0]:
        fam[key] = (E, desc)


def fmt(ps):
    return "·".join("%d^%d" % pe for pe in ps)


def solve_p(x, e):
    """real p > 1 with f(p, e) = x (x > 1). Newton on t = 1/p for g(t) = 1 + t + … + t^e = x
    (increasing and convex on [0, 1), so Newton from t0 = x − 1 ≥ root decreases monotonically to it)."""
    t = min(x - 1.0, 0.999999)
    for _ in range(100):
        g = (1.0 - t ** (e + 1)) / (1.0 - t)
        dg = sum(i * t ** (i - 1) for i in range(1, min(e, 60) + 1))
        nt = t - (g - x) / dg
        if nt <= 0:
            nt = t / 2
        if abs(nt - t) <= 1e-16 * t:
            t = nt
            break
        t = nt
    return 1.0 / t


def finish(ps, m, s):
    """ps = 4 prime powers, exact m, σ(m). Try the 5th prime."""
    key = tuple(p for p, _ in ps)
    if 3 * s >= 4 * m:  # ρ4 ≥ 4/3: q → ∞
        E = e0(m, s)
        stats["inf"] += 1
        record(E, fmt(ps) + "·q (q→∞)", key)
        return
    D = 4 * m - 3 * s
    p4 = ps[-1][0]
    for h in (1, 2, 3):
        # largest q with 3σ(m)σ(q^h) > 4m q^h ; σ(q^h)/q^h ≈ 1 + 1/q + …, bound ≈ 3s/D
        B = 3 * s // D + 2
        while B > p4 and 3 * s * sig(B, h) <= 4 * m * B ** h:
            B -= 1
        if B <= p4:
            continue
        q = B
        while q > p4 and not isprime(q):
            q -= 1
        if q <= p4:
            continue
        stats["q"] += 1
        E = e0(m * q ** h, s * sig(q, h))
        record(E, fmt(ps + [(q, h)]), key)


def window(x, lo_fac, hi_fac, pmin, emax):
    """(p, e) with p > pmin prime and f(p, e) ∈ [x·lo_fac, x·hi_fac] (checked in floating point
    with a 2-integer margin; callers recheck exactly)."""
    for e in range(1, emax + 1):
        if x * lo_fac <= 1.0:
            a = 1e30
        else:
            a = solve_p(x * lo_fac, e)  # largest p
        b = solve_p(x * hi_fac, e) if x * hi_fac > 1.0 else 1e30  # smallest p
        if a <= pmin:
            continue  # the window moves up with e
        lo = max(pmin + 1, int(b) - 2)
        hi = int(min(a, 1e30)) + 2
        if hi - lo > 10 ** 5:
            stats["wide"] += 1
            continue
        for p in range(lo | 1, hi + 1, 2):
            if isprime(p):
                yield p, e
        if b ** -(e + 1.0) < TINY:
            break


def level4(ps, m, s):
    stats["pref3"] += 1
    x = T * m / s
    for p, e in window(x, 1 / (1 + DELTA), 1 + DELTA, ps[-1][0], EMAX):
        mm, ss = m * p ** e, s * sig(p, e)
        if abs(3 * ss - 4 * mm) > 2 * DELTA * 4 * mm:
            continue
        stats["p4cand"] += 1
        finish(ps + [(p, e)], mm, ss)


def level3(ps, m, s):
    stats["pref2"] += 1
    x = T * m / s
    for p, e in window(x, 1 / (1 + EPS3), 1 + 1e-6, ps[-1][0], EMAX):
        mm, ss = m * p ** e, s * sig(p, e)
        if 3 * ss >= 4 * mm:  # rest → ∞
            if 3 * ss < 4 * mm * (1 + 1e-6):
                stats["inf"] += 1
                record(e0(mm, ss), fmt(ps + [(p, e)]) + "·… (rest → ∞)", tuple(q for q, _ in ps + [(p, e)]))
            continue
        level4(ps + [(p, e)], mm, ss)


def bound_next(rho, nmore, pmin):
    """upper bound of ρ after adding nmore primes > pmin (all exponents ∞)."""
    u, n = rho, pmin + 1
    for _ in range(nmore):
        while not isprime(n):
            n += 1
        u *= n / (n - 1)
        n += 1
    return u


def dfs(ps, m, s, k, start):
    # k = number of primes already chosen (0 or 1); chooses p1 and p2 exhaustively
    for idx in range(start, len(PR)):
        p = PR[idx]
        if bound_next(s / m * p / (p - 1), KM - 1 - k, p) < T:
            break
        for e in exps(p):
            mm, ss = m * p ** e, s * sig(p, e)
            if 3 * ss >= 4 * mm:
                break  # ρ ≥ 4/3 with ≤ 2 primes: excess far from 0, small E0
            if bound_next(ss / mm, KM - 2 - k, p) < T:
                continue
            if k == KM - 4:
                level3(ps + [(p, e)], mm, ss)
            else:
                dfs(ps + [(p, e)], mm, ss, k + 1, idx + 1)


t0 = time.time()
dfs([], 1, 1, 0, 0)
print("2-prefixes %d, windows too wide (skipped) %d" % (stats["pref2"], stats["wide"]))
results.sort(key=lambda r: -r[0])
print("KM=%d PMAX=%d EMAX=%d DELTA=%g EPS3=%g  (%.0f s)  3-prefixes %d, p4 candidates %d, q solved %d, q→∞ cases %d"
      % (KM, PMAX, EMAX, DELTA, EPS3, time.time() - t0, stats["pref3"], stats["p4cand"], stats["q"], stats["inf"]))
print("top closing exponents E0 (exact):")
for E, d in results[:15]:
    print("  E0 = %d  m = %s" % (E, d))
print("best per family (p1, p2, p3, p4), top 25:")
for key, (E, d) in sorted(fam.items(), key=lambda kv: -kv[1][0])[:25]:
    print("  %-40s E0 = %d  %s" % (key, E, d))
