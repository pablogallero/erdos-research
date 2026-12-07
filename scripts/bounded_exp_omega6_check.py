#!/usr/bin/env python3
"""Independent check (session 157): every odd primitive non-deficient n with omega(n) = K and all
exponents <= EMAX is pseudoperfect.

It shares NO code with odd_weird_family.py / .c. It is a different algorithm: plain enumeration of the
(finite) set of such n, then a direct pseudoperfect test.
  * n is pseudoperfect iff the excess E = sigma(n) - 2n is a subset sum of the proper divisors of n
    (take the complement of a subset summing to n). A plain bitset over [0, E] is used.
  * Primitive non-deficient: sigma(n) >= 2n and n/p deficient for every prime p | n (the maximal proper
    divisors; abundancy is monotone under divisibility).
  * Pruning: a prefix with abundancy A and j primes still to choose, all > p, can only be completed to a
    non-deficient number if A * (p/(p-1))^j > 2 (every later factor sigma(q^e)/q^e < q/(q-1) < p/(p-1)).
    Every proper prefix must be deficient (it is a proper divisor).
All arithmetic is exact (integers / Fraction). Usage: python3 -I bounded_exp_omega6_check.py [K] [EMAX] [NMAX|-] [P2]
For K = 6, EMAX = 1 this re-derives the count of squarefree odd primitive abundant numbers with
omega = 6 claimed by github.com/shu195/odd-weird-sqfree-bound (14172) and checks they are pseudoperfect.
"""
import sys
from fractions import Fraction

K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
EMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 1
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3] != '-' else None  # calibration only: count n <= NMAX
# optional: only the branch with second prime p2 = P2 (to split long runs into resumable chunks)
P2 = int(sys.argv[4]) if len(sys.argv) > 4 else None


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    # deterministic Miller-Rabin for n < 3.3e24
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
    return True


def sig_pp(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def divisors(fac):
    ds = [1]
    for p, e in fac:
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def pseudoperfect(fac, n, s):
    E = s - 2 * n
    if E == 0:
        return True
    mask = (1 << (E + 1)) - 1
    bits = 1
    for d in sorted(divisors(fac)):
        if d >= n or d > E:
            continue
        bits = (bits | (bits << d)) & mask
        if bits >> E & 1:
            return True
    return False


stats = dict(found=0, perfect=0, pp=0, notpp=0, maxn=0, maxq=0, maxE=0)
bad = []


def check_leaf(fac):
    n, s = 1, 1
    for p, e in fac:
        n *= p ** e
        s *= sig_pp(p, e)
    if s < 2 * n or (NMAX is not None and n > NMAX):
        return
    # primitive: n/p deficient for every p
    for i, (p, e) in enumerate(fac):
        m, t = 1, 1
        for k, (r, f) in enumerate(fac):
            ff = f - 1 if k == i else f
            m *= r ** ff
            t *= sig_pp(r, ff)
        if t >= 2 * m:
            return
    stats['found'] += 1
    stats['maxn'] = max(stats['maxn'], n)
    stats['maxq'] = max(stats['maxq'], fac[-1][0])
    stats['maxE'] = max(stats['maxE'], s - 2 * n)
    if s == 2 * n:
        stats['perfect'] += 1
        bad.append(('PERFECT', fac))
    if pseudoperfect(fac, n, s):
        stats['pp'] += 1
    else:
        stats['notpp'] += 1
        bad.append(('WEIRD', fac))


def f(q, e):
    return Fraction(sig_pp(q, e), q ** e)


def last_prime(fac, A, p0):
    """j = 1: for each exponent e, the admissible q form an interval (all predicates are monotone in q,
    because sigma(q^e)/q^e decreases in q). Bounds by exact binary search; check_leaf re-checks exactly."""
    sub = []  # abundancy of the prefix with one exponent lowered by 1
    for i, (p, e) in enumerate(fac):
        sub.append(A * f(p, e - 1) / f(p, e))
    for e in range(1, EMAX + 1):
        # qmax: largest q with A * f(q,e) >= 2 (abundant / non-deficient)
        if A * f(p0, e) < 2:
            continue
        lo, hi = p0, p0
        while A * f(hi, e) >= 2:
            hi *= 2
        while hi - lo > 1:  # A*f(lo) >= 2 > A*f(hi)
            mid = (lo + hi) // 2
            if A * f(mid, e) >= 2:
                lo = mid
            else:
                hi = mid
        qmax = lo

        def prim(q):
            return A * f(q, e - 1) < 2 and all(s * f(q, e) < 2 for s in sub)
        if not prim(qmax):
            continue
        lo, hi = p0 - 1, qmax  # prim(hi) true; find smallest true
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid >= p0 and prim(mid):
                hi = mid
            else:
                lo = mid
        q = hi if hi % 2 else hi + 1
        while q <= qmax:
            if is_prime(q):
                check_leaf(fac + [(q, e)])
            q += 2


def dfs(fac, A, p0):
    j = K - len(fac)
    if j == 0:
        check_leaf(fac)
        return
    if j == 1:
        last_prime(fac, A, p0)
        return
    q = p0
    while True:
        # necessary: A * (q/(q-1))^j > 2 ; monotone decreasing in q
        if A * Fraction(q, q - 1) ** j <= 2:
            return
        if is_prime(q):
            for e in range(1, EMAX + 1):
                A2 = A * Fraction(sig_pp(q, e), q ** e)
                if j > 1 and A2 >= 2:
                    break  # proper prefix non-deficient: no primitive completion (larger e only worse)
                if len(fac) == 1 and P2 is not None and q != P2:
                    continue
                dfs(fac + [(q, e)], A2, q + 2)
                if len(fac) == 1:
                    print(f"progress: p2={q}^{e} done, {stats}", file=sys.stderr, flush=True)
        q += 2


dfs([], Fraction(1), 3)
print(f"K={K} EMAX={EMAX} NMAX={NMAX} P2={P2}", stats)
for b in bad[:20]:
    print(b)
sys.exit(1 if stats['notpp'] else 0)
