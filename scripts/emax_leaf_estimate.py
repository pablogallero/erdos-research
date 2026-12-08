#!/usr/bin/env python3
"""Leaf-count estimate (session 164) for scripts/bounded_exp_omega6_check.py, BEFORE launching a long run
(lesson of session 160). Same DFS over the first K-1 primes (imported logic re-implemented, same pruning),
but the last prime is not enumerated: for each exponent e the admissible q form an interval [qlo, qmax]
(see last_prime in bounded_exp_omega6_check.py); its number of primes is counted exactly when the window
is short (<= EXACT_W) and estimated by (qmax - qlo) / ln(sqrt(qlo*qmax)) otherwise.
Output: total estimated leaves (= numbers to test), split by (p1^e1, p2) for chunking, and the biggest windows.
Usage: python3 -I emax_leaf_estimate.py K EMAX
"""
import sys, math
from fractions import Fraction
K = int(sys.argv[1]); EMAX = int(sys.argv[2])
EXACT_W = 20000


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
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


def f(q, e):
    return Fraction(sig_pp(q, e), q ** e)


total = 0.0
by_chunk = {}
big = []
prefixes = 0


def last_prime(fac, A, p0):
    global total
    sub = [A * f(p, e - 1) / f(p, e) for (p, e) in fac]
    for e in range(1, EMAX + 1):
        if A * f(p0, e) < 2:
            continue
        lo, hi = p0, p0
        while A * f(hi, e) >= 2:
            hi *= 2
        while hi - lo > 1:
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
        lo, hi = p0 - 1, qmax
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid >= p0 and prim(mid):
                hi = mid
            else:
                lo = mid
        qlo = hi
        if qmax - qlo <= EXACT_W:
            c = sum(1 for q in range(qlo | 1, qmax + 1, 2) if is_prime(q))
        else:
            c = (qmax - qlo) / math.log(math.sqrt(qlo * qmax))
        total += c
        key = (fac[0], fac[1][0])
        by_chunk[key] = by_chunk.get(key, 0) + c
        big.append((c, fac, e, qlo, qmax))
        if len(big) > 400:
            big.sort(reverse=True); del big[40:]


def dfs(fac, A, p0):
    global prefixes
    j = K - len(fac)
    if j == 1:
        prefixes += 1
        last_prime(fac, A, p0)
        return
    q = p0
    while True:
        if A * Fraction(q, q - 1) ** j <= 2:
            return
        if is_prime(q):
            for e in range(1, EMAX + 1):
                A2 = A * f(q, e)
                if A2 >= 2:
                    break
                dfs(fac + [(q, e)], A2, q + 2)
                if len(fac) == 1:
                    print(f"progress: {fac} p2={q}^{e} total={total:.4g} prefixes={prefixes}", file=sys.stderr, flush=True)
        q += 2


dfs([], Fraction(1), 3)
print(f"K={K} EMAX={EMAX} prefixes={prefixes} estimated leaves={total:.6g}")
for k, v in sorted(by_chunk.items(), key=lambda kv: -kv[1])[:30]:
    print("chunk", k, f"{v:.4g}")
big.sort(reverse=True)
for b in big[:15]:
    print("window", f"{b[0]:.4g}", b[1:])
