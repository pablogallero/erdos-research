#!/usr/bin/env python3
"""Independent check of Kawane v3, Theorem 3 (second half): a squarefree odd weird n with 3 ∤ n has ω(n) ≥ 11.

Session 183. Exact integer/Fraction arithmetic only, no floats.
Argument:
  * squarefree odd n with 3 ∤ n has abundancy ∏ (1 + 1/p) over its primes p ≥ 5; with ω ≤ 8 this is at most
    ∏_{p=5..29} (1 + 1/p) < 2, so n is deficient;
  * an odd squarefree n is never perfect (σ(n) = ∏ (p + 1) is divisible by 2^ω, 2n only by 2), so a weird n with
    ω ≤ 10 has a primitive abundant divisor m (squarefree, 3 ∤ m, 9 ≤ ω(m) ≤ 10), and m pseudoperfect ⇒ n pseudoperfect;
  * this script enumerates ALL such m exactly and finds for each one an explicit set of distinct proper divisors
    summing to σ(m) − 2m (the complement then sums to m), re-checked exactly.
Primitive for squarefree m: removing any single prime makes it deficient (abundancy is monotone in the prime set).
"""
from fractions import Fraction as F
import sys


def isprime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def nextprime(p):
    p += 1
    while not isprime(p):
        p += 1
    return p


TWO = F(2)


def upper(x, p, j):
    """Upper bound for x · ∏ (1 + 1/q) over j distinct primes q ≥ p (consecutive odd integers from p)."""
    r = x
    for i in range(j):
        r *= F(p + 2 * i + 1, p + 2 * i)
    return r


def enumerate_sets(K):
    out = []

    def dfs(x, primes, q, j):
        if x >= TWO:                      # a proper subset is already non-deficient: not primitive
            return
        if j == 1:
            # last prime r ≥ q with x (r+1)/r > 2  ⇔  r (2 − x) < x
            r = q
            while r * (TWO - x) < x:
                if isprime(r):
                    out.append(primes + [r])
                r += 2
            return
        p = q
        while upper(x, p, j) > TWO:
            dfs(x * F(p + 1, p), primes + [p], nextprime(p), j - 1)
            p = nextprime(p)

    dfs(F(1), [], 5, K)
    return out


def abund(ps):
    r = F(1)
    for p in ps:
        r *= F(p + 1, p)
    return r


def primitive(ps):
    if abund(ps) <= TWO:
        return False
    return all(abund([p for p in ps if p != r]) < TWO for r in ps)


def divisors(ps):
    ds = [1]
    for p in ps:
        ds = ds + [d * p for d in ds]
    return sorted(ds)


def witness(target, items, budget=2_000_000):
    """Distinct items (sorted descending) summing to target; DFS with suffix-sum pruning."""
    items = sorted(items, reverse=True)
    suf = [0] * (len(items) + 1)
    for i in range(len(items) - 1, -1, -1):
        suf[i] = suf[i + 1] + items[i]
    steps = [0]
    chosen = []

    def go(i, t):
        if t == 0:
            return True
        steps[0] += 1
        if i == len(items) or suf[i] < t or steps[0] > budget:
            return False
        if items[i] <= t:
            chosen.append(items[i])
            if go(i + 1, t - items[i]):
                return True
            chosen.pop()
        return go(i + 1, t)

    return list(chosen) if go(0, target) else None


def main():
    sys.setrecursionlimit(10000)
    # ω ≤ 8 is deficient
    assert abund([5, 7, 11, 13, 17, 19, 23, 29]) < TWO
    total = 0
    bad = 0
    for K in (9, 10):
        sets = [ps for ps in enumerate_sets(K) if primitive(ps)]
        for ps in sets:
            n = 1
            for p in ps:
                n *= p
            ds = divisors(ps)
            sigma = sum(ds)
            delta = sigma - 2 * n
            assert delta > 0
            w = witness(delta, ds[:-1])
            ok = w is not None and len(set(w)) == len(w) and sum(w) == delta \
                and all(n % d == 0 and d < n for d in w)
            if not ok:
                bad += 1
                print("NO WITNESS", ps)
            else:
                print(K, n, "*".join(map(str, ps)), "delta", delta, "witness", "+".join(map(str, sorted(w))))
        print(f"# omega={K}: {len(sets)} primitive abundant squarefree with 3 ∤ n")
        total += len(sets)
    print(f"# total {total}, without witness {bad}")
    print("OK" if bad == 0 else "FAIL")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
