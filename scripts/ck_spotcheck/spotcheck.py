#!/usr/bin/env python3
"""Independent spot-check of the published omega = 6 checkpoint (session 190).

Each checkpoint line repr((f, un, ud, j, q0)) records a subtree that owf decided True. Whether the line came
from the region bound or the exact ratio, owf only returns True for it if, for the FIXED prefix
M = prod p^e over f, every odd n = M * r with r a product of exactly j further distinct primes >= q0
(any exponents) that is primitive non-deficient is pseudoperfect (owf has no other way to return True).
This script re-checks the bounded slice "all extra exponents <= EMAX" of that claim with code that shares
nothing with owf:
  * plain enumeration of the completions with abundancy pruning (exact Fractions):
    a partial product is a proper divisor of n, so it must be deficient; with r primes left, all > p,
    A * (p/(p-1))^r > 2 is needed;
  * primitive non-deficient: sigma(n) >= 2n and n/p deficient for every p | n;
  * pseudoperfect: E = sigma(n) - 2n must be a subset sum of the proper divisors of n. Found by a DFS over the
    divisors in decreasing order with suffix-sum pruning, then RE-CHECKED by summing the witness
    (subset of distinct proper divisors, sum == E). A DFS that runs out of budget is reported as
    UNKNOWN (inconclusive), never as a pass.
Lines whose enumeration exceeds the node budget are reported as TOO_BIG and are not counted.
Usage: python3 -I spotcheck.py line "([], 1, 1, 6, 3)" EMAX NODEBUDGET   (calibration)
       python3 -I spotcheck.py relist OUT.txt EMAX NODEBUDGET   (re-check the lines listed in an earlier output)
       python3 -I spotcheck.py SEED NLINES EMAX NODEBUDGET CK.gz [CK.gz ...]
Output: one summary line per sampled line + totals. Exit 1 if a FAIL (non-pseudoperfect primitive
non-deficient completion, i.e. an odd weird number or a bug) is found.
"""
import ast, gzip, random, sys
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):  # deterministic for n < psi_12 = 3.18e23 (s248)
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


def sigma(fac):
    s = 1
    for p, e in fac:
        s *= sig_pp(p, e)
    return s


def value(fac):
    n = 1
    for p, e in fac:
        n *= p ** e
    return n


def deficient(fac):
    return sigma(fac) < 2 * value(fac)


def divisors(fac):
    ds = [1]
    for p, e in fac:
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def witness(fac, budget):
    """Subset of proper divisors summing to sigma(n)-2n, or None (no witness) / 'UNKNOWN' (budget)."""
    n = value(fac)
    E = sigma(fac) - 2 * n
    ds = divisors(fac)[:-1][::-1]  # proper, decreasing
    suf = [0] * (len(ds) + 1)
    for i in range(len(ds) - 1, -1, -1):
        suf[i] = suf[i + 1] + ds[i]
    nodes = [0]
    out = []

    def go(i, x):
        if x == 0:
            return True
        nodes[0] += 1
        if nodes[0] > budget:
            raise TimeoutError
        if i == len(ds) or suf[i] < x:
            return False
        # skip divisors larger than x
        while i < len(ds) and ds[i] > x:
            i += 1
        if i == len(ds) or suf[i] < x:
            return False
        out.append(ds[i])
        if go(i + 1, x - ds[i]):
            return True
        out.pop()
        return go(i + 1, x)

    try:
        ok = go(0, E)
    except (TimeoutError, RecursionError):
        return 'UNKNOWN'
    if not ok:
        return None
    assert len(set(out)) == len(out) and sum(out) == E and all(n % d == 0 and d < n for d in out)
    return out


def check_line(f, j, q0, emax, node_budget, wit_budget, stats, window=True):
    """Enumerate completions; returns 'OK', 'TOO_BIG' or raises on FAIL."""
    nodes = [0]
    found = []

    def rec(fac, A, r, qmin):
        nodes[0] += 1
        if nodes[0] > node_budget:
            raise TimeoutError
        if r == 0:
            if A < 2:
                return
            # primitive: n/p deficient for every p | n
            for i, (p, e) in enumerate(fac):
                g = fac[:i] + ([(p, e - 1)] if e > 1 else []) + fac[i + 1:]
                if not deficient(g):
                    stats['nonprim'] += 1
                    return
            found.append(list(fac))
            return
        if r == 1 and window:
            last_prime_window(fac, A, qmin)
            return
        # bound: every later factor sigma(q^e)/q^e < q/(q-1) <= qmin/(qmin-1)
        q = qmin
        while True:
            if A * Fraction(q, q - 1) ** r <= 2:
                return
            if is_prime(q):
                for e in range(1, emax + 1):
                    B = A * Fraction(sig_pp(q, e), q ** e)
                    if r > 1 and B >= 2:
                        # proper divisor non-deficient: no primitive completion with this or larger e
                        break
                    rec(fac + [(q, e)], B, r - 1, q + 2)
            q += 2

    def first_q(pred, lo):
        # smallest q >= lo with pred(q), pred monotone (False...False True...True); pred(huge) is True
        hi = max(lo, 3)
        while not pred(hi):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if pred(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    def last_prime_window(fac, A, qmin):
        # Last prime q (e = 1..emax). g_e(q) = sigma(q^e)/q^e is strictly decreasing in q, so:
        #   non-deficient:  A g_e(q) >= 2           <=>  q <= qhi (qhi + 1 = first q with A g_e(q) < 2)
        #   n/p deficient:  A_p g_e(q) < 2  (p | M) <=>  q >= first q with that property
        #   n/q deficient:  A g_{e-1}(q) < 2        <=>  q >= first q with that property
        # Only odd primes in [max(lower bounds, qmin), qhi] are tested; the primitivity test of rec() is re-run on
        # every leaf anyway, so the window only skips q that would be rejected.
        for e in range(1, emax + 1):
            g = lambda q, e=e: Fraction(sig_pp(q, e), q ** e)
            qhi = first_q(lambda q: A * g(q) < 2, 3) - 1
            lo = qmin
            for i, (p, ep) in enumerate(fac):
                Ap = A * Fraction(sig_pp(p, ep - 1) * p, sig_pp(p, ep))
                lo = max(lo, first_q(lambda q: Ap * g(q) < 2, 3))
            if e > 1:
                lo = max(lo, first_q(lambda q: A * Fraction(sig_pp(q, e - 1), q ** (e - 1)) < 2, 3))
            q = lo if lo % 2 else lo + 1
            while q <= qhi:
                nodes[0] += 1
                if nodes[0] > node_budget:
                    raise TimeoutError
                if is_prime(q) and all(q != p for p, _ in fac):
                    rec(fac + [(q, e)], A * g(q), 0, q + 2)
                q += 2

    A0 = Fraction(sigma(f), value(f))
    if A0 >= 2:
        stats['prefix_abundant'] += 1
        return 'OK', 0
    try:
        rec(list(f), A0, j, q0 if q0 % 2 else q0 + 1)
    except TimeoutError:
        return 'TOO_BIG', nodes[0]
    for fac in found:
        w = witness(fac, wit_budget)
        if w == 'UNKNOWN':
            stats['unknown'] += 1
            stats['unknown_list'].append(fac)
        elif w is None:
            print('FAIL (not pseudoperfect):', fac, flush=True)
            stats['fail'] += 1
        else:
            stats['pp'] += 1
    stats['leaves'] += len(found)
    return 'OK', len(found)


def main():
    if sys.argv[1] == 'line':  # calibration: python3 -I spotcheck.py line "(f, un, ud, j, q0)" EMAX NODEBUDGET
        f, un, ud, j, q0 = ast.literal_eval(sys.argv[2])
        stats = dict(pp=0, unknown=0, fail=0, leaves=0, nonprim=0, prefix_abundant=0, unknown_list=[])
        r = check_line(f, j, q0, int(sys.argv[3]), int(sys.argv[4]), 200000, stats)
        print(r, {k: v for k, v in stats.items() if k != 'unknown_list'}, flush=True)
        sys.exit(1 if stats['fail'] else 0)
    if sys.argv[1] == 'relist':  # re-check the lines of an earlier output: relist OUT.txt EMAX NODEBUDGET
        lines = [l[l.index('(['):].strip() for l in open(sys.argv[2]) if l.startswith(('OK ', 'TOO_BIG '))]
        emax, node_budget = int(sys.argv[3]), int(sys.argv[4])
        sample = lines
    else:
        seed, nlines, emax, node_budget = map(int, sys.argv[1:5])
        files = sys.argv[5:]
        lines = []
        for fn in files:
            with gzip.open(fn, 'rt') as fh:
                lines += [l.strip() for l in fh if l.strip()]
        rng = random.Random(seed)
        sample = rng.sample(lines, min(nlines, len(lines)))
    stats = dict(pp=0, unknown=0, fail=0, leaves=0, nonprim=0, prefix_abundant=0, unknown_list=[])
    res = dict(OK=0, TOO_BIG=0)
    for l in sample:
        f, un, ud, j, q0 = ast.literal_eval(l)
        before = (stats['pp'], stats['unknown'], stats['fail'])
        r, cnt = check_line(f, j, q0, emax, node_budget, 200000, stats)
        res[r] += 1
        print(r, cnt, 'pp=%d unknown=%d fail=%d' % tuple(stats[k] - b for k, b in zip(('pp', 'unknown', 'fail'), before)),
              l, flush=True)
    print('TOTAL lines', len(lines), 'sampled', len(sample), res,
          {k: v for k, v in stats.items() if k != 'unknown_list'}, flush=True)
    for fac in stats['unknown_list'][:20]:
        print('UNKNOWN', fac)
    sys.exit(1 if stats['fail'] else 0)


if __name__ == '__main__':
    main()
