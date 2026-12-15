#!/usr/bin/env python3
"""Interval-split coverage certificates for `3 ∤ n, omega = 7` (session 213), the data for `ichk` in
ErdosResearch/CoprimeThreeSevenCert.lean.

Same claim as cover_tree.py (every exponent vector a >= 1 over {5,...,19,q} is non-abundant or >= a listed primitive),
but each child of a coordinate covers an exponent INTERVAL [l, u) (or [l, oo)), which makes the tree 10-20x smaller.

Checker semantics (mirrors the Lean `ichk`): a state is (coordinate i with interval [l, hi), hi = 0 meaning oo;
num/den = abundancy bound of the decided coordinates; w = prod p_j^lo_j over them). A certificate is
  L           : leaf. NA: num * B_i * prod_{j>i} p_j/(p_j-1) <= 2 den (B_i = sigma(p^(hi-1))/p^(hi-1), or p/(p-1) if hi = oo),
                or COV: some primitive number divides w * p_i^l * prod_{j>i} p_j;
  S(u, c1, c2): split [l, hi) into [l, u) (c1) and [u, hi) (c2);
  N(c)        : decide coordinate i (num *= B_i, w *= p_i^l) and go to coordinate i+1 with interval [1, oo).
Construction: greedy maximal intervals. Whether a state can be closed at all is decided exactly and fast:
it can iff num/den * M <= 2, where M = sup of the abundancy over the extended points (coordinates in N ∪ {oo}) of the
remaining coordinates that no active primitive covers (memoised on the set of minimal active tails).

Usage: python3 -I interval_cert.py WITNESS_FILE [--emit OUT.txt]
Prints per prime set the node count; --emit writes one line per set: `q <prefix-encoded certificate>`
(L = leaf, N = next, S<u> = split at u, prefix order).
"""
import sys
import os
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover_tree import load, sigma_pp, abundant  # noqa: E402

sys.setrecursionlimit(100000)


def minimal(tails):
    ts = sorted(set(tails))
    out = []
    for t in ts:
        if not any(all(a <= b for a, b in zip(s, t)) for s in out):
            out.append(t)
    return tuple(sorted(out))


def make(primes, prims):
    k = len(primes)
    for v in prims:
        assert abundant(primes, v)
    tailNR = [Fraction(1)] * (k + 1)
    for j in range(k - 1, -1, -1):
        tailNR[j] = tailNR[j + 1] * Fraction(primes[j], primes[j] - 1)
    memo = {}

    def max_ratio(i, T):
        """sup of prod_{j>=i} r_j over uncovered extended points; 0 if every point is covered."""
        if any(all(x <= 1 for x in t) for t in T):
            return Fraction(0)
        if not T:
            return tailNR[i]
        key = (i, T)
        if key in memo:
            return memo[key]
        p = primes[i]
        m0 = max(t[0] for t in T)
        best = Fraction(p, p - 1) * max_ratio(i + 1, minimal(t[1:] for t in T))
        for x in range(1, m0):
            sub = minimal(t[1:] for t in T if t[0] <= x)
            r = Fraction(sigma_pp(p, x), p ** x) * max_ratio(i + 1, sub)
            if r > best:
                best = r
        memo[key] = best
        return best

    def active(i, lo):
        return minimal(v[i:] for v in prims if all(v[j] <= lo[j] for j in range(i)))

    def closable(i, num, den, lo):
        return num * max_ratio(i, active(i, lo)) <= 2 * den

    def leaf(i, num, den, lo):
        if num * tailNR[i] <= 2 * den:
            return True
        return any(all(v[j] <= lo[j] for j in range(i)) and all(x <= 1 for x in v[i:]) for v in prims)

    def build(i, num, den, lo):
        assert closable(i, num, den, lo)
        if leaf(i, num, den, lo):
            return 'L'
        p = primes[i]
        pieces = []
        l = 1
        while True:
            if closable(i + 1, num * p, den * (p - 1), lo + (l,)):
                pieces.append((l, 0, build(i + 1, num * p, den * (p - 1), lo + (l,))))
                break
            u = l + 1
            assert closable(i + 1, num * sigma_pp(p, l), den * p ** l, lo + (l,)), (primes, lo, l)
            while closable(i + 1, num * sigma_pp(p, u), den * p ** u, lo + (l,)):
                u += 1
            e = u - 1
            pieces.append((l, u, build(i + 1, num * sigma_pp(p, e), den * p ** e, lo + (l,))))
            l = u
        # a piece whose next state is a leaf is a leaf at this level; otherwise N(sub)
        enc = [('L' if s == 'L' else ('N', s)) for (_, _, s) in pieces]
        cert = enc[-1]
        for (l0, u0, _), c in zip(reversed(pieces[:-1]), reversed(enc[:-1])):
            cert = ('S', u0, c, cert)
        return cert

    assert closable(0, 1, 1, ()), primes
    return build(0, 1, 1, ())


def count(c):
    if c == 'L':
        return 1
    if c[0] == 'N':
        return 1 + count(c[1])
    return 1 + count(c[2]) + count(c[3])


def encode(c, out):
    if c == 'L':
        out.append('L')
    elif c[0] == 'N':
        out.append('N')
        encode(c[1], out)
    else:
        out.append('S%d' % c[1])
        encode(c[2], out)
        encode(c[3], out)


def check(primes, prims, c):
    """Independent replay of the certificate semantics (exact integers, like the Lean checker)."""
    k = len(primes)
    ms = []
    for v in prims:
        m = 1
        for p, e in zip(primes, v):
            m *= p ** e
        ms.append(m)

    def tN(j):
        r = 1
        for p in primes[j:]:
            r *= p
        return r

    def tD(j):
        r = 1
        for p in primes[j:]:
            r *= p - 1
        return r

    def covers(w):
        return any(w % m == 0 for m in ms)

    def bnd(p, hi):
        return (p, p - 1) if hi == 0 else (sigma_pp(p, hi - 1), p ** (hi - 1))

    def go(i, l, hi, num, den, w, c):
        if i == k:
            return num <= 2 * den or covers(w)
        p = primes[i]
        bN, bD = bnd(p, hi)
        if c == 'L':
            return num * bN * tN(i + 1) <= 2 * den * bD * tD(i + 1) or covers(w * p ** l * tN(i + 1))
        if c[0] == 'N':
            return go(i + 1, 1, 0, num * bN, den * bD, w * p ** l, c[1])
        return go(i, l, c[1], num, den, w, c[2]) and go(i, c[1], hi, num, den, w, c[3])

    return go(0, 1, 0, 1, 1, 1, c)


def main():
    sets = load(sys.argv[1])
    assert sorted(sets) == [(5, 7, 11, 13, 17, 19, q) for q in (23, 29, 31, 37)], sorted(sets)
    lines = []
    bad = 0
    for primes in sorted(sets):
        prims = sorted(sets[primes])
        c = make(primes, prims)
        ok = check(primes, prims, c)
        bad += not ok
        enc = []
        encode(c, enc)
        print(primes[-1], 'nodes', count(c), 'replay', 'OK' if ok else 'FAIL', flush=True)
        lines.append('%d %s' % (primes[-1], ' '.join(enc)))
    if '--emit' in sys.argv:
        with open(sys.argv[sys.argv.index('--emit') + 1], 'w') as fh:
            fh.write('\n'.join(lines) + '\n')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
