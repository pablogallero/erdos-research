#!/usr/bin/env python3
"""Coverage-tree certificate for `3 ∤ n, ω(n) = 7` (session 212), the data for a Lean proof.

For each of the four prime sets {5, 7, 11, 13, 17, 19, q} (q = 23, 29, 31, 37), every exponent vector a >= 1 must be
either NON-ABUNDANT (σ(n) <= 2n) or componentwise >= one of the primitive vectors listed in
notes/data/coprime3-omega7-witnesses.txt (whose numbers are pseudoperfect by the listed excess witnesses).

The tree has a fixed shape, so that a Lean checker can replay it: at coordinate i the children are the exact
exponents 1 .. c_i - 1 and the region [c_i, oo). A node is a leaf when
  NA : prod_{exact} σ(p^a)/p^a * prod_{region or undecided} p/(p-1) <= 2   (all members are non-abundant), or
  COV: some primitive P has P <= lo componentwise (lo = exact value, region start, or 1 if undecided).
c_i = 1 + max_P P[i] (over the primitives of that prime set). Exact integer arithmetic only.

Usage: python3 -I cover_tree.py WITNESS_FILE [--emit OUT]
Prints per prime set: c, node count, leaf counts, and fails (exit 1) if a node at depth 7 is neither NA nor COV.
With --emit, writes the per-set data (primes, c, primitive vectors) as a small text file for the Lean generator.
"""
import sys
from fractions import Fraction


def sigma_pp(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def load(path):
    sets = {}
    with open(path) as fh:
        for line in fh:
            if line.startswith('#') or not line.strip():
                continue
            parts = [s.strip() for s in line.split('|')]
            primes = tuple(int(x) for x in parts[0].split())
            exps = tuple(int(x) for x in parts[1].split())
            sets.setdefault(primes, []).append(exps)
    return sets


def abundant(primes, exps):
    s, n = 1, 1
    for p, a in zip(primes, exps):
        s *= sigma_pp(p, a)
        n *= p ** a
    return s > 2 * n


def check_set(primes, prims):
    k = len(primes)
    # sanity: each listed vector is abundant and primitive (lowering any coordinate >= 2 makes it non-abundant)
    for v in prims:
        assert abundant(primes, v), (primes, v)
        for i in range(k):
            if v[i] >= 2:
                w = list(v); w[i] -= 1
                assert not abundant(primes, w), ("not primitive", primes, v)
    c = [1 + max(v[i] for v in prims) for i in range(k)]
    stats = {'nodes': 0, 'NA': 0, 'COV': 0, 'fail': 0}

    def rec(i, num, den, lo):
        # num/den: bound on the abundancy of decided coordinates (exact: σ(p^a)/p^a, region: p/(p-1))
        stats['nodes'] += 1
        rn, rd = num, den
        for j in range(i, k):
            rn *= primes[j]; rd *= primes[j] - 1
        if rn <= 2 * rd:
            stats['NA'] += 1
            return
        full = lo + [1] * (k - i)
        if any(all(full[j] >= v[j] for j in range(k)) for v in prims):
            stats['COV'] += 1
            return
        if i == k:
            stats['fail'] += 1
            print('FAIL', primes, lo)
            return
        p = primes[i]
        for a in range(1, c[i]):
            rec(i + 1, num * sigma_pp(p, a), den * p ** a, lo + [a])
        rec(i + 1, num * p, den * (p - 1), lo + [c[i]])

    rec(0, 1, 1, [])
    return c, stats


def main():
    path = sys.argv[1]
    sets = load(path)
    assert sorted(sets) == [(5, 7, 11, 13, 17, 19, q) for q in (23, 29, 31, 37)], sorted(sets)
    total = 0
    bad = 0
    out = []
    for primes in sorted(sets):
        prims = sorted(sets[primes])
        c, st = check_set(primes, prims)
        total += st['nodes']
        bad += st['fail']
        print(primes[-1], 'primitives', len(prims), 'c', c, st)
        out.append((primes, c, prims))
    print('total nodes', total, 'fails', bad)
    if '--emit' in sys.argv:
        with open(sys.argv[sys.argv.index('--emit') + 1], 'w') as fh:
            for primes, c, prims in out:
                fh.write('set ' + ' '.join(map(str, primes)) + ' | c ' + ' '.join(map(str, c)) + '\n')
                for v in prims:
                    fh.write('  ' + ' '.join(map(str, v)) + '\n')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
