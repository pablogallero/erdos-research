#!/usr/bin/env python3
"""Sanity / non-vacuity check of `ErdosResearch/KawaneHoles.lean` (session 210).

For small deficient m, compute the subset sums of the proper divisors of m, the core A (least c >= 1 with
[c, s(m) - c] all subset sums) and the low holes (values < A that are not subset sums). For n = m q^e (q prime,
q not dividing m, e in {1, 2}) with sigma(n) >= 2n, take delta = sigma(n) - 2n and apply the four bands with the code's
conditions (`certify_concrete_base`, cpp l. 755-830):
  1. A <= delta <= s - A;  2. m + A <= delta <= sigma(m) - A;  3. delta < A and delta not a hole;
  4. sigma(m) - A < delta < sigma(m) and sigma(m) - delta not a hole.
Whenever a band fires, n must be pseudoperfect (brute-force subset sum of the proper divisors of n equal to n).
Counts how often each band fires (non-vacuity) and reports any mismatch.
Odd m alone cannot fail (no odd weird number is that small), so by default m runs over ALL m (even ones too, where weird
numbers such as 70 = 2*5*7 exist) and q over all primes not dividing m; the bands do not use parity.
Negative controls (mutants that must be caught): `nohole` treats every low value as covered (bands 3 and 4 without the
hole test); `widen` lowers the band-1/2 bounds by one (A - 1 instead of A).
Usage: python3 -I scripts/kawane_v3_check/holes_band_check.py MMAX QMAX [odd|nohole|widen]
Exit 0: no mismatch and every band fired at least once (for a mutant: at least one mismatch, i.e. caught); 2 otherwise.
"""
import sys


def divisors(n):
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def subset_bits(vals, cap):
    bits = 1
    mask = (1 << (cap + 1)) - 1
    for v in vals:
        bits = (bits | (bits << v)) & mask
    return bits


def main():
    mmax, qmax = int(sys.argv[1]), int(sys.argv[2])
    mode = sys.argv[3] if len(sys.argv) > 3 else 'all'
    fired = [0, 0, 0, 0]
    checked = 0
    bad = []
    for m in (range(3, mmax + 1, 2) if mode == 'odd' else range(2, mmax + 1)):
        dm = divisors(m)
        sig = sum(dm)
        if sig >= 2 * m:
            continue
        pd = dm[:-1]
        s = sig - m
        bits = subset_bits(pd, s)
        ss = lambda x: 0 <= x <= s and (bits >> x) & 1 == 1
        # core: least c >= 1 such that every x in [c, s - c] is a subset sum
        A = 1
        for x in range(1, s // 2 + 1):
            if not ss(x):
                A = x + 1
        if 2 * A > s:
            continue  # no core
        holes = {x for x in range(1, A) if not ss(x)}
        if mode == 'nohole':
            holes = set()
        Aw = A - 1 if mode == 'widen' else A
        for q in range(2, qmax + 1):
            if m % q == 0 or not is_prime(q):
                continue
            for e in (1, 2):
                n = m * q ** e
                sn = sig * sum(q ** i for i in range(e + 1))
                if sn < 2 * n:
                    continue
                delta = sn - 2 * n
                band = None
                if Aw <= delta <= s - Aw:
                    band = 0
                elif m + Aw <= delta <= sig - Aw:
                    band = 1
                elif delta < A and delta not in holes:
                    band = 2
                elif sig - A < delta < sig and (sig - delta) not in holes:
                    band = 3
                if band is None:
                    continue
                fired[band] += 1
                checked += 1
                pdn = divisors(n)[:-1]
                if not (subset_bits(pdn, n) >> n) & 1:
                    bad.append((m, q, e, band, delta))
    print('checked', checked, 'band counts', fired, 'mismatches', len(bad))
    for b in bad[:20]:
        print('MISMATCH m=%d q=%d e=%d band=%d delta=%d' % b)
    if mode in ('nohole', 'widen'):
        print('mutant', mode, 'caught' if bad else 'NOT caught')
        sys.exit(0 if bad else 2)
    sys.exit(0 if not bad and all(fired) else 2)


if __name__ == '__main__':
    main()
