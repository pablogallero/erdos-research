#!/usr/bin/env python3
"""Session 252: case accounting of A. Regnier's claim "no odd weird n with omega(n) <= 7" (github.com/AndrewRegnier/erdos-470, commit 7580fedc).

Own code, no code of that repository is used or run.  It recomputes from the definitions, in exact arithmetic:
  1. the prime supports that can be non-deficient with seven primes, in the two sectors 3^2 5^2 p... (7 absent) and 3^2 7 p r... (5 absent),
     given the position floors that the claim takes from earlier searches (positions 4..7 >= 19, 29, 47, 53);
  2. for each support, the subset sums of the proper divisors of a small seed, its central interval, and the missing sums below it
     (= the only values that sigma(N) - 2N can take in the argument of the claim);
  3. that every pair (support, missing sum) is in the claim's list of 351 equations (inventory.txt) or among its 26 remaining rows.
It does NOT check the position floors, the lifting argument, or that any equation has no solution.

Usage: python3 -I accounting_check.py INVENTORY   (upstream7/inventory.txt of the commit above; read as data only)
Exit code 0: every pair is accounted for.  1: something is missing.
"""
import ast
import sys
from fractions import Fraction as F


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def next_primes(lo, k, used):
    out = []
    n = lo
    while len(out) < k:
        if is_prime(n) and n not in used:
            out.append(n)
        n += 1
    return out


def saturated(primes):
    x = F(1)
    for p in primes:
        x *= F(p, p - 1)
    return x


def fill(floors, used, start):
    """Smallest increasing primes, not in `used`, above `start`, with the i-th at least floors[i]."""
    out = []
    for f in floors:
        start = next_primes(max(f, start + 1), 1, used)[0]
        out.append(start)
    return out


def divisors(fac):
    ds = [1]
    for p, e in fac:
        ds = [d * p**i for d in ds for i in range(e + 1)]
    return sorted(ds)


def missing_sums(fac):
    """(m, T, c, holes): the subset sums of the proper divisors of m contain [c, T - c], c minimal; holes = missing sums in (0, c)."""
    ds = divisors(fac)
    m, proper = ds[-1], ds[:-1]
    t, bits = sum(proper), 1
    for d in proper:
        bits |= bits << d
    miss = [i for i in range(t // 2 + 1) if not bits >> i & 1]      # the set is symmetric about t/2
    # largest missing value that is still "low": the interval has to reach the middle, so c = (last missing value <= t/2) + 1
    c = miss[-1] + 1 if miss else 0
    return m, t, c, miss


inv = {}
for line in open(sys.argv[1]):
    if line.startswith('{'):
        continue
    f = line.split(' ', 6)
    kind, rank, p, r, e, rest = f[1], int(f[2]), int(f[3]), int(f[4]), int(f[5]), f[6]
    base = ast.literal_eval(rest[:rest.index(']') + 1])
    inv.setdefault((kind, rank), {})[(p, r, e)] = base
print('inventory:', {k: len(v) for k, v in sorted(inv.items())}, 'total', sum(len(v) for v in inv.values()))

# The 26 rows left by the reduction (table in constructive/seven.md), plus the square row (11, 7) that the same file closes separately.
left5 = {11: [2, 22], 13: [2], 17: [2, 7, 11], 19: [2, 7, 11], 23: [2, 22], 29: [2, 22], 31: [2]}
left7 = {(11, 19): [2, 6], (11, 23): [2, 6], (11, 29): [6], (13, 19): [2, 6, 18], (13, 23): [2, 6], (17, 19): [2, 6]}
print('rows left by the reduction:', sum(map(len, left5.values())) + sum(map(len, left7.values())))
left5[11] = [2, 7, 22]

FLOORS = [19, 29, 47, 53]     # positions 4..7, inputs of the claim
bad = []

# Sector 5: 3^2 5^2 p, four more primes.
print('\nsector 3^2 5^2 p (no 7):')
ps = []
for p in filter(is_prime, range(11, 400)):
    if saturated([3, 5, p] + next_primes(p + 1, 4, ())) > 2:      # without the position floors: the weakest hypothesis
        ps.append(p)
print('third primes possible without using the floors:', ps, len(ps))
pos5 = {(p, e) for (p, r, e) in inv[('pos5', 7)]}
fresh = {(p, e) for (p, r, e) in inv[('fresh22', 7)]}
n5 = 0
for p in ps:
    m, t, c, holes = missing_sums([(3, 2), (5, 2), (p, 1)])
    status = {e: ('left' if e in left5.get(p, []) else 'inv' if (p, e) in pos5 | fresh else 'MISSING') for e in holes}
    n5 += len(holes)
    bad += [(5, p, e) for e, s in status.items() if s == 'MISSING']
    print(f'  p={p:2d}: m={m}, width/m={(t - 2 * c + 1) / m:.3f}, holes {status}')

# Sector 7: 3^x 7 p r, three more primes.
print('\nsector 3^x 7 p r (no 5):')
pairs = []
for p in filter(is_prime, range(11, 400)):
    for r in filter(is_prime, range(max(p + 1, FLOORS[0]), 2000)):
        if saturated([3, 7, p, r] + fill(FLOORS[1:], (), r)) > 2:
            pairs.append((p, r))
        else:
            break
print('pairs (p, r) allowed by the floors:', len(pairs))
have7 = set(inv[('signed7', 7)]) | set(inv[('new7', 7)])
union, n7, minwidth = set(), 0, 9
for p, r in pairs:
    tail = fill(FLOORS[1:], (), r)
    rest = saturated([7, p, r] + tail)
    x = 2
    while F(3**(x + 1) - 1, 2 * 3**x) * rest <= 2:                 # smallest exponent of 3 that can reach index 2
        x += 1
    m, t, c, holes = missing_sums([(3, min(x, 3)), (7, 1), (p, 1), (r, 1)])
    minwidth = min(minwidth, (t - 2 * c + 1) / m)
    union |= set(holes)
    n7 += len(holes)
    for e in holes:
        if e not in left7.get((p, r), []) and (p, r, e) not in have7:
            bad.append((7, p, r, e))
print('smallest width/m:', round(minwidth, 4), '; union of the holes:', sorted(union))
print(f'\nequations needed: {n5} (sector 5) + {n7} (sector 7); not accounted for: {bad}')
sys.exit(1 if bad else 0)
