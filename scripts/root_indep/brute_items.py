#!/usr/bin/env python3
"""Session 205: which ledger items hold the brute-force numbers of a root (for compare_brute.py without rerunning the whole root).
Usage: brute_items.py BRUTE_FILE LEDGER
  BRUTE_FILE: brute_pnd output (one n per line, all with the same base^E and omega = K); LEDGER: notes/data/root-indep/K6-E1-chunks.txt.
Only finished lines count (exit=0, or the old session-199 lines without an exit field and without TIMEOUT).
Prints, per item, how many brute numbers it holds, then the run_chunk.sh arguments to regenerate the lists (CHUNK [LO,HI]).
Exit 0 if every brute number lies in exactly one finished item; 1 if some lie in none (not run yet) or in several (overlap)."""
import re
import sys
from collections import Counter


def odd_prime_factors(n):
    ps, p = [], 3
    while n % 2 == 0:
        n //= 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        ps.append(n)
    return ps


items = []
for line in open(sys.argv[2]):
    m = re.match(r'^chunk=(\S+)(?: range=(\d+),(\d+))?( exit=0 | secs=)', line)
    if not m:
        continue
    C = tuple(int(x) for x in m.group(1).split(','))
    R = (int(m.group(2)), int(m.group(3))) if m.group(2) else None
    if (C, R) not in [(c, r) for c, r in items]:  # a re-run line (same item, same sha) is the same item
        items.append((C, R))

cnt, none, multi = Counter(), [], []
for n in (int(x) for x in open(sys.argv[1]) if x.strip()[:1].isdigit()):
    q = odd_prime_factors(n)[1:]  # drop the base prime 3
    hits = [(C, R) for C, R in items
            if tuple(q[:len(C)]) == C and (R is None or (len(q) > len(C) and R[0] <= q[len(C)] < R[1]))]
    if not hits:
        none.append(n)
    elif len(hits) > 1:
        multi.append((n, hits))
    else:
        cnt[hits[0]] += 1
for (C, R), v in sorted(cnt.items(), key=lambda x: -x[1]):
    print(v, ','.join(map(str, C)), '' if R is None else f'{R[0]},{R[1]}')
print(f"brute numbers in exactly one finished item: {sum(cnt.values())}; in none: {len(none)} {none[:10]}; in several: {len(multi)} {multi[:3]}")
sys.exit(0 if not none and not multi else 1)
