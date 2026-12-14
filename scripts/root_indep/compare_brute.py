#!/usr/bin/env python3
"""Compare enum_root.py --list outputs (root 3^E, K) with brute_pnd output (all odd primitive non-deficient n <= B with omega = K).
Usage: compare_brute.py B BRUTE_FILE ENUM_FILE [ENUM_FILE ...]   (each ENUM_FILE is one root; E is read from its lines)"""
import sys

B = int(sys.argv[1])
brute = [int(x) for x in open(sys.argv[2]) if x.strip()]
bad = 0
for f in sys.argv[3:]:
    lines = [l.split() for l in open(f) if l[0].isdigit()]
    tail = [l for l in open(f) if l.startswith('K=')]
    E = int(tail[0].split('^')[1].split(':')[0].split()[0])
    enum = {int(l[0]) for l in lines if int(l[0]) <= B}
    br = set()
    for n in brute:
        v, t = 0, n
        while t % 3 == 0:
            t //= 3
            v += 1
        if v == E:
            br.add(n)
    miss, extra = br - enum, enum - br
    bad += len(miss) + len(extra)
    print(f"{f}: E={E} enum<=B {len(enum)} brute {len(br)} missing {sorted(miss)[:5]} extra {sorted(extra)[:5]}")
print("MISMATCHES", bad)
sys.exit(1 if bad else 0)
