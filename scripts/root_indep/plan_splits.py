#!/usr/bin/env python3
"""Session 204: plan the remaining work of option H (root 3^1) as items of bounded size, from estimate_size.py.

For each chunk: if its estimated size is <= TARGET it is one item; otherwise it is split into ranges of the free prime right
after the chunk (enum_root --last-range), cutting [p_last + 1, HI_END) at geometric midpoints until each range's estimate is
<= TARGET; a range shorter than MINW that is still too heavy becomes one chunk per prime in it (planned the same way). The ranges of one chunk are disjoint and cover [p_last + 1, HI_END); the
script checks that HI_END exceeds every prime-window end met by the estimator (else it stops), so the cover is complete.
Estimates only size the items: the evidence is the enum_root.py run of each item (run_chunk.sh -> ledger line).

Usage: plan_splits.py CHUNK [CHUNK ...] [--target=250000] [--hiend=1000000000000]
Output: one line per item "CHUNK RANGE EST" (RANGE = LO,HI or '-' for the whole chunk), for scripts/root_indep/run_plan.sh.
"""
import math
import os
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from estimate_size import Est  # noqa: E402
from enum_root import is_prime  # noqa: E402

MINW = 64


def estimate(chunk, lr, seed=1):
    vals, top = [], 0
    for i in range(2):
        R = Est(6, 1, chunk, random.Random(seed + i), 600, 2.0, 4, 200, lr)
        R._w = 1.0
        vals.append(R.est(((3, 1),)))
        top = max(top, R.maxtop)
    return sum(vals) / len(vals), top


def plan(chunk, target, hiend, out):
    whole, top = estimate(chunk, None)
    if top >= hiend:
        sys.exit(f"window end {top} >= HI_END {hiend} for {chunk}: raise --hiend")
    name = ','.join(map(str, chunk))
    if whole <= target:
        out.append(f"{name} - {whole:.0f}")
        return
    todo = [(chunk[-1] + 1, hiend)]
    while todo:
        lo, hi = todo.pop(0)
        e, _ = estimate(chunk, (lo, hi))
        if e <= target:
            out.append(f"{name} {lo},{hi} {e:.0f}")
            continue
        if hi - lo < MINW:  # narrow but heavy: one chunk per prime of the range (they partition it), each planned again
            for p in range(lo, hi):
                if is_prime(p):
                    plan(chunk + (p,), target, hiend, out)
            continue
        mid = math.isqrt(lo * min(hi, top + 1))  # geometric midpoint of the part of the range that can hold primes
        mid = max(lo + 1, min(hi - 1, mid))
        todo[0:0] = [(lo, mid), (mid, hi)]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = dict(a[2:].split('=', 1) for a in sys.argv[1:] if a.startswith('--'))
    target, hiend = int(opts.get('target', 250000)), int(opts.get('hiend', 10 ** 12))
    for c in args:
        out = []
        plan(tuple(int(x) for x in c.split(',')), target, hiend, out)
        print('\n'.join(out), flush=True)


if __name__ == '__main__':
    main()
