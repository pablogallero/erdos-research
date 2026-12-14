#!/usr/bin/env python3
"""Session 204: does a chunk ledger (notes/data/root-indep/K6-E1-chunks.txt) cover the WHOLE root, with no overlap?

A ledger item is a finished line "chunk=C [range=LO,HI] ... weird 0, unknown 0" (exit=0, or no exit field in the first
v1 lines); TIMEOUT lines are ignored. Item C = every prime sequence of the root that starts with the primes C; item
C + range = those whose next prime p satisfies LO <= p < HI (enum_root.py --chunk / --last-range).

Check, from the root (empty chunk) down: a node C that is not an item must have each prime p that can follow C covered
exactly once, either by a range item of C or by the node C+(p,) (itself an item or covered recursively). The primes that
can follow C are those below the exact window end W(C): the largest p with rho_lim(st) * (p/(p-1))^r > 2 over every state
st that enum_root.prime_dfs reaches at node C before choosing p (its DFS is replayed from the root along C's primes, with the
prefix branching of split_below at every level, exactly, no sampling), r = free primes left. Ranges are compared to [C_last + 1, W(C)] as intervals; only the primes outside the ranges
are walked one by one. Gaps and overlaps are printed; the exit code is 0 only if the cover is complete and disjoint.
Session 205: an item whose next prime lies beyond W(C) (never reached by the root's DFS) is reported as OUTSIDE WINDOW and also fails the check.

Usage: check_cover.py LEDGER [K=6] [E=1] [--list-gaps]
"""
import os
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import enum_root as er  # noqa: E402

sys.setrecursionlimit(10000)


def parse(path):
    whole, ranges, total, bad = {}, {}, 0, []
    for line in open(path):
        if not line.startswith('chunk=') or 'TIMEOUT' in line:
            continue
        m = re.match(r'chunk=([0-9,]+)(?: range=(\d+),(\d+))? .*primitive non-deficient (\d+), weird (\d+), unknown (\d+)', line)
        if not m or (' exit=' in line and ' exit=0 ' not in line):
            bad.append(line.strip())
            continue
        c = tuple(int(x) for x in m.group(1).split(','))
        n, w, u = int(m.group(4)), int(m.group(5)), int(m.group(6))
        if w or u:
            bad.append(line.strip())
        total += n
        if m.group(2):
            ranges.setdefault(c, []).append((int(m.group(2)), int(m.group(3)), n))
        else:
            if c in whole:
                bad.append('DUPLICATE ' + line.strip())
            whole[c] = n
    return whole, ranges, total, bad


def window_end(st, r):
    """Exact max p (or 0) with num * p^r > 2 den (p-1)^r over the states prime_dfs reaches from st before choosing p."""
    num, den = er.rho_nd(st)
    if num >= 2 * den:
        if not any(a < 0 for _, a in st):
            return 0
        if num == 2 * den:
            raise RuntimeError(f"EDGE {st}")
        return max([window_end(s, r) for s in er.split_below(st, er.threshold(st))] + [0])
    first = st[-1][0] + 1
    if num * first ** r <= 2 * den * (first - 1) ** r:
        return 0
    lo, hi = first, 2 * first
    while num * hi ** r > 2 * den * (hi - 1) ** r:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if num * mid ** r > 2 * den * (mid - 1) ** r:
            lo = mid
        else:
            hi = mid
    return lo


def window_end_path(c, K, E):
    """Exact max next prime over EVERY state enum_root.prime_dfs reaches at node c, replaying its DFS from the root along
    the primes of c (including the prefix branching done at the earlier levels, which can fix exponents of c's primes)."""
    def dfs(st):
        num, den = er.rho_nd(st)
        r = K - len(st)
        if num >= 2 * den:
            if not any(a < 0 for _, a in st):
                return 0
            if num == 2 * den:
                raise RuntimeError(f"EDGE {st}")
            return max([dfs(s) for s in er.split_below(st, er.threshold(st))] + [0])
        if len(st) - 1 == len(c):
            return window_end(st, r)
        p = c[len(st) - 1]
        if p <= st[-1][0] or num * p ** r <= 2 * den * (p - 1) ** r:
            return 0  # this state never reaches node c
        return dfs(st + ((p, -1),))
    return dfs(((3, E),))


class Cover:
    def __init__(self, whole, ranges, K, E):
        self.whole, self.ranges, self.K, self.E = whole, ranges, K, E
        self.gaps, self.overlaps, self.outside = [], [], []
        self.items = list(whole) + list(ranges)
        self.prefixes = {d[:k] for d in self.items for k in range(len(d) + 1)}

    def node(self, c):
        """True iff node c is covered; records gaps/overlaps."""
        if c in self.whole:
            for d in self.items:  # anything strictly below an item overlaps it
                if len(d) >= len(c) and d[:len(c)] == c and (d != c or d in self.ranges):
                    self.overlaps.append((c, d))
            return True
        r = self.K - 1 - len(c)
        if r == 0 or c not in self.prefixes:  # nothing ran below c: one gap for the whole node (not walked)
            self.gaps.append((c, 'no item'))
            return False
        last = c[-1] if c else 3
        W = window_end_path(c, self.K, self.E)
        ok = True
        rs = sorted(self.ranges.get(c, []))
        for (a, b, _), (a2, b2, _) in zip(rs, rs[1:]):
            if a2 < b:
                self.overlaps.append((c, f'ranges {a},{b} and {a2},{b2}'))
        holes, cur = [], last + 1  # the parts of [last+1, W] outside every range
        for a, b, _ in rs:
            if a > cur:
                holes.append((cur, min(a, W + 1)))
            cur = max(cur, b)
        if cur <= W:
            holes.append((cur, W + 1))
        kids = sorted({d[len(c)] for d in self.prefixes if len(d) > len(c) and d[:len(c)] == c})
        for q in kids:  # session 205: an item the root's DFS can never reach would be counted but never checked
            if q > W:
                self.outside.append((c, q, W))
        for q in kids:  # children chunks inside a range overlap it
            if any(a <= q < b for a, b, _ in rs):
                self.overlaps.append((c, c + (q,)))
        for a, b in holes:
            # every prime of [a, b) must be a child node; walk from prime to prime, jumping over uncovered stretches
            ks = [q for q in kids if a <= q < b]
            p = a
            while True:
                p = p if p % 2 else p + 1
                while p < b and not er.is_prime(p):
                    p += 2
                if p >= b:
                    break
                if p in ks:
                    if not self.node(c + (p,)):
                        ok = False
                    p += 1
                    continue
                nxt = min([q for q in ks if q > p] + [b])
                self.gaps.append((c, f'next primes in [{p},{nxt}) (first {p}) have no item'))
                ok = False
                p = nxt
        return ok


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    path = args[0]
    K = int(args[1]) if len(args) > 1 else 6
    E = int(args[2]) if len(args) > 2 else 1
    whole, ranges, total, bad = parse(path)
    C = Cover(whole, ranges, K, E)
    ok = C.node(())
    for b in bad:
        print('BAD LINE', b)
    print(f"items: {len(whole)} whole chunks + {sum(len(v) for v in ranges.values())} ranges; numbers {total}")
    print(f"gaps: {len(C.gaps)}, overlaps: {len(C.overlaps)}")
    if '--list-gaps' in sys.argv:
        for g in C.gaps:
            print('GAP', ','.join(map(str, g[0])), g[1])
    for o in C.overlaps[:20]:
        print('OVERLAP', o)
    for c, q, W in C.outside[:20]:
        print('OUTSIDE WINDOW', ','.join(map(str, c + (q,))), f'(window end of {",".join(map(str, c)) or "root"} is {W})')
    complete = ok and not C.gaps and not C.overlaps and not C.outside and not bad
    print('COVER COMPLETE AND DISJOINT' if complete else 'NOT COMPLETE')
    sys.exit(0 if complete else 1)


if __name__ == '__main__':
    main()
