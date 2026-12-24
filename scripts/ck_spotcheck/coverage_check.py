#!/usr/bin/env python3
"""Session 256: do the checkpoint lines of the omega = 6 search cover every finished root, with no gap?

The logs say "root 3^E done", but a root that was resumed after a restart logs only the counters of its last part, and two workers
append to one file.  This program does not use the logs or any code of the search.  It takes the checkpoint lines of depth 3 as
claims ("this subtree is closed") and rebuilds the three levels above them from the definitions, in exact rational arithmetic.

A line is repr((f, un, ud, j, q0)): f = [(p1, e1), (p2, e2), (p3, e3)], un/ud = U, an upper bound for sigma(n)/n over the prefix part
of n, j = 6 - len(f) primes still to choose, all >= q0.  Each (p, e) is exact (factor sigma(p^e)/p^e in U) or a region, "exponent
>= e" (factor p/(p-1) in U), so f and U say what the line claims: every odd n with omega(n) = 6 that matches the prefix
is deficient or pseudoperfect.  A node of depth 1 or 2 is accepted here if one of these holds:
  * sigma(M) >= 2M for M = prod p^e: every completion is a multiple of a non-deficient number with fewer primes (section 2 of the note);
  * for every prime q >= q0 there is an e >= 1 such that the region child (q, >= e) and the exact children (q, 1) ... (q, e-1) are all
    accepted (depth 3: are lines of the checkpoint), up to a prime q from which U * prod p/(p-1) < 2, the product being over the j
    least primes >= q: then every completion with a next prime >= q is deficient.  (The search uses a weaker bound, over q, q+2, ...)
Lines of depth 1 and 2 are not trusted: they are recomputed, and a line that the lines below it do not justify is a problem.

What it proves: if every depth-3 line is right, then so is every root reported as covered.  It does not check the depth-3 lines
(spotcheck.py samples them), but it counts those that are closed at once by one of the two bounds, which it does verify.

Usage: python3 -I scripts/ck_spotcheck/coverage_check.py [--roots=FILE] CK.gz [CK.gz ...]
  FILE: per-root results (default notes/data/omega6-v2-roots.txt).  Roots 3^E listed as DONE must be covered.  If a root is listed as
  CLOSED, the region 3^(>= E) and the branch without the prime 3 must be covered too, i.e. the whole search.
Exit code: 0 = every finished root is covered, 1 = a gap or a malformed line (printed).
"""
import ast
import gzip
import os
import re
import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

K, DEPTH, LIMIT = 6, 3, 2 * 10 ** 6
SIEVE = bytearray([1]) * LIMIT
SIEVE[0] = SIEVE[1] = 0
for i in range(2, int(LIMIT ** .5) + 1):
    if SIEVE[i]:
        SIEVE[i * i::i] = bytes(len(range(i * i, LIMIT, i)))
PRIMES = [i for i in range(3, LIMIT) if SIEVE[i]]
INDEX = {p: i for i, p in enumerate(PRIMES)}


@lru_cache(maxsize=None)
def exact(p, e):
    return F(p ** (e + 1) - 1, (p - 1) * p ** e)


def load(files):
    lines, bad, total = set(), [], 0
    for name in files:
        with gzip.open(name, 'rt') as fh:
            for raw in fh:
                total += 1
                try:
                    f, un, ud, j, q0 = ast.literal_eval(raw)
                    f = tuple((int(p), int(e)) for p, e in f)
                    ok = j == K - len(f) and 1 <= len(f) <= DEPTH and q0 == f[-1][0] + 2 and all(p in INDEX and e >= 1 for p, e in f)
                    ok = ok and all(a[0] < b[0] for a, b in zip(f, f[1:])) and (f, F(un, ud)) not in lines
                except (ValueError, SyntaxError, TypeError, IndexError):
                    ok = False
                if ok:
                    lines.add((f, F(un, ud)))
                else:
                    bad.append(raw.strip()[:150])
    return lines, bad, total


class Cover:
    def __init__(self, lines):
        self.lines, self.gaps = lines, []
        self.trail = []  # the depth-3 lines of the cover (a failed region child takes its lines back)
        self.seen = {}  # depth-2 nodes already found covered -> their part of the trail

    def deficient_from(self, U, j, q):
        """U * (product of p/(p-1) over the j least primes >= q) < 2."""
        i = INDEX[q]
        num, den = U.numerator, U.denominator
        for p in PRIMES[i:i + j]:
            num, den = num * p, den * (p - 1)
        return num < 2 * den

    def node(self, f, A, U):
        """Is the node covered?  f = prefix with the least exponents, A = sigma(M)/M for them, U = the upper bound."""
        if A >= 2:
            return True
        if len(f) == DEPTH:
            if (f, U) in self.lines:
                self.trail.append((f, U))
                return True
            return False
        if (f, U) in self.seen:
            self.trail += self.seen[f, U]
            return True
        start = len(self.trail)
        j = K - len(f)
        i = INDEX[f[-1][0]] + 1 if f else 0
        while not self.deficient_from(U, j, PRIMES[i]):
            q, e, mark = PRIMES[i], 1, len(self.trail)
            while not self.node(f + ((q, e),), A * exact(q, e), U * F(q, q - 1)):
                del self.trail[mark:]
                if not self.node(f + ((q, e),), A * exact(q, e), U * exact(q, e)):
                    if len(f) == DEPTH - 1:
                        self.gaps.append((f, str(U), q, e))
                    return False
                e, mark = e + 1, len(self.trail)
            i += 1
        if len(f) == DEPTH - 1:
            self.seen[f, U] = self.trail[start:]
        return True


def main():
    opts = [a for a in sys.argv[1:] if a.startswith('--')]
    files = [a for a in sys.argv[1:] if not a.startswith('--')]
    if not files:
        sys.exit(__doc__)
    rootfile = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'notes', 'data', 'omega6-v2-roots.txt')
    for o in opts:
        rootfile = o.split('=', 1)[1] if o.startswith('--roots=') else sys.exit(f'unknown option {o}')
    status = {int(m[1]): m[2] for m in re.finditer(r'^(\d+) (DONE|CLOSED) ', open(rootfile).read(), re.M)}
    lines, bad, total = load(files)
    depth = Counter(len(f) for f, _ in lines)
    print(f'{total} lines, {len(lines)} well formed and distinct (depth 1, 2, 3: {depth[1]}, {depth[2]}, {depth[3]}), {len(bad)} malformed or repeated')
    cover, problems = Cover(lines), [f'malformed or repeated line: {b}' for b in bad]

    # the roots
    done = sorted(e for e, s in status.items() if s == 'DONE')
    covered = []
    for e in done:
        cover.gaps = []
        if cover.node(((3, e),), exact(3, e), exact(3, e)):
            covered.append(e)
        else:
            problems.append(f'root 3^{e} is listed as DONE but not covered: {cover.gaps[-1:]}')
    print(f'roots listed as DONE: {len(done)}; covered by the depth-3 lines: {len(covered)}')
    for e in sorted(e for e, s in status.items() if s == 'CLOSED'):
        cover.gaps = []
        ok = cover.node(((3, e),), exact(3, e), F(3, 2))
        # no prime 3: the first prime is >= 5, and the node "no prime chosen yet, next prime >= 5" is closed by the bound over 5 ... 19
        ok3 = cover.deficient_from(F(1), K, 5)
        rest = [x for x in range(1, e) if x not in covered]
        print(f'CLOSED at {e}: region 3^(>= {e}) covered: {ok}; no factor 3: deficient: {ok3}; roots below {e} not covered: {rest}')
        if not (ok and ok3 and not rest):
            problems.append(f'CLOSED at {e}, but the whole search is not covered {cover.gaps[-1:]}')

    # the lines of depth 1 and 2 follow from the lines of depth 3
    used = len(set(cover.trail))
    for f, U in sorted(lines):
        if len(f) < DEPTH:
            A = F(1)
            for p, e in f:
                A *= exact(p, e)
            cover.gaps = []
            if not cover.node(f, A, U):
                problems.append(f'line of depth {len(f)} not justified by the lines below it: {f}, U = {U}, {cover.gaps[-1:]}')

    # depth-3 lines that need no search, and lines whose U does not fit their prefix
    now = [0, 0]
    for f, U in lines:
        A, fits = F(1), {F(1)}
        for p, e in f:
            A *= exact(p, e)
            fits = {x * y for x in fits for y in (exact(p, e), F(p, p - 1))}
        if U not in fits:
            problems.append(f'U = {U} is neither exact nor a region bound for {f}')
        if len(f) == DEPTH:
            if A >= 2:
                now[0] += 1
            elif cover.deficient_from(U, K - DEPTH, PRIMES[INDEX[f[-1][0]] + 1]):
                now[1] += 1
    print(f'depth-3 lines: {used} used by the cover of the finished roots; verified here without any search: {now[0]} (prefix not deficient) + '
          f'{now[1]} (every completion deficient); taken as claims: {depth[3] - sum(now)}')
    for p in problems[:20]:
        print('PROBLEM', p)
    print(f'{len(problems)} problem(s)')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
