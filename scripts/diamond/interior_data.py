#!/usr/bin/env python3
"""Interior diamond-saturated families (neither {} nor [n] is a member): lists, checks and a conjecture.

  interior_data.py list N K [SECONDS]    all families with at most K members, one per class (permutations and complement)
  interior_data.py check N K [SECONDS]   the same families, each one tested (see below)
  interior_data.py points N K W W2 [SECONDS]   families with at most K members where W points are in no minimal member and
                                         W2 other points in all maximal ones; one per class (permutations only), tested
  interior_data.py random N SECONDS      random interior families, each one tested
  interior_data.py large N               known interior families with 2N and 2N + 2 members, each one tested
  interior_data.py control               families with {} as a member: some of the tests must FAIL on them

Needs python-sat (pip install python-sat); the encoding is the one of interior_sat.py. Every family found is checked again
from the definition. That the list is complete is only the solver's word.

Tested on each family F, with the names of ErdosResearch/DiamondInterior.lean (w = |unc F|, w' = |unc (dual F)|):
  half      |A u M| >= n - w, and the same for the dual          (card_lower, proved)
  isolated  a member minimal and maximal gives |F| >= 2n + 1     (two_mul_add_one_le_of_isolated, proved)
  disjoint  no member in M and in the dual M: |F| >= 2n - w - w' (two_mul_le_of_disjoint, proved)
  main      2|F| >= 3n + 2 - w - w'                              (three_mul_le, proved)
  outside   w and w' are at most 3(|F| - n) + 1                  (card_unc_le in DiamondInteriorLinear.lean, proved)
  linear    3|F| >= 4n                                           (four_mul_le in DiamondInteriorThird.lean, proved)
  most      with no isolated member: at most 2(|F| - n) members are maximal, and at most 2(|F| - n) minimal
                                                                 (card_maxM_le in DiamondInteriorThird.lean, proved)
  maximal   with no isolated member, at most |F| - n members are maximal, and at most |F| - n minimal
                                                                 (add_card_maxM_le in DiamondInteriorTree.lean, proved)
  fifths    5|F| + 4 >= 7n                                       (seven_mul_le in DiamondInteriorTwin.lean, proved)
  tree      2|F| >= 3n + 1 - min(w, w'), and 2|F| >= 3n + 2 if some member is in M and in the dual M
                          (three_mul_add_one_le, three_mul_add_two_le_of_inM_inM in DiamondInteriorTree.lean, proved)
  both      c = |unc F ^ unc (dual F)| is at most |F| - n + 1, and 2|F| + 1 + c >= 3n
                          (add_card_inter_le, three_mul_le_add_inter in DiamondInteriorTwin.lean, proved)
  sum       CONJECTURE: |F| >= n + w + w' + 3
  pairs     CONJECTURE: there are 2n different members, S_x and P_x for each point x, with
            S_x \\ T = {x} for some member T, and T' \\ P_x = {x} for some member T'
Also counted: the families where some point is in at least n members and outside at least n members. This holds for all
the small ones, but "large 7" gives a counterexample (16 members), so it is not a way to prove |F| >= 2n.
"""
import collections
import functools
import itertools
import operator
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interior_sat import encode, inc, lt, saturated  # noqa: E402


def size(x):
    return bin(x).count("1")


def name(n, x):
    return "".join(str(i + 1) for i in range(n) if x >> i & 1) or "-"


def half(n, fam):
    """Minimal members, middle sets over the maximal bottoms, and the number of points in no minimal member."""
    minimal = {x for x in fam if not any(lt(y, x) for y in fam)}
    pairs = [(p, q) for p, q in itertools.combinations(fam, 2)
             if inc(p, q) and any(lt(p, r) and lt(q, r) for r in fam)]
    bottoms = {p & q for p, q in pairs}  # every bottom of a diamond is inside one of these
    maximal = {b for b in bottoms if not any(lt(b, c) for c in bottoms)}
    middle = {s for p, q in pairs if p & q in maximal for s in (p, q)}
    covered = 0
    for a in minimal:
        covered |= a
    return minimal, middle, n - size(covered)


def largest_matching(adjacent):
    owner = {}

    def augment(u, seen):
        for v in adjacent[u]:
            if v not in seen:
                seen.add(v)
                if v not in owner or augment(owner[v], seen):
                    owner[v] = u
                    return True
        return False
    return sum(augment(u, set()) for u in range(len(adjacent)))


def has_pairs(n, fam):
    adjacent = [set() for _ in range(2 * n)]
    for s, t in itertools.permutations(fam, 2):
        d = s & ~t
        if size(d) == 1:
            x = d.bit_length() - 1
            adjacent[2 * x].add(s)
            adjacent[2 * x + 1].add(t)
    return largest_matching(adjacent) == 2 * n


def has_split(n, fam):
    inside = [sum(x >> i & 1 for x in fam) for i in range(n)]
    return any(min(c, len(fam) - c) >= n for c in inside)


def failures(n, fam):
    full = (1 << n) - 1
    a, m, w = half(n, fam)
    z, h, w2 = half(n, [full ^ x for x in fam])
    z, h, f = {full ^ x for x in z}, {full ^ x for x in h}, len(fam)
    k = f - n
    # points in no minimal member and in all maximal members
    c = size(full & ~functools.reduce(operator.or_, a, 0) & functools.reduce(operator.and_, z, full))
    tests = {
        "half": len(a | m) >= n - w and len(z | h) >= n - w2,
        "isolated": not a & z or f >= 2 * n + 1,
        "disjoint": bool(m & h) or f >= 2 * n - w - w2,
        "main": 2 * f >= 3 * n + 2 - w - w2,
        "outside": max(w, w2) <= 3 * (f - n) + 1,
        "linear": 3 * f >= 4 * n,
        "most": bool(a & z) or max(len(a), len(z)) <= 2 * k,
        "maximal": bool(a & z) or max(len(a), len(z)) <= k,
        "fifths": 5 * f + 4 >= 7 * n,
        "tree": 2 * f >= 3 * n + 1 - min(w, w2) and (not m & h or 2 * f >= 3 * n + 2),
        "both": c <= k + 1 and 2 * f + 1 + c >= 3 * n,
        "sum": f >= n + w + w2 + 3,
        "pairs": has_pairs(n, fam),
    }
    return [t for t, ok in tests.items() if not ok]


def classes(n, k, seconds, w=0, w2=0):
    """Yields one family per class; ends with True (list complete) or False (out of time).

    With w or w2, the first w points are in no minimal member and the last w2 in all maximal ones. This fixes the names of
    some points, so the symmetry clauses of the encoding must be left out: with them, families are lost."""
    from pysat.solvers import Cadical195
    full, start = (1 << n) - 1, time.time()
    solver = Cadical195(bootstrap_with=encode(n, k, symmetry=not (w or w2))[1])
    for i, x in itertools.product(range(n), range(1, full)):
        if i < w and x >> i & 1:  # x is not minimal
            solver.add_clause([-(x + 1)] + [y + 1 for y in range(1, full) if lt(y, x)])
        if i >= n - w2 and not x >> i & 1:  # x is not maximal
            solver.add_clause([-(x + 1)] + [y + 1 for y in range(1, full) if lt(x, y)])
    perms = [[sum(1 << p[i] for i in range(n) if x >> i & 1) for x in range(full + 1)]
             for p in itertools.permutations(range(n))]
    while time.time() - start < seconds:  # looked at between solver calls: one call can go past it
        if not solver.solve():
            yield True
            return
        model = solver.get_model()
        fam = [x for x in range(full + 1) if model[x] > 0]
        assert saturated(n, fam) and 0 not in fam and full not in fam and len(fam) <= k
        yield fam
        for g in {frozenset(q[x] ^ c for x in fam) for q in perms for c in ((0,) if w or w2 else (0, full))}:
            solver.add_clause([-(x + 1) for x in g])
    yield False


def random_family(n, rng):
    """A maximal diamond-free family (that is, a saturated one) built in random order, or None if it is not interior."""
    full, fam = (1 << n) - 1, []

    def creates(s):
        up, down = [x for x in fam if lt(s, x)], [x for x in fam if lt(x, s)]
        return (any(inc(b, c) for r in up for b, c in itertools.combinations([x for x in up if lt(x, r)], 2))
                or any(inc(b, c) for r in down for b, c in itertools.combinations([x for x in down if lt(r, x)], 2))
                or any(lt(a, c) and lt(c, d) for c in fam if inc(c, s) for a in down for d in up))
    level = [rng.random() for _ in range(n + 1)]
    for s in sorted(range(1, full), key=lambda x: 0.6 * rng.random() + level[size(x)] * rng.choice([0, 1, 2])):
        if not creates(s):
            fam.append(s)
    return fam if creates(0) and creates(full) else None


def large_families(n):
    """The two stars (2n members), and families with 2n + 2 members: a block Q of n - 3 points with a binary tree on it
    (2|Q| - 1 sets, from the points up to Q), and three more points a, b, c. In the last two, a is in no minimal member."""
    point, full = 1 << (n - 1), (1 << (n - 1)) - 1
    yield [full, point] + [full ^ 1 << i for i in range(n - 1)] + [point | 1 << i for i in range(n - 1)]
    q = n - 3
    block, a, b, c = (1 << q) - 1, 1 << q, 2 << q, 4 << q
    around = [b, c, a | b, a | c, b | c, block | a | b, block | a | c, block | b | c]

    def tree(lo, hi, cut):
        if hi - lo == 1:
            return [1 << lo]
        mid = cut(lo, hi)
        return [(1 << hi) - (1 << lo)] + tree(lo, mid, cut) + tree(mid, hi, cut)
    for extra in (a, block | a):
        yield around + [extra] + tree(0, q, lambda lo, hi: hi - 1)         # long chains
        yield around + [extra] + tree(0, q, lambda lo, hi: (lo + hi) // 2)  # balanced


def excess(n, fam):
    """Whether M and the dual M have a common member, and k - w - w'."""
    full = (1 << n) - 1
    (_, m, w), (_, h, w2) = half(n, fam), half(n, [full ^ x for x in fam])
    return bool(m & {full ^ x for x in h}), len(fam) - n - w - w2


def report(n, fams):
    count, split, bad, sizes = 0, 0, collections.Counter(), collections.Counter()
    for fam in fams:
        count += 1
        sizes[len(fam)] += 1
        split += has_split(n, fam)
        for t in failures(n, fam):
            bad[t] += 1
            print("  FAILS", t, " ".join(name(n, x) for x in fam))
    print(f"n={n}: {count} families, sizes {dict(sorted(sizes.items()))}, failures {dict(bad) or 'none'}, split in {split}")
    return bool(bad)


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("list", "check", "points", "random", "large", "control"):
        sys.exit(__doc__)
    mode = sys.argv[1]
    if mode == "control":
        for n in (4, 5, 6):
            chain = [(1 << k) - 1 for k in range(n + 1)]
            star = [0] + [1 << i for i in range(n)]
            for fam, must in ((chain, {"pairs", "linear", "both"}),
                              (star, {"pairs", "linear", "most", "maximal", "tree", "both"})):
                assert saturated(n, fam)
                if not must <= set(failures(n, fam)):
                    sys.exit(f"control passed a test it had to fail: n={n} {fam}")
        print("control ok (n = 4, 5, 6): chain and star, which contain {}, fail 'pairs', 'linear' and 'both';",
              "the star also fails 'most', 'maximal' and 'tree'")
        return
    n = int(sys.argv[2])
    if mode == "large":
        fams = [sorted(set(f)) for f in large_families(n)]
        assert all(saturated(n, f) and 0 not in f and (1 << n) - 1 not in f for f in fams)
        sys.exit(report(n, fams))
    if mode == "random":
        rng, end = random.Random(1), time.time() + float(sys.argv[3])
        fams = (f for f in iter(lambda: random_family(n, rng) if time.time() < end else 0, 0) if f)
        sys.exit(report(n, fams))
    if mode == "points":
        k, w, w2 = map(int, sys.argv[3:6])
        *fams, complete = classes(n, k, float(sys.argv[6]) if len(sys.argv) > 6 else 600, w, w2)
        bad = report(n, fams)
        for common, text in ((False, "is empty"), (True, "is not empty")):
            values = [v for c, v in (excess(n, f) for f in fams) if c == common]
            print(f"  M and dual M: intersection {text} in {len(values)}, smallest k - w - w' {min(values, default='-')}")
        print(f"n={n} K={k} W={w} W2={w2}: {len(fams)} classes,", "complete" if complete else "NOT complete (out of time)")
        sys.exit(bad or not complete)
    k, seconds = int(sys.argv[3]), float(sys.argv[4]) if len(sys.argv) > 4 else 600
    *fams, complete = classes(n, k, seconds)
    if mode == "list":
        for fam in sorted(fams, key=len):
            print(len(fam), " ".join(name(n, x) for x in sorted(fam, key=lambda x: (size(x), x))))
    bad = report(n, fams) if mode == "check" else False
    print(f"n={n} K={k}: {len(fams)} classes,", "complete" if complete else "NOT complete (out of time)")
    sys.exit(bad or not complete)


if __name__ == "__main__":
    main()
