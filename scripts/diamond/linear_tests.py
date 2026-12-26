#!/usr/bin/env python3
"""Linear algebra on diamond-saturated families: checks of the proved lemma, and tests of two CONJECTURES.

  linear_tests.py classes N K [W W2]   all interior families with at most K members (one per class; see interior_data.py)
  linear_tests.py random N SECONDS     random interior families
  linear_tests.py special              the families `large`, `fan` and `comb` of interior_data.py, and blow-ups (below)
  linear_tests.py trees M [LIST]       trees: families with {} and without [M]. LIST: output of `tree_min list M`
                                       (all of them); without it, random ones for 30 seconds
  linear_tests.py control              families for which the tests must FAIL

Needs python-sat for the first two modes. Each set S is the 0/1 vector of its points.

Tested on interior families (A: minimal members; M: middle sets over the maximal bottoms, as in DiamondInterior.lean):
  span    A and M span the space of the points of A             (eq_zero_of_inA in DiamondLinear.lean, proved)
  whole   the members span Q^n                                  (DiamondSaturated.eq_zero, proved)
  bases   CONJECTURE: two disjoint bases of Q^n among the members. It would give |F| >= 2n. The same over GF(2)
  affine  CONJECTURE, stronger: the vectors (S, 1) contain two disjoint independent sets with min(|F|, 2n + 2) members in all
Two disjoint independent sets of the largest total size: the rank of the matrix with rows (r_S v_S, s_S v_S), r_S and s_S random
(matroid union). A random choice can only give a rank that is too small, so a success is a proof (over a field of
2^61 elements, or 2^61 - 1); a failure would need a second look.

Tested on trees, with r the rank of the maximal members (leaves) and U the number of members with one next member above:
  rank    CONJECTURE: 2 (M - r) <= U. As r <= #leaves, it implies 2 #leaves + U >= 2M (conjecture 2 of the note)
  label   the step from a member with one next member to that one adds one point, its label (short proof by hand)
Counted, but not a conjecture: "sign". Let a be a vector, not 0, with sum 0 over every leaf and sum <= 0 over [M]. In nearly
all trees some label has a > 0 (at least two if the sum over [M] is < 0; also one with a < 0 if it is 0). This is REFUTED:
it fails for 60 of the 11 888 trees with M = 5, for example {}, 1, 12, 13, 124, 134, 125, 135, 45, 245, 2345.

blow_up: if the point y is in no minimal member and in all maximal ones, replace each step S -> S + y by S -> S + y -> S + y + t,
and add the new point t to all other members with y. Checked here: the result is saturated.
"""
import collections
import itertools
import os
import random
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interior_sat import inc, lt, saturated  # noqa: E402

RNG, PRIME = random.Random(1), (1 << 61) - 1
SIGN = collections.Counter()  # the refuted statement on trees: how often it holds (when the leaves have rank M - 1)


class Prime:
    """The integers modulo 2^61 - 1."""
    @staticmethod
    def times(a, b):
        return a * b % PRIME

    @staticmethod
    def minus(a, b):
        return (a - b) % PRIME

    @staticmethod
    def inverse(a):
        return pow(a, -1, PRIME)


class Binary:
    """The field with 2^61 elements: polynomials over GF(2) modulo x^61 + x^5 + x^2 + x + 1."""
    @staticmethod
    def times(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a, b = a << 1, b >> 1
            if a >> 61:
                a ^= 1 << 61 | 0b100111
        return out

    @staticmethod
    def minus(a, b):
        return a ^ b

    @classmethod
    def inverse(cls, a):
        out = 1
        for _ in range(60):  # a^(2^61 - 2)
            a = cls.times(a, a)
            out = cls.times(out, a)
        return out


def rank(rows, field):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        i = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        inv = field.inverse(rows[r][c])
        for j in range(r + 1, len(rows)):
            if rows[j][c]:
                f = field.times(rows[j][c], inv)
                rows[j] = [field.minus(x, field.times(f, y)) if y else x for x, y in zip(rows[j], rows[r])]
        r += 1
    return r


def two_sets(rows, field):
    """The largest total size of two disjoint independent sets of rows (matroid union)."""
    out = []
    for v in rows:
        a, b = RNG.randrange(1, PRIME), RNG.randrange(1, PRIME)
        out.append([a * x for x in v] + [b * x for x in v])
    return rank(out, field)


def vector(points, s, one=False):
    return [s >> i & 1 for i in points] + [1] * one


def interior_failures(n, fam):
    from interior_data import half
    minimal, middle, _ = half(n, fam)
    covered = [i for i in range(n) if any(s >> i & 1 for s in minimal)]
    bad = []
    if rank([vector(covered, s) for s in minimal | middle], Prime) < len(covered):
        bad.append("span")
    if rank([vector(range(n), s) for s in fam], Prime) < n:
        bad.append("whole")
    for field in (Prime, Binary):
        if two_sets([vector(range(n), s) for s in fam], field) < 2 * n:
            bad.append("bases " + field.__name__)
        if two_sets([vector(range(n), s, True) for s in fam], field) < min(len(fam), 2 * n + 2):
            bad.append("affine " + field.__name__)
    return bad


def null_space(rows, m):
    """A basis of the vectors with product 0 with every row, over the rationals."""
    rows, pivots = [[Fraction(x) for x in r] for r in rows], []
    for c in range(m):
        r = len(pivots)
        i = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        rows[r] = [x / rows[r][c] for x in rows[r]]
        for j in range(len(rows)):
            if j != r and rows[j][c]:
                rows[j] = [x - rows[j][c] * y for x, y in zip(rows[j], rows[r])]
        pivots.append(c)
    basis = []
    for c in range(m):
        if c not in pivots:
            v = [Fraction(int(i == c)) for i in range(m)]
            for r, q in enumerate(pivots):
                v[q] = -rows[r][c]
            basis.append(v)
    return basis


def tree_failures(m, fam):
    children = {s: [] for s in fam}
    for s in fam:
        if s:
            children[max((t for t in fam if lt(t, s)), key=lambda t: bin(t).count("1"))].append(s)
    labels = [c[0] & ~s for s, c in children.items() if len(c) == 1]
    basis = null_space([vector(range(m), s) for s in fam if not children[s]], m)
    bad = ["label"] * any(bin(y).count("1") != 1 for y in labels) + ["rank"] * (2 * len(basis) > len(labels))
    if len(basis) == 1 and not bad:
        a = [-x for x in basis[0]] if sum(basis[0]) > 0 else basis[0]
        up = sum(a[y.bit_length() - 1] > 0 for y in labels)
        down = sum(a[y.bit_length() - 1] < 0 for y in labels)
        SIGN[up >= 2 if sum(a) else up > 0 and down > 0] += 1
    return bad


def random_tree(m):
    """{} and then every set but [m] that keeps the family free of diamonds, in random order."""
    fam, level, mix = [0], [RNG.random() for _ in range(m + 1)], RNG.choice([0, 0.3, 0.6, 2])
    use, weight = RNG.choice([0, 1]), [RNG.random() * RNG.choice([0, 1]) for _ in range(m)]
    order = {s: mix * RNG.random() + use * level[bin(s).count("1")] - sum(w for i, w in enumerate(weight) if s >> i & 1)
             for s in range(1, (1 << m) - 1)}
    for s in sorted(order, key=order.get):
        above, below = [x for x in fam if lt(s, x)], [x for x in fam if lt(x, s)]
        if not (any(inc(p, q) for p, q in itertools.combinations(below, 2))
                or any(inc(c, s) and lt(c, d) for d in above for c in fam)):
            fam.append(s)
    return fam


def blow_up(n, fam, y):
    t, keep = 1 << n, set(fam)
    return n + 1, sorted({s for s in keep if not s >> y & 1} | {s | t for s in keep if s >> y & 1}
                         | {s for s in keep if s >> y & 1 and s ^ 1 << y in keep})


def special():
    from interior_data import comb, fan, large_families
    for n in (5, 6, 7, 9, 12):
        for fam in large_families(n):
            yield f"large {n}", n, sorted(set(fam))
    for build in (fan, comb):
        for k in (2, 3, 4, 5):
            n, fam = build(k)
            yield f"{build.__name__} {k}", n, sorted(set(fam))
    # points 1 and 2 are in no minimal member and in all maximal ones (found by the solver in session 264)
    names = "3 4 5 6 24 35 36 56 124 135 136 156 1235 1236 1256 12345 12346 12456".split()
    n, fam = 6, sorted(sum(1 << int(c) - 1 for c in s) for s in names)
    yield "two common points", n, fam
    for step in range(6):
        n, fam = blow_up(n, fam, step % 2)
        yield f"blow-up {step + 1}", n, fam


def run(source, failures):
    count, bad = collections.Counter(), 0
    for name, n, fam in source:
        found = failures(n, fam)
        count[f"{len(fam)} members" if len(count) < 40 else "more"] += 1
        if found:
            bad += 1
            print("FAILS", name, n, found, fam)
    print(f"{sum(count.values())} families, {bad} with a failure")
    if SIGN:
        print(f"rank M - 1: {sum(SIGN.values())} trees, the refuted statement `sign` fails for {SIGN[False]}")
    return bad


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "classes":
        from interior_data import classes
        n, k, w, w2 = (list(map(int, sys.argv[2:])) + [0, 0])[:4]
        found = list(classes(n, k, 600, w, w2))
        print("list complete" if found.pop() else "list NOT complete")
        sys.exit(run((("class", n, f) for f in found), interior_failures) > 0)
    if mode == "random":
        from interior_data import random_family
        n, end = int(sys.argv[2]), time.time() + float(sys.argv[3])
        fams = iter(lambda: random_family(n, RNG) if time.time() < end else 0, 0)
        sys.exit(run((("random", n, f) for f in fams if f), interior_failures) > 0)
    if mode == "special":
        fams = list(special())
        assert all(saturated(n, f) and 0 not in f and (1 << n) - 1 not in f for _, n, f in fams if n <= 9)
        sys.exit(run(fams, interior_failures) > 0)
    if mode == "trees":
        m = int(sys.argv[2])
        if len(sys.argv) > 3:
            with open(sys.argv[3]) as f:
                masks = [int(line) for line in f]
            fams = ([0] + [s for s in range(1, 1 << m) if x >> s & 1] for x in masks)
        else:
            end = time.time() + 30
            fams = iter(lambda: random_tree(m) if time.time() < end else 0, 0)
        sys.exit(run((("tree", m, f) for f in fams), tree_failures) > 0)
    if mode == "control":
        star, chain = [0] + [1 << i for i in range(5)], [(1 << i) - 1 for i in range(6)]
        assert saturated(5, star) and saturated(5, chain)
        ok = all("bases Prime" in interior_failures(5, f) for f in (star, chain))
        # a tree that is not saturated: {1}, {2, 3} on three points
        ok &= "rank" in tree_failures(3, [0, 0b001, 0b110])
        print("control", "ok: the tests fail where they must" if ok else "BROKEN")
        sys.exit(not ok)
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
