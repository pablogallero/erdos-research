#!/usr/bin/env python3
"""Diamond-saturated families that contain [m] and not {}: is there one with few minimal members and few members?

Usage: tree_sat.py M MINIMAL MEMBERS [SECONDS]   at most MINIMAL minimal members and at most MEMBERS members in all
       tree_sat.py random M SECONDS              random families of this kind, tested against two CONJECTURES:
           at least M minimal members or at least 2M - 1 members;
           2 #(minimal members) + #(members with exactly one next member below) >= 2M

By complements this is the same as: {} is a member, [m] is not, and there are at most MINIMAL maximal members.
Needs python-sat. A family that is found is checked again from the definition. "none" is only the solver's word.
Used for the table "Families with [m]" in notes/diamond-saturation.md.
"""
import itertools
import os
import random
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interior_sat import inc, lt, saturated  # noqa: E402


def encode(m, minimal, members):
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    ids, sets, full = IDPool(), range(1 << m), (1 << m) - 1
    x = {s: ids.id(("in", s)) for s in sets}
    has = {s: ids.id(("contains a member", s)) for s in sets}
    bot = {s: ids.id(("inside two incomparable members", s)) for s in sets}
    clauses, meets = [[x[full]], [-x[0]]], {s: [] for s in sets}
    for p, q in itertools.combinations(sets, 2):
        if inc(p, q):
            t = ids.id(("both", p, q))
            clauses += [[-t, x[p]], [-t, x[q]]]
            meets[p & q].append(t)
            # [m] is above p and q, so a member below both gives a diamond
            clauses += [[-x[p], -x[q], -x[y]] for y in sets if y and not y & ~(p & q)]
    for s in sets:
        clauses.append([-bot[s]] + meets[s] + [bot[s | 1 << i] for i in range(m) if not s >> i & 1])
        clauses.append([-has[s], x[s]] + [has[s ^ 1 << i] for i in range(m) if s >> i & 1])
        middle = []  # s is a middle set: a member c, incomparable to s, and a member below both
        for c in sets:
            if inc(c, s):
                t = ids.id(("middle", s, c))
                clauses += [[-t, x[c]], [-t, has[s & c]]]
                middle.append(t)
        clauses.append([x[s], bot[s]] + middle)
    least = {s: ids.id(("minimal", s)) for s in sets if s}
    clauses += [[-x[s], least[s]] + [x[y] for y in sets if y and lt(y, s)] for s in least]
    for group, bound in ((least, minimal), (x, members)):
        clauses += CardEnc.atmost(lits=list(group.values()), bound=bound, vpool=ids, encoding=EncType.seqcounter).clauses
    return x, clauses


def random_family(m, rng):
    """[m] and then every set that creates no diamond, in random order; None if {} creates none (then {} would be a member)."""
    full, fam = (1 << m) - 1, [(1 << m) - 1]

    def creates(s):  # [m] is a member: a diamond is two incomparable members with a member below both
        others = [x for x in fam if inc(x, s)]
        below = [x for x in fam if lt(x, s)]
        return (any(not a & ~c for a in below for c in others)
                or any(inc(p, q) and not s & ~(p & q) for p, q in itertools.combinations(fam, 2)))
    level, mix = [rng.random() for _ in range(m + 1)], rng.choice([0, 0.3, 0.6, 2])
    weight, use = [rng.random() * rng.choice([0, 1]) for _ in range(m)], rng.choice([0, 1])
    order = {s: mix * rng.random() + use * level[bin(s).count("1")] + sum(w for i, w in enumerate(weight) if s >> i & 1)
             for s in range(1, full)}
    for s in sorted(order, key=order.get):
        if not creates(s):
            fam.append(s)
    return fam if creates(0) else None


def random_test(m, seconds):
    rng, end, count, slack = random.Random(1), time.time() + seconds, 0, []
    while time.time() < end:
        fam = random_family(m, rng)
        if not fam:
            continue
        count += 1
        if count <= 200:
            assert saturated(m, fam)
        below = {s: [x for x in fam if lt(x, s)] for s in fam}
        least = sum(1 for s in fam if not below[s])
        single = sum(1 for s in fam if sum(1 for x in below[s] if not any(lt(x, y) for y in below[s])) == 1)
        slack.append((2 * least + single - 2 * m, 0 if least >= m else len(fam) - (2 * m - 1)))
    print(f"m={m}: {count} families, smallest slack: 2 minimal + single - 2m = {min(s[0] for s in slack)},",
          f"members - (2m - 1) with fewer than m minimal members = {min(s[1] for s in slack)}")
    sys.exit(min(min(s) for s in slack) < 0)


def main():
    if sys.argv[1] == "random":
        random_test(int(sys.argv[2]), float(sys.argv[3]))
    from pysat.solvers import Cadical153
    m, minimal, members = map(int, sys.argv[1:4])
    x, clauses = encode(m, minimal, members)
    if len(sys.argv) > 4:
        timer = threading.Timer(float(sys.argv[4]), lambda: (print("out of time", flush=True), os._exit(2)))
        timer.daemon = True
        timer.start()
    solver = Cadical153(bootstrap_with=clauses)
    if not solver.solve():
        print(f"m={m}: none with <= {minimal} minimal members and <= {members} members")
        return
    model = set(solver.get_model())
    fam = sorted((s for s in x if x[s] in model), key=lambda s: (bin(s).count("1"), s))
    least = [s for s in fam if not any(lt(y, s) for y in fam)]
    assert saturated(m, fam) and 0 not in fam and (1 << m) - 1 in fam
    assert len(least) <= minimal and len(fam) <= members
    print(f"m={m}: {len(least)} minimal members, {len(fam)} members:",
          " ".join("".join(str(i + 1) for i in range(m) if s >> i & 1) for s in fam))


if __name__ == "__main__":
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    main()
