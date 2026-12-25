#!/usr/bin/env python3
"""Smallest diamond-saturated families of subsets of [n] that contain neither {} nor [n] ("interior"), with a SAT solver.

Second half of the conjecture of Ivan and Jaffe (arXiv:2604.06521, Section 4): such a family has at least 2n - c members.
Usage: interior_sat.py CADICAL N K [SECONDS]   asks for an interior saturated family with at most K members.
CaDiCaL comes with Lean: $(lean --print-prefix)/bin/cadical. A family that is found is checked again here, directly from
the definition. UNSAT is only the solver's word (no proof is checked), and it also trusts this encoding.
"""
import itertools
import subprocess
import sys
import tempfile


def lt(a, b):
    return a != b and a & ~b == 0


def inc(a, b):
    return a & ~b != 0 and b & ~a != 0


def has_diamond(fam):
    for a, d in itertools.permutations(fam, 2):
        if lt(a, d):
            mid = [b for b in fam if lt(a, b) and lt(b, d)]
            if any(inc(b, c) for b, c in itertools.combinations(mid, 2)):
                return True
    return False


def saturated(n, fam):
    return not has_diamond(fam) and all(s in fam or has_diamond(fam + [s]) for s in range(1 << n))


def encode(n, k, symmetry=True):
    full = (1 << n) - 1
    sets = range(full + 1)
    clauses, count = [], [full + 1]

    def new():
        count[0] += 1
        return count[0]

    x = [s + 1 for s in sets]
    top, bot = [new() for _ in sets], [new() for _ in sets]  # top[s]: s can be the top of a diamond; bot[s]: the bottom
    tops, bots, mids = [[] for _ in sets], [[] for _ in sets], [[] for _ in sets]
    clauses += [[-x[0]], [-x[full]]]
    for a in sets:
        above = [b for b in sets if lt(a, b)]
        below = [b for b in sets if lt(b, a)]
        for group, where, op in ((above, tops, int.__or__), (below, bots, int.__and__)):
            for b, c in itertools.combinations(group, 2):
                if inc(b, c):
                    t = new()
                    clauses += [[-t, x[a]], [-t, x[b]], [-t, x[c]]]
                    where[op(b, c)].append(t)
        for d in above:
            mid = [b for b in above if lt(b, d)]
            for b, c in itertools.combinations(mid, 2):
                if inc(b, c):
                    clauses.append([-x[a], -x[b], -x[c], -x[d]])
            for c in mid:
                t = None
                for s in mid:
                    if inc(s, c):
                        if t is None:
                            t = new()
                            clauses += [[-t, x[a]], [-t, x[c]], [-t, x[d]]]
                        mids[s].append(t)
    for s in sets:
        clauses.append([-top[s]] + tops[s] + [top[s ^ (1 << i)] for i in range(n) if s >> i & 1])
        clauses.append([-bot[s]] + bots[s] + [bot[s | (1 << i)] for i in range(n) if not s >> i & 1])
        clauses.append([x[s], top[s], bot[s]] + mids[s])
    # at most k members (sequential counter)
    prev = None
    for v in x:
        row = [new() for _ in range(k)]
        clauses.append([-v, row[0]])
        if prev:
            for j in range(k):
                clauses.append([-prev[j], row[j]])
                if j:
                    clauses.append([-v, -prev[j - 1], row[j]])
            clauses.append([-v, -prev[k - 1]])
        prev = row
    if not symmetry:
        return count[0], clauses
    # symmetry: the family is lexicographically <= its image under each swap of neighbouring points
    for i in range(n - 1):
        def swap(s):
            return s if (s >> i & 1) == (s >> (i + 1) & 1) else s ^ (3 << i)
        eq = None  # eq: equal so far
        for s in sets:
            if s < swap(s):
                guard = [-eq] if eq else []
                p, q = x[s], x[swap(s)]
                clauses.append(guard + [-p, q])
                e = new()
                clauses += [guard + [e, p, q], guard + [e, -p, -q]]  # e: still equal after s
                eq = e
    return count[0], clauses


def main():
    cadical, n, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    seconds = sys.argv[4] if len(sys.argv) > 4 else "300"
    nvars, clauses = encode(n, k)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
        f.flush()
        out = subprocess.run([cadical, "-q", "-t", seconds, f.name], capture_output=True, text=True).stdout
    size = f"n={n} K={k} vars={nvars} clauses={len(clauses)}"
    if "s UNSATISFIABLE" in out:
        print(size, "none")
    elif "s SATISFIABLE" in out:
        true = {int(t) for line in out.splitlines() if line.startswith("v ") for t in line[2:].split()}
        fam = [s for s in range(1 << n) if s + 1 in true]
        ok = saturated(n, fam) and 0 not in fam and (1 << n) - 1 not in fam and len(fam) <= k
        names = " ".join("".join(str(i + 1) for i in range(n) if s >> i & 1) for s in fam)
        print(size, "found" if ok else "BAD MODEL", len(fam), names)
    else:
        print(size, "no answer in time")


if __name__ == "__main__":
    main()
