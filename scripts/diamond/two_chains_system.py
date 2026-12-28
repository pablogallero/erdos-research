#!/usr/bin/env python3
"""Tests for notes/two-chains-system.md (sessions 272, 273; needs python-sat, imports two_chains_induction.py).

A *system* on [N] is a pair (U, D) of families of non-initial subsets of [N] with
  (1) D in D, U in U, D a proper subset of U  =>  max D < mex U;
  (2) every non-initial X lies in a member of U with mex < max X, or contains a member of D with max > mex X.
Conjecture: |U u D| >= N - 1.  (For U = D = the core of a maximal family this is sat*(n, 2C2) = 2n.)

  least N               is there a system on [N] with N - 2 sets?  (UNSAT = the conjecture for this N)
  windows N             for every window (m, M): is there a maximal family with at most M - m - 1 members
                        that begin or end inside it?  (UNSAT = the window form for this N)
  local N               no counting: is there a system that satisfies the rules of a smallest counterexample for the
                        points 1, 2, N-1, N (every removal loses nothing, every pair of removals at most one set)?
  count N COUNT         as local, for systems with at most COUNT sets; one of the two dual cases of the note is enough:
                        no member contains exactly one of 1, 2 and a point of {N-1, N}.  (UNSAT for COUNT = N - 2 and
                        the conjecture for N - 1 give the conjecture for N.)
  refine N COUNT [SEC]  as local, for systems with at most COUNT sets, and with "superfluous" taken exactly: also a set
                        that is superfluous because of several others together counts as lost (refined step by step)
  extremal N RATIO      the same rules (RATIO = 1), or those of a smallest counterexample to |U u D| >= 2(N - 1)/3
                        (RATIO = 23). For every set V that misses exactly one of 1, 2 and has the greatest max among
                        these: do the test sets "V - y + z", "V + z" and "V with 1 and 2 exchanged" (y = the one of
                        1, 2 in V) already give a contradiction?
  rank N COUNT MOST [SEED]  the rank conjecture for irredundant systems (session 273), on COUNT systems with at most MOST sets
                        (MOST = 0: no limit); for tight ones (N - 1 sets) also the sign of the determinant
  kernel N COUNT IRR [SEED]  the same, but exhaustive for each of COUNT random pairs (function, weights): is there any system
                        (IRR = 1: any irredundant one) whose vectors all vanish on the function?
  doubles N K           the largest number of sets that have both roles in an irredundant system (starts at K)
  mixed N MOST          is there an irredundant system with at most MOST sets and more doubles than mixed vertices (points p
                        such that some member of U has mex = p and some member of D has max = p + 1)?
  owners N              the lemma "owners" of notes/two-chains-mixed.md: is there a system with a lonely set for which both
                        (L) and (R) fail?  And: is there a system with more lonely sets than mixed points?
  trees N COUNT [SEED]  maximal families on [N] (COUNT random ones, or all with COUNT = 0): trees of the graph of
                        two-chains-mixed.md against mixed points
  goodset N COUNT [SEED]  the good-set statement of two-chains-mixed.md: for all (COUNT = 0) or COUNT random pairs (E, O), E = sets
                        with both roles that respect (1), O = vertices that E does not touch, |E| + |O| = N - 2: is there an X
                        that no member of E and no possible role at a vertex of O blocks?  Separately for E a forest or not.
                        COUNT < 0: the control |E| + |O| = N - 1, where failures must appear
  degree N COUNT RULE [SEED]  COUNT random systems with exactly N - 1 sets. Label every non-initial X with a set that blocks it, chosen by
                        RULE (wide: greatest max - mex; up: members of U first, least mex; any: at random, 4 times). D = signed
                        number of chains X_1 < ... < X_{N-1} of non-initial sets with N - 1 different labels. Conjecture for
                        wide and up: |D| = 1.  Also counted: systems without any chain that has different blocking sets
  cuts N COUNT RULE [SEED]  the recursion for D: for each set J of a system with N - 1 sets, which cuts [k] contribute to D when the
                        label J is left out?  (RULE as for degree: wide or up.)  Seen: always exactly one, with +-1
  exact N               every removal of any one point, with validity checked exactly: is there a system in which no
                        valid removal loses a set?
"""
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from two_chains_induction import CardEnc, EncType, Cadical153, Glucose4, Space, initial, mex, show  # noqa: E402


def bit(X, p):
    return X >> (p - 1) & 1


def without(X, p):
    """trace of X on [N] - p, with the points renumbered"""
    return X & ((1 << (p - 1)) - 1) | X >> p << (p - 1)


def insert(Z, p, b):
    return Z & ((1 << (p - 1)) - 1) | Z >> (p - 1) << p | b << (p - 1)


def second_run(X):
    """first point of X after mex X"""
    Y = X >> mex(X)
    return mex(X) + (Y & -Y).bit_length()


def last_gap(X):
    """last point missing below max X"""
    return (~X & ((1 << X.bit_length()) - 1)).bit_length()


def subsets(X):
    s = X
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & X


class System:
    """clauses (1) and (2); every clause of (2) can be switched on with the literal self.test[X]"""

    def __init__(self, N, solver, tests=False):
        self.N, self.s = N, solver
        self.out = [X for X in range(1 << N) if not initial(X)]
        k = len(self.out)
        self.U = {X: i + 1 for i, X in enumerate(self.out)}
        self.D = {X: k + i + 1 for i, X in enumerate(self.out)}
        self.top, self.test, self.fixed = 2 * k, {}, True
        for X in self.out:
            m, M, cl = mex(X), X.bit_length(), []
            for e in subsets((1 << N) - 1 & ~X):
                Y = X | e
                if not initial(Y) and mex(Y) < M:
                    cl.append(self.U[Y])
                    if e:
                        self.s.add_clause([-self.D[X], -self.U[Y]])
            cl += [self.D[Y] for Y in subsets(X) if Y and not initial(Y) and Y.bit_length() > m]
            if tests:
                self.test[X] = self.new()
                cl.append(-self.test[X])
            self.s.add_clause(cl)

    def new(self):
        self.top += 1
        return self.top

    def members(self):
        m = self.s.get_model()
        return ' '.join(show(X) + '/' + 'U' * (m[self.U[X] - 1] > 0) + 'D' * (m[self.D[X] - 1] > 0)
                        for X in self.out if m[self.U[X] - 1] > 0 or m[self.D[X] - 1] > 0)

    def at_most_one(self, lits, off):
        prev = None
        for x in lits:
            c = self.new()
            self.s.add_clause(off + [-x, c])
            if prev:
                self.s.add_clause([-prev, c])
                self.s.add_clause(off + [-x, -prev])
            prev = c

    def removal_rules(self, right, left):
        """right: points t that may be taken out with "X without t"; left: points y taken out with "X with y".
        Valid without further conditions only for t in {N - 1, N} and y in {1, 2}; for a point inside, X = {1, 3, 5},
        t = 2, D = {3} shows that the traces need not be a system (an error in the first version of this script)."""
        N, U, D, add = self.N, self.U, self.D, self.s.add_clause
        self.right, self.left = {t: self.new() for t in right}, {y: self.new() for y in left}
        if self.fixed:
            for g in list(self.right.values()) + list(self.left.values()):
                add([g])
        full = (1 << (N - 1)) - 1
        for J in self.out:
            for t, g in self.right.items():
                Y, b = without(J, t), bit(J, t)
                if initial(Y):
                    add([-g, -U[J]])
                    add([-g, -D[J]])
                    continue
                if b:
                    add([-g, -D[J], U[J]])
                for e in subsets(full & ~Y):
                    Z = Y | e
                    if e and not initial(Z) and mex(Z) < second_run(Y):
                        for V in (insert(Z, t, 0), insert(Z, t, 1)):
                            if not initial(V):
                                add([-g, -U[J], -U[V]] + ([] if b else [D[J]]))
            for y, g in self.left.items():
                Y, b = without(J, y), bit(J, y)
                if initial(Y):
                    add([-g, -U[J]])
                    add([-g, -D[J]])
                    continue
                if not b:
                    add([-g, -U[J], D[J]])
                for Z in subsets(Y):
                    if Z and Z != Y and not initial(Z) and Z.bit_length() > last_gap(Y):
                        for V in (insert(Z, y, 0), insert(Z, y, 1)):
                            if not initial(V):
                                add([-g, -D[J], -D[V]] + ([U[J]] if b else []))


def least(N):
    S = System(N, Cadical153())
    member = [S.new() for _ in S.out]
    for X, a in zip(S.out, member):
        S.s.add_clause([-S.U[X], a])
        S.s.add_clause([-S.D[X], a])
    for c in CardEnc.atmost(lits=member, bound=N - 2, top_id=S.top, encoding=EncType.seqcounter).clauses:
        S.s.add_clause(c)
    r = S.s.solve()
    print('least', N, 'a system with N - 2 sets:', S.members() if r else 'none (UNSAT)', flush=True)


def windows(N):
    sp = Space(N)

    def inside(G, m, M):
        asc = [v for v in range(1, G.bit_length()) if not bit(G, v) and bit(G, v + 1)]
        return m <= mex(G) and asc[0] < M or m <= asc[-1] and G.bit_length() <= M

    n, bad = 0, []
    for m in range(1, N):
        for M in range(m + 2, N + 1):
            if (N + 1 - M, N + 1 - m) < (m, M):
                continue                # the dual window
            lits = [sp.var[G] for G in sp.out if inside(G, m, M)]
            s = Cadical153(bootstrap_with=sp.maximal() + CardEnc.atmost(
                lits=lits, bound=M - m - 1, top_id=len(sp.out), encoding=EncType.seqcounter).clauses)
            n += 1
            if s.solve():
                bad.append((m, M))
            s.delete()
    print('windows', N, n, 'windows up to duality, failures:', bad, flush=True)


def ends(S, ratio=1):
    N, high = S.N, 3 << (S.N - 2)
    S.removal_rules([N - 1, N], [1, 2])
    if ratio == 23:
        S.at_most_one([S.U[E] for E in S.out if E & 3 != 3 and E & high], [])
    else:
        for t in S.right:
            for y in S.left:
                S.at_most_one([S.U[E] for E in S.out if bit(E, t) and not bit(E, y)], [])


def local(N):
    S = System(N, Cadical153())
    ends(S)
    r = S.s.solve()
    print('local', N, 'a system that satisfies the rules:', S.members() if r else 'none (UNSAT)', flush=True)


def exact(N):
    S = System(N, Cadical153())
    S.fixed = False
    S.removal_rules(range(1, N + 1), range(1, N + 1))
    small = [Z for Z in range(1 << (N - 1)) if not initial(Z)]
    for side, rule in ((0, S.right), (1, S.left)):
        for t, g in rule.items():
            wit = []
            for X in small:             # w: X is not blocked by the traces
                w = S.new()
                wit.append(w)
                for Y in small:
                    if X & Y == X and mex(Y) < X.bit_length():
                        for b in ((1,) if side else (0, 1)):
                            if not initial(insert(Y, t, b)):
                                S.s.add_clause([-w, -S.U[insert(Y, t, b)]])
                    if X & Y == Y and Y.bit_length() > mex(X):
                        for b in ((0, 1) if side else (0,)):
                            if not initial(insert(Y, t, b)):
                                S.s.add_clause([-w, -S.D[insert(Y, t, b)]])
            S.s.add_clause([g] + wit)
    r = S.s.solve()
    print('exact', N, 'a system in which no valid removal loses a set:', S.members() if r else 'none (UNSAT)', flush=True)


def extremal(N, ratio=1):
    S = System(N, Glucose4(), tests=True)
    ends(S, ratio)
    s, high = S.s, 3 << (N - 2)
    for E in S.out:                     # by duality, and because a set of type (1, 1) is impossible
        if E & 3 in (1, 2) and E & high:
            s.add_clause([-S.U[E]])
            s.add_clause([-S.D[E]])
    A = [E for E in S.out if E & 3 in (1, 2) and not E & high]
    left, closed, single = [], 0, Counter()
    for V in A:
        W, tests = V & ~3, {}
        for z in range(1, N + 1):
            if not bit(V, z):
                for X, name in ((W | 1 << (z - 1), 'exchange' if z < 3 else 'V - y + (N - 1)' if z == N - 1 else ''),
                                (V | 1 << (z - 1), '')):
                    if not initial(X):
                        tests[S.test[X]] = name
        hyp = [S.U[V], S.D[V]] + [-S.U[E] for E in A if E.bit_length() > V.bit_length()]
        if not s.solve(assumptions=hyp):
            closed += 1
        elif s.solve(assumptions=hyp + list(tests)):
            left.append(show(V))
        else:
            closed += 1
            single.update(x for v, x in tests.items() if x and not s.solve(assumptions=hyp + [v]))
    print('extremal', N, 'ratio', ratio, len(A), 'sets V, closed:', closed, 'one test is enough:', dict(single),
          'not closed:', left, flush=True)


def at_most(S, count):
    member = [S.new() for _ in S.out]
    for X, a in zip(S.out, member):
        S.s.add_clause([-S.U[X], a])
        S.s.add_clause([-S.D[X], a])
    c = CardEnc.atmost(lits=member, bound=count, top_id=S.top, encoding=EncType.seqcounter)
    S.top = max(S.top, c.nv)            # without this, later variables would collide with those of the counter
    for cl in c.clauses:
        S.s.add_clause(cl)


def count(N, most):
    S = System(N, Cadical153())
    ends(S)
    at_most(S, most)
    for X in S.out:
        if bit(X, 1) != bit(X, 2) and (bit(X, N - 1) or bit(X, N)):
            S.s.add_clause([-S.U[X]])
            S.s.add_clause([-S.D[X]])
    print('count', N, 'a system with at most', most, 'sets that satisfies the rules:',
          S.members() if S.s.solve() else 'none (UNSAT)', flush=True)


def mirror(X, N):
    return sum(1 << (N - 1 - i) for i in range(N) if not X >> i & 1)


def superfluous(N, up, dn, LU, LD, q, rng):
    """members that are superfluous after "X without q", each as a clause that forbids the reason.
    LU, LD: literal of a set in the upper / lower family"""
    tU, tD, res = {}, {}, []
    for V in up:
        if not initial(without(V, q)):
            tU.setdefault(without(V, q), V)
    for T in dn:
        if not bit(T, q) and not initial(without(T, q)):
            tD[without(T, q)] = T
    full = (1 << (N - 1)) - 1
    for J in up | dn:
        Y = without(J, q)
        kU, kD = J in up, J in dn and not bit(J, q)
        if initial(Y) or not (kU or kD):
            continue
        blocked = set()
        if kU:
            blocked |= {X for X in subsets(Y) if X and not initial(X) and mex(Y) < X.bit_length()}
        if kD:
            blocked |= {Y | e for e in subsets(full & ~Y) if not initial(Y | e) and Y.bit_length() > mex(Y | e)}
        reason = set()                  # literals of other members that block all of these sets
        for X in sorted(blocked, key=lambda _: rng.random()):
            m, M = mex(X), X.bit_length()
            others = [LU[V] for Z, V in tU.items() if V != J and X & ~Z == 0 and mex(Z) < M]
            others += [LD[V] for Z, V in tD.items() if V != J and Z & ~X == 0 and Z.bit_length() > m]
            if not others:
                break
            if not reason & set(others):
                reason.add(rng.choice(others))
        else:
            cl = [-x for x in reason]
            if kU and kD:
                res += [cl + [-LU[J]], cl + [-LD[J]]]
            elif kU:
                res.append(cl + [-LU[J]] + ([] if bit(J, q) else [LD[J]]))
            else:
                res.append(cl + [-LD[J], LU[J]])
    return res


def refine(N, most, seconds=300):
    rng, t, S = random.Random(1), time.time(), System(N, Cadical153())
    ends(S)
    at_most(S, most)
    mU, mD = {mirror(X, N): S.D[X] for X in S.out}, {mirror(X, N): S.U[X] for X in S.out}
    rounds = 0
    while time.time() - t < seconds:
        if not S.s.solve():
            print('refine', N, 'at most', most, 'sets: none (UNSAT),', rounds, 'rounds', flush=True)
            return
        m = S.s.get_model()
        up, dn = {X for X in S.out if m[S.U[X] - 1] > 0}, {X for X in S.out if m[S.D[X] - 1] > 0}
        new = []
        for q in (N, N - 1):
            new += superfluous(N, up, dn, S.U, S.D, q, rng)
            new += superfluous(N, {mirror(X, N) for X in dn}, {mirror(X, N) for X in up}, mU, mD, q, rng)
        if not new:
            print('refine', N, 'at most', most, 'sets: no removal of 1, 2, N-1, N loses a set in', S.members(), flush=True)
            return
        for c in new:
            S.s.add_clause(c)
        rounds += 1
    print('refine', N, 'at most', most, 'sets: open after', rounds, 'rounds', flush=True)


def rows(G, N, b):
    """the vectors of G in the two roles: later points minus mex (U), max minus earlier missing points (D)"""
    g, M, u, d = mex(G), G.bit_length(), [0] * N, [0] * N
    for p in range(1, N + 1):
        if bit(G, p) and p > g:
            u[p - 1], u[g - 1] = b[p - 1], u[g - 1] - b[p - 1]
        elif not bit(G, p) and p < M:
            d[p - 1], d[M - 1] = -b[p - 1], d[M - 1] + b[p - 1]
    return u, d


def eliminate(A):
    """(rank, determinant if A is square) over the rationals"""
    A, r, dt = [[Fraction(x) for x in a] for a in A], 0, Fraction(1)
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            dt = Fraction(0)
            continue
        if p != r:
            A[r], A[p], dt = A[p], A[r], -dt
        dt *= A[r][c]
        for i in range(r + 1, len(A)):
            f = A[i][c] / A[r][c]
            if f:
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r, dt


def irredundant(N, up, dn, rng):
    """take roles away, in random order, as long as (2) stays true"""
    roles = [(0, V) for V in up] + [(1, T) for T in dn]
    rng.shuffle(roles)
    block = []
    for X in range(1 << N):
        if not initial(X):
            m, M = mex(X), X.bit_length()
            block.append({(0, V) for V in up if X & ~V == 0 and mex(V) < M} | {(1, T) for T in dn if T & ~X == 0 and T.bit_length() > m})
    keep = set(roles)
    for r in roles:
        if all(b != {r} for b in block):
            keep.discard(r)
            for b in block:
                b.discard(r)
    return {V for k, V in keep if k == 0}, {T for k, T in keep if k == 1}


def rank(N, count, most, seed=1):
    rng, S, st, seen, bad = random.Random(seed), System(N, Cadical153()), Counter(), set(), []
    if most:
        at_most(S, most)
    for _ in range(count):
        while not S.s.solve(assumptions=[rng.choice((S.U, S.D))[X] for X in rng.sample(S.out, 1 if N < 5 else 2)]):
            pass
        m = S.s.get_model()
        up, dn = irredundant(N, {X for X in S.out if m[S.U[X] - 1] > 0}, {X for X in S.out if m[S.D[X] - 1] > 0}, rng)
        key = tuple(sorted(up)), tuple(sorted(dn))
        if key in seen:
            continue
        seen.add(key)
        both, signs = sorted(up | dn), set()
        st['sets', len(both) - N + 1] += 1
        st['doubles', len(up & dn)] += 1
        for k in range(14):             # weights 1 first, then random ones; a random role for the doubles
            b = [1] * N if k == 0 else [rng.choice((1, 1, 1, 3, 10, 100, 1000)) for _ in range(N)]
            A = [rows(G, N, b)[0 if G in up and (G not in dn or rng.random() < .5) else 1][:-1] for G in both]
            r, dt = eliminate(A)
            if r < N - 1:
                bad.append(('rank', b, key))
                break
            signs.add(dt > 0 if len(both) == N - 1 else None)
        if len(signs) > 1:
            bad.append(('sign', key))
    print('rank', N, len(seen), 'irredundant systems;', {k: st[k] for k in sorted(st)}, 'failures:', len(bad), bad[:2], flush=True)


def irredundant_solver(N):
    """systems in which every role has a private X; second result: for each set a literal that forces both roles"""
    S, private = System(N, Cadical153()), {}
    for X in S.out:                     # p: exactly one role blocks X
        m, M, p = mex(X), X.bit_length(), S.new()
        block = [S.U[X | e] for e in subsets((1 << N) - 1 & ~X) if not initial(X | e) and mex(X | e) < M]
        block += [S.D[Y] for Y in subsets(X) if Y and not initial(Y) and Y.bit_length() > m]
        S.at_most_one(block, [-p])
        for r in block:
            private.setdefault(r, []).append(p)
    both = []
    for G in S.out:
        for r in (S.U[G], S.D[G]):
            S.s.add_clause([-r] + private[r])
        both.append(S.new())
        S.s.add_clause([-both[-1], S.U[G]])
        S.s.add_clause([-both[-1], S.D[G]])
    return S, both


def at_least_of(S, lits, bound):
    c = CardEnc.atleast(lits=lits, bound=bound, top_id=S.top, encoding=EncType.seqcounter)
    S.top = max(S.top, c.nv)
    for cl in c.clauses:
        S.s.add_clause(cl)


def doubles(N, k):
    while True:
        S, both = irredundant_solver(N)
        at_least_of(S, both, k)
        if not S.s.solve():
            print('doubles', N, 'no irredundant system with', k, 'doubles', flush=True)
            return
        print('doubles', N, k, S.members(), flush=True)
        k += 1


def mixed(N, most):
    S, both = irredundant_solver(N)
    at_most(S, most)
    plain = []                          # true only if the point is not mixed
    for v in range(1, N):
        a, b, r = S.new(), S.new(), S.new()
        for G in S.out:
            if mex(G) == v:
                S.s.add_clause([-S.U[G], a])
            if G.bit_length() == v + 1:
                S.s.add_clause([-S.D[G], b])
        S.s.add_clause([-a, -b, -r])
        plain.append(r)
    at_least_of(S, both + plain, N)
    print('mixed', N, 'at most', most, 'sets, more doubles than mixed vertices:', S.members() if S.s.solve() else 'none (UNSAT)', flush=True)


def kernel(N, count, irr, seed=1):
    rng = random.Random(seed)
    S = irredundant_solver(N)[0] if irr else System(N, Cadical153())
    only = {}
    for G in S.out:                     # with these literals a role is allowed only together with the other one
        only[G] = S.new(), S.new()
        S.s.add_clause([-only[G][0], -S.U[G], S.D[G]])
        S.s.add_clause([-only[G][1], -S.D[G], S.U[G]])
    n = found = 0
    while n < count:
        k = rng.choice((2, 3, 4, 6))
        f = [rng.randint(-k, k) for _ in range(N)]
        b = [1] * N if rng.random() < .3 else [rng.choice((1, 1, 1, 2, 3)) for _ in range(N)]
        if len(set(f)) == 1:
            continue
        n += 1
        ass = []
        for G in S.out:
            u, d = (sum(x * y for x, y in zip(r, f)) for r in rows(G, N, b))
            if u and d:
                ass += [-S.U[G], -S.D[G]]
            elif u:
                ass.append(only[G][0])
            elif d:
                ass.append(only[G][1])
        if S.s.solve(assumptions=ass):
            found += 1
            if found == 1:
                print('   function', f, 'weights', b, S.members(), flush=True)
    print('kernel', N, 'irredundant' if irr else 'any system', n, 'pairs, systems found for', found, flush=True)


def owners(N):
    S = System(N, Cadical153())
    add = S.s.add_clause
    A, B, lonely, first, last = {}, {}, {}, {}, {}
    for v in range(1, N):
        A[v], B[v] = S.new(), S.new()
        for x, lits in (A[v], [S.U[G] for G in S.out if mex(G) == v]), (B[v], [S.D[G] for G in S.out if G.bit_length() == v + 1]):
            add([-x] + lits)
            for y in lits:
                add([-y, x])
    for a in range(1, N):
        for w in range(a, N):           # x => some set with mex a and max w + 1 is lonely
            x, pair = S.new(), []
            for G in S.out:
                if mex(G) == a and G.bit_length() == w + 1:
                    pair.append(S.new())
                    add([-pair[-1], S.U[G]])
                    add([-pair[-1], S.D[G]])
            add([-x] + pair)
            S.at_most_one([S.U[G] for G in S.out if mex(G) == a], [-x])
            S.at_most_one([S.D[G] for G in S.out if G.bit_length() == w + 1], [-x])
            lonely[a, w] = x
            for p in range(a, w + 1):   # y => p is its first point of B; z => p is its last point of A
                y, z = S.new(), S.new()
                for c in [[-y, x], [-y, B[p]], [-z, x], [-z, A[p]]]:
                    add(c)
                for v in range(a, p):
                    add([-y, -B[v]])
                for v in range(p + 1, w + 1):
                    add([-z, -A[v]])
                first[a, w, p], last[a, w, p] = y, z
    bad = 0
    for a, w in lonely:
        for p in range(a, w + 1):
            for q in range(a, w + 1):
                s = S.new()
                add([-s, -A[p]] + [y for (a1, w1, p1), y in first.items() if p1 == p and w1 < w])
                add([-s, -B[q]] + [z for (a2, w2, q2), z in last.items() if q2 == q and a2 > a])
                bad += S.s.solve(assumptions=[s, first[a, w, p], last[a, w, q]])
    print('owners', N, 'cases (a, w, p, q) with a system in which (L) and (R) fail:', bad, flush=True)
    plain = []
    for v in range(1, N):
        plain.append(S.new())
        add([-A[v], -B[v], -plain[-1]])
    at_least_of(S, list(lonely.values()) + plain, N)
    print('owners', N, 'more lonely sets than mixed points:', S.members() if S.s.solve() else 'none (UNSAT)', flush=True)


def trees_and_mixed(F):
    """points mex G (side A) and max G - 1 (side B) as vertices, members as edges; number of trees, number of mixed points"""
    root = {}

    def find(x):
        root.setdefault(x, x)
        while root[x] != x:
            x = root[x]
        return x

    ends = [((0, mex(G)), (1, G.bit_length() - 1)) for G in F]
    for a, b in ends:
        root[find(a)] = find(b)
    vertices, edges = Counter(find(x) for x in list(root)), Counter(find(a) for a, _ in ends)
    return sum(edges[c] < vertices[c] for c in vertices), len({a for (_, a), _ in ends} & {b for _, (_, b) in ends})


def trees(n, count, seed=1):
    sp, rng, st, c = Space(n), random.Random(seed), Counter(), 0
    s = Cadical153(bootstrap_with=sp.maximal())
    while not count or c < count:
        if not s.solve(assumptions=[sp.var[X] for X in rng.sample(sp.out, rng.choice((0, 1, 2)))] if count else []):
            if count:
                continue
            break
        m = s.get_model()
        F = {X for X in sp.out if m[sp.var[X] - 1] > 0}
        s.add_clause([-sp.var[X] if X in F else sp.var[X] for X in sp.out])
        t, r = trees_and_mixed(F)
        c += 1
        st['trees', t] += 1
        st['mixed - trees', r - t] += 1
    print('trees', n, c, 'families', {k: st[k] for k in sorted(st)}, flush=True)


def goodset(N, count, seed=1):
    rng, st, first = random.Random(seed), Counter(), {}
    size = N - 2 if count >= 0 else N - 1
    out = [X for X in range(1, 1 << N) if not initial(X)]
    vertices = [(0, v) for v in range(1, N)] + [(1, v) for v in range(1, N)]
    place = {G: ((0, mex(G)), (1, G.bit_length() - 1)) for G in out}
    at = {v: [G for G in out if v in place[G]] for v in vertices}
    ok = {(D, U): not (D != U and D & U == D and D.bit_length() >= mex(U)) for D in out for U in out}
    stop = [{G: sum(1 << i for i, X in enumerate(out) if G & X == X and mex(G) < X.bit_length()) for G in out},
            {G: sum(1 << i for i, X in enumerate(out) if G & X == G and G.bit_length() > mex(X)) for G in out}]
    everything = (1 << len(out)) - 1

    def forest(E):
        root = {}

        def find(x):
            root.setdefault(x, x)
            while root[x] != x:
                x = root[x]
            return x

        for G in E:
            a, b = map(find, place[G])
            if a == b:
                return False
            root[a] = b
        return True

    def closed(E, v):                   # the X that a possible role at the vertex v blocks
        r = 0
        for G in at[v]:
            if all(ok[H, G] if v[0] == 0 else ok[G, H] for H in E):
                r |= stop[v[0]][G]
        return r

    def look(E, some=None):
        kind, base = 'forest' if forest(E) else 'not a forest', 0
        for G in E:
            base |= stop[0][G] | stop[1][G]
        touched = {v for G in E for v in place[G]}
        free = [v for v in vertices if v not in touched]
        shut = {v: closed(E, v) for v in free} if len(E) < size else {}
        choices = combinations(free, size - len(E)) if some is None else [some(free, size - len(E))]
        for O in choices:
            bad = base
            for v in O:
                bad |= shut[v]
            st[kind, len(E), 'no X' if bad == everything else 'good'] += 1
            if bad == everything and kind not in first:
                first[kind] = [show(G) for G in E], O

    def grow(E, start):
        look(E)
        if len(E) < size:
            for i in range(start, len(out)):
                if all(ok[out[i], H] and ok[H, out[i]] for H in E):
                    grow(E + [out[i]], i + 1)

    if count in (0, -1):
        grow([], 0)
    else:
        for _ in range(abs(count)):
            E, k = [], rng.randint(1, size)
            cand = out
            while len(E) < k and cand:
                E.append(rng.choice(cand))
                cand = [G for G in cand if G not in E and ok[G, E[-1]] and ok[E[-1], G]]
            look(E, rng.sample)
    print('goodset', N, 'all' if count in (0, -1) else 'random', '|E| + |O| =', size, {k: st[k] for k in sorted(st)}, 'first failures:', first, flush=True)


def sign(p):
    return -1 if sum(p[j] > p[i] for i in range(len(p)) for j in range(i)) % 2 else 1


def matching(rows):
    mate = {}

    def augment(i, seen):
        for j in rows[i]:
            if j not in seen:
                seen.add(j)
                if j not in mate or augment(mate[j], seen):
                    mate[j] = i
                    return True
        return False

    return all(augment(i, set()) for i in range(len(rows)))


def tight_systems(N, count, rng):
    """random systems with exactly N - 1 sets, each one once"""
    S, seen = System(N, Cadical153()), set()
    at_most(S, N - 1)
    for _ in range(count):
        if not S.s.solve(assumptions=[rng.choice((S.U, S.D))[X] for X in rng.sample(S.out, 2 if N > 4 else 1)]):
            continue
        m = S.s.get_model()
        up, dn = {X for X in S.out if m[S.U[X] - 1] > 0}, {X for X in S.out if m[S.D[X] - 1] > 0}
        key = tuple(sorted(up)), tuple(sorted(dn))
        if len(up | dn) == N - 1 and key not in seen:
            seen.add(key)
            both = sorted(up | dn)
            yield up, dn, both, {X: [(J, 0) for J in both if J in up and J & X == X and mex(J) < X.bit_length()] +
                                 [(J, 1) for J in both if J in dn and J & X == J and J.bit_length() > mex(X)] for X in S.out}


def complete_chains(low, high):
    """all chains strictly between low and high, one set of each size, none initial, with the sign of the permutation"""
    points = [x for x in range(high.bit_length()) if high >> x & 1 and not low >> x & 1]
    for p in permutations(points):
        c = [low | sum(1 << x for x in p[:k]) for k in range(1, len(p))]
        if not any(initial(X) for X in c):
            yield sign(p), c


def ruled(rule, rng):
    return {'wide': lambda J, r: (mex(J) - J.bit_length(), J),
            'up': lambda J, r: (r, mex(J) if r == 0 else -J.bit_length(), J),
            'any': lambda J, r: rng.random()}[rule]


def degree(N, count, rule, seed=1):
    rng, st, first = random.Random(seed), Counter(), None
    chains, key = list(complete_chains(0, (1 << N) - 1)), ruled(rule, rng)
    for up, dn, both, block in tight_systems(N, count, rng):
        st['systems'] += 1
        values = set()
        for _ in range(4 if rule == 'any' else 1):
            label = {X: both.index(min(block[X], key=lambda r: key(*r))[0]) for X in block}
            values.add(sum(s * sign([label[X] for X in c]) for s, c in chains if len({label[X] for X in c}) == N - 1))
        st['|D|', tuple(sorted({abs(v) for v in values}))] += 1
        if values != {1} and values != {-1} and first is None:
            first = [show(x) for x in sorted(up)], [show(x) for x in sorted(dn)], values
        if not any(matching([{J for J, _ in block[X]} for X in c]) for _, c in chains):
            st['no chain with different blocking sets'] += 1
    print('degree', N, rule, {k: st[k] for k in sorted(st, key=str)}, 'first exception:', first, flush=True)


def cuts(N, count, rule, seed=1):
    rng, st = random.Random(seed), Counter()
    full, key = (1 << N) - 1, ruled(rule, rng)
    halves = {k: (list(complete_chains(0, (1 << k) - 1)), list(complete_chains((1 << k) - 1, full))) for k in range(1, N)}
    for up, dn, both, block in tight_systems(N, count, rng):
        label = {X: both.index(min(block[X], key=lambda r: key(*r))[0]) for X in block}
        st['systems'] += 1
        where = []
        for j in range(N - 1):
            share = {}
            for k, (below, above) in halves.items():
                for s, c in below:
                    for t, e in above:
                        labels = [label[X] for X in c + e]
                        if j not in labels and len(set(labels)) == N - 2:
                            share[k] = share.get(k, 0) + s * t * sign(labels)
            share = {k: v for k, v in share.items() if v}
            st['cuts for one J', len(share), 'values', tuple(sorted({abs(v) for v in share.values()}))] += 1
            where += list(share)
        st['J -> cut is a bijection', sorted(where) == list(range(1, N))] += 1
    print('cuts', N, rule, {k: st[k] for k in sorted(st, key=str)}, flush=True)


if __name__ == '__main__':
    t0 = time.time()
    f = {'least': least, 'windows': windows, 'local': local, 'exact': exact, 'extremal': extremal,
         'count': count, 'refine': refine, 'rank': rank,
         'doubles': doubles, 'mixed': mixed, 'kernel': kernel, 'owners': owners, 'trees': trees, 'goodset': goodset, 'degree': degree, 'cuts': cuts}[sys.argv[1]]
    f(*(int(x) if x.lstrip('-').isdigit() else x for x in sys.argv[2:]))
    print('   %.0f s' % (time.time() - t0), flush=True)
