#!/usr/bin/env python3
"""Tests for notes/two-chains-system.md (session 272; needs python-sat, imports two_chains_induction.py).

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
  exact N               every removal of any one point, with validity checked exactly: is there a system in which no
                        valid removal loses a set?
"""
import random
import sys
import time
from collections import Counter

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
    for c in CardEnc.atmost(lits=member, bound=count, top_id=S.top, encoding=EncType.seqcounter).clauses:
        S.s.add_clause(c)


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


if __name__ == '__main__':
    t0 = time.time()
    f = {'least': least, 'windows': windows, 'local': local, 'exact': exact, 'extremal': extremal,
         'count': count, 'refine': refine}[sys.argv[1]]
    f(*(int(x) if x.isdigit() else x for x in sys.argv[2:]))
    print('   %.0f s' % (time.time() - t0), flush=True)
