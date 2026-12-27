#!/usr/bin/env python3
"""Tests for the induction in notes/two-chains-induction.md (needs python-sat).

A family is given by its members that are not initial segments; it is maximal with
(P): T strictly inside W  =>  max T < mex W.   q = largest mex.  Dual = complement + reversed order.

  remove N TRIALS SEED      random maximal families: take out every point z that is never a mex (and, in the
                            dual, never a max).  Least number of sets that make the rest maximal on n-1 points,
                            against c = number of members with z.  Violation = more than c.  Loss = fewer than c.
  anypoint N TRIALS SEED    random maximal families, ANY point z: keep the members without z that are not initial on
                            [n] - z; gain = members of the family - members of its least completion on [n] - z
  anysmall N K SEED         the same for up to K families with at most N members, taken from a solver
  anypoint1 N WORD ...      the gain at each point of one family
  privacy N KIND            SAT: a maximal family where, for all z of the KIND, every G - z (G contains z) is not
                            initial, not a member and not linked to another member?
                            KIND = top (z > q) | last (only the largest never-mex point) | n (only z = n)
  noloss N top|ends         SAT: a maximal family where for all z > q every member G with z has a free set inside
                            G - z that is linked to it or equal to it (ends: and the same in the dual)?
  cnf N FILE [M]            write the formula of `noloss N ends` as DIMACS (certificate: lrat_check.lean);
                            with M: and at most M members
  lex N TRIALS SEED         random families: the two lexicographic extremes (see the note)
  lexnoloss N K SEED        the same for K families from `noloss N top`, with the statement about points above q
  check N WORD WORD ...     one family: (P), maximal, canonical loss at the ends (members as words of digits,
                            or with dots: 1.2.10)
  sum15                     the 15-point family without canonical loss at either end; exhaustive check
"""
import random
import sys
import time
from collections import Counter

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153, Glucose4


def mex(X):
    return (~X & (X + 1)).bit_length()


def linked(X, Y):
    if X == Y:
        return False
    if X & Y == X:
        return X.bit_length() >= mex(Y)
    return X & Y == Y and Y.bit_length() >= mex(X)


def initial(X):
    return X & (X + 1) == 0


class Space:
    def __init__(self, n):
        self.n = n
        self.out = [X for X in range(1 << n) if not initial(X)]
        self.nb = {X: [Y for Y in self.out if linked(X, Y)] for X in self.out}
        self.var = {X: i + 1 for i, X in enumerate(self.out)}

    def maximal(self):
        """Clauses for `the chosen sets are a maximal family`."""
        v = self.var
        return [[v[X]] + [v[Y] for Y in self.nb[X]] for X in self.out] + [
            [-v[X], -v[Y]] for X in self.out for Y in self.nb[X] if X < Y]

    def dual(self, X):
        return sum(1 << (self.n - 1 - i) for i in range(self.n) if not X >> i & 1)

    def random_family(self):
        n = self.n
        w = [random.random() for _ in range(n)]
        mode, c = random.randrange(4), 3 * random.random()

        def key(X):
            s = [w[i] * (0, 1, -1, i - n / 2)[mode] for i in range(n) if X >> i & 1]
            return random.random() * c + sum(s)

        F, bad = [], set()
        for X in sorted(self.out, key=key):
            if X not in bad:
                F.append(X)
                bad.update(self.nb[X])
        return F


def show(X):
    return ' '.join(str(i + 1) for i in range(X.bit_length()) if X >> i & 1).replace(' ', '') or '0'


def least_additions(small, F, z):
    """(c, least number of added sets), or None if the rest does not satisfy (P) on [n] - z."""
    def squeeze(X):
        return (X & ((1 << (z - 1)) - 1)) | (X >> z) << (z - 1)
    b = 1 << (z - 1)
    rest = {squeeze(G) for G in F if not G & b}
    c = sum(1 for G in F if G & b)
    if any(initial(G) for G in rest) or any(Y in rest for G in rest for Y in small.nb[G]):
        return None
    blocked = rest | {Y for G in rest for Y in small.nb[G]}
    free = [X for X in small.out if X not in blocked]
    v = {X: i + 1 for i, X in enumerate(free)}
    cl = [[v[X]] + [v[Y] for Y in small.nb[X] if Y in v] for X in free]
    cl += [[-v[X], -v[Y]] for X in free for Y in small.nb[X] if Y in v and X < Y]
    for bound in range(len(free) + 1):
        if not free:
            return c, 0
        card = CardEnc.atmost(lits=list(v.values()), bound=bound, top_id=len(free), encoding=EncType.seqcounter)
        if Cadical153(bootstrap_with=cl + card.clauses).solve():
            return c, bound


def remove(n, trials, seed):
    random.seed(seed)
    sp, small, st = Space(n), Space(n - 1), Counter()
    for _ in range(trials):
        F = sp.random_family()
        loss = {}
        for side, H in (('up', F), ('down', [sp.dual(G) for G in F])):
            mx = {mex(G) for G in H}
            for z in set(range(1, n + 1)) - mx:
                where = 'z>q' if z > max(mx) else 'z<q'
                r = least_additions(small, H, z)
                st['points ' + where] += 1
                if r is None:
                    st['not (P) after removal ' + where] += 1
                    continue
                loss[side, z, where] = r[0] - r[1]
                st['violations ' + where] += r[1] > r[0]
        st['families'] += 1
        st['no loss at any point'] += max(loss.values()) < 1
        st['no loss at any end point'] += max([x for k, x in loss.items() if k[2] == 'z>q'], default=0) < 1
    print(n, dict(sorted(st.items())))


def gain(small, F, z):
    b = 1 << (z - 1)
    keep = [G for G in F if not G & b and not initial((G & (b - 1)) | (G >> z) << (z - 1))]
    r = least_additions(small, keep, z)
    return None if r is None else len(F) - len(keep) - r[1]


def anypoint(n, trials, seed):
    random.seed(seed)
    sp, small, st = Space(n), Space(n - 1), Counter()
    for _ in range(trials):
        F = sp.random_family()
        g = [gain(small, F, z) for z in range(1, n + 1)]
        st['not (P) after removal'] += g.count(None)
        g = [x for x in g if x is not None]
        st['points'] += len(g)
        st['points with gain < 0'] += sum(x < 0 for x in g)
        st['points with gain 0'] += g.count(0)
        st['families without a gain at any point'] += max(g) < 1
        st['families with greatest gain 1'] += max(g) == 1
    print(n, 'families', trials, dict(sorted(st.items())))


def anysmall(n, k, seed):
    random.seed(seed)
    sp, small, st = Space(n), Space(n - 1), Counter()
    s = Glucose4(bootstrap_with=sp.maximal() + CardEnc.atmost(
        lits=list(sp.var.values()), bound=n, top_id=len(sp.out), encoding=EncType.seqcounter).clauses)
    for _ in range(k):
        s.set_phases([x if random.random() < .1 else -x for x in sp.var.values()])
        if not s.solve():
            st['all such families seen'] = 1
            break
        m = s.get_model()
        F = [X for X in sp.out if m[sp.var[X] - 1] > 0]
        s.add_clause([-sp.var[X] for X in F])
        g = [gain(small, F, z) for z in range(1, n + 1)]
        st[f'families of size {len(F)}'] += 1
        st['points with gain < 0'] += sum(x < 0 for x in g)
        st['families without a gain at any point'] += max(g) < 1
        if min(g) < 0:
            print('negative gain:', ' '.join(show(X) for X in F), g)
    print(n, dict(sorted(st.items())))


def report(sp, clauses, name):
    t = time.time()
    s = Cadical153(bootstrap_with=clauses)
    sat = s.solve()
    print(name, 'SAT' if sat else 'UNSAT', round(time.time() - t, 1), 's', end=' ')
    if sat:
        m = s.get_model()
        print(' '.join(show(X) for X in sp.out if m[sp.var[X] - 1] > 0), end='')
    print(flush=True)


def privacy(n, kind):
    sp = Space(n)
    v, cl, top = sp.var, sp.maximal(), len(sp.out)
    for z in range(1, n + 1):
        sel, b = top + z, 1 << (z - 1)     # sel is forced when z is a point of the KIND
        above = [v[G] for G in sp.out if mex(G) >= z]
        here = [v[G] for G in sp.out if mex(G) == z]
        if kind == 'top':
            cl.append([sel] + above)
        elif kind == 'n':
            cl += [[sel]] if z == n else []
        else:                              # last: every larger point is a mex of some member (aux below)
            cl.append([sel] + here + [-(top + n + w) for w in range(z + 1, n + 1)])
            cl.extend([top + n + z, -x] for x in here)
            cl.append([-(top + n + z)] + here)
        for G in sp.out:
            if G & b:
                U = G ^ b
                if initial(U):
                    cl.append([-sel, -v[G]])
                else:
                    cl.append([-sel, -v[G], -v[U]])
                    cl.extend([-sel, -v[G], -v[Y]] for Y in sp.nb[U] if Y != G)
    if kind == 'last':                     # some point is never a mex, else there is nothing to ask
        cl.append([-(top + n + w) for w in range(1, n + 1)])
    report(sp, cl, f'privacy {n} {kind}')


def noloss_clauses(sp, ends):
    n, v, cl = sp.n, sp.var, sp.maximal()
    count = [len(sp.out)]

    def new():
        count[0] += 1
        return count[0]

    for d in [lambda X: X, sp.dual][:2 if ends else 1]:
        free = {}
        for z in range(1, n + 1):
            b, sel = 1 << (z - 1), new()
            cl.append([sel] + [v[d(G)] for G in sp.out if mex(G) >= z])
            for G in sp.out:
                if not G & b:
                    continue
                Qs = {(G ^ b) & ((1 << s) - 1) for s in range(mex(G), n + 1)}
                lits = []
                for Q in Qs:
                    if Q.bit_length() < mex(G):
                        continue
                    if (Q, z) not in free:
                        k = free[Q, z] = new()
                        cl.append([-k, -v[d(Q)]])
                        cl.extend([-k, -v[d(Y)]] for Y in sp.nb[Q] if not Y & b)
                    lits.append(free[Q, z])
                cl.append([-sel, -v[d(G)]] + lits)
    return cl


def lex_failures(n, F, noloss):
    S = [{i + 1 for i in range(n) if G >> i & 1} for G in F]
    W = min(S, key=lambda G: [i in G for i in range(1, n + 1)])       # first difference not in W
    D = max(S, key=lambda G: [i in G for i in range(n, 0, -1)])       # the dual extreme
    v = min(W)
    after = set(range(v + 1, n + 1))
    ok = W == after | {v} if W == D else v not in D and after <= D
    if noloss:
        q = max(map(mex, F))
        up = {i for i in W if i > q}
        ok = ok and up in (set(), set(range(q + 1, n + 1)))
    return not ok


def lex(n, trials, seed):
    random.seed(seed)
    sp = Space(n)
    print(n, 'random families', trials, 'failures', sum(lex_failures(n, sp.random_family(), False) for _ in range(trials)))


def lexnoloss(n, trials, seed):
    random.seed(seed)
    sp = Space(n)
    s = Glucose4(bootstrap_with=noloss_clauses(sp, False))
    seen, bad = 0, 0
    while seen < trials:
        s.set_phases([x if random.random() < .15 else -x for x in sp.var.values()])
        if not s.solve():
            break
        m = s.get_model()
        F = [X for X in sp.out if m[sp.var[X] - 1] > 0]
        s.add_clause([-sp.var[X] for X in F])
        seen += 1
        bad += lex_failures(n, F, True)
    print(n, 'families without canonical loss above q', seen, 'failures', bad)


def describe(n, F):
    print('members', len(F), '| (P):', not any(linked(a, b) for a in F for b in F), end=' | ')
    print('maximal:', all(initial(X) or X in F or any(linked(X, G) for G in F) for X in range(1 << n)), end=' | ')
    for name, H in (('top', F), ('bottom', [sum(1 << (n - 1 - i) for i in range(n) if not G >> i & 1) for G in F])):
        ok, q = True, max(map(mex, H))
        for z in range(q + 1, n + 1):
            b = 1 << (z - 1)
            for G in H:
                if G & b:
                    Qs = {(G ^ b) & ((1 << s) - 1) for s in range(mex(G), n + 1)}
                    ok &= any(Q.bit_length() >= mex(G) and Q not in H and all(Y & b for Y in H if linked(Q, Y)) for Q in Qs)
        print('no loss at the', name + ':', ok, end=' | ')
    print()


def bits(G):
    return sum(1 << (i - 1) for i in G)


def sum15():
    F2 = [frozenset(map(int, w)) for w in '34 2356 12357 123467 13567 124567'.split()]
    F1 = [frozenset(8 - i for i in frozenset(range(1, 8)) - G) for G in F2]
    F = F1 + [frozenset({8}), frozenset(range(1, 16)) - {8}] + [frozenset(range(1, 9)) | {8 + i for i in G} for G in F2]
    describe(15, list(map(bits, F)))


if __name__ == '__main__':
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == 'remove':
        remove(*map(int, args))
    elif cmd == 'anypoint':
        anypoint(*map(int, args))
    elif cmd == 'anysmall':
        anysmall(*map(int, args))
    elif cmd == 'anypoint1':
        n, F = int(args[0]), [bits(map(int, w.split('.') if '.' in w else w)) for w in args[1:]]
        small = Space(n - 1)
        print('gain at each point:', {z: gain(small, F, z) for z in range(1, n + 1)})
    elif cmd == 'privacy':
        privacy(int(args[0]), args[1])
    elif cmd == 'noloss':
        sp = Space(int(args[0]))
        report(sp, noloss_clauses(sp, args[1] == 'ends'), 'noloss ' + ' '.join(args))
    elif cmd == 'cnf':
        sp = Space(int(args[0]))
        cl = noloss_clauses(sp, True)
        if len(args) > 2:
            cl += CardEnc.atmost(lits=list(sp.var.values()), bound=int(args[2]), encoding=EncType.seqcounter,
                                 top_id=max(abs(x) for c in cl for x in c)).clauses
        with open(args[1], 'w') as out:
            out.write(f'p cnf {max(abs(x) for c in cl for x in c)} {len(cl)}\n')
            out.writelines(' '.join(map(str, c)) + ' 0\n' for c in cl)
    elif cmd == 'lex':
        lex(*map(int, args))
    elif cmd == 'lexnoloss':
        lexnoloss(*map(int, args))
    elif cmd == 'check':
        describe(int(args[0]), [bits(map(int, w.split('.') if '.' in w else w)) for w in args[1:]])
    elif cmd == 'sum15':
        sum15()
