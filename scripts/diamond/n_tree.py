"""Session 266, notes/poset-span.md, "The N poset": structure of N-saturated families, tested on random ones.
A poset without an induced N is series-parallel. `cuts` of a component = its members comparable to all of it.
usage: python3 n_tree.py N FAMILIES SEED      (counts of each claim; 'FAIL' lines would be counterexamples)"""
import itertools, random, sys
from collections import Counter
cmp = lambda x, y: x < y or y < x
def comps(G, rel):
    left, out = set(G), []
    while left:
        s = [left.pop()]; c = set(s)
        while s:
            x = s.pop()
            for y in [y for y in left if rel(x, y)]: left.discard(y); c.add(y); s.append(y)
        out.append(c)
    return out
def nfree(G):
    if len(G) < 4: return True
    c = comps(G, cmp)
    if len(c) == 1: c = comps(G, lambda x, y: not cmp(x, y))
    return len(c) > 1 and all(nfree(k) for k in c)
def between(L, U):
    d = sorted(U - L)
    return [L | frozenset(q) for r in range(len(d) + 1) for q in itertools.combinations(d, r)]
def saturated(G, L, U): return all(X in G or not nfree(G | {X}) for X in between(L, U))
def main(n, count, seed):
    rnd = random.Random(seed); full = frozenset(range(1, n + 1)); E = frozenset(); st = Counter(); small = 99
    for _ in range(count):
        mode, noise = rnd.choice((-1, 0, 1)), rnd.random() * 3
        F = set()
        for X in sorted(between(E, full), key=lambda S: mode * len(S) + (noise if mode else 1) * rnd.random()):
            if nfree(F | {X}): F.add(X)
        small = min(small, len(F))
        def check(name, ok): st[name if ok else 'FAIL ' + name] += 1
        check('1 only the empty and the full set are comparable to all', {x for x in F if all(x == y or cmp(x, y) for y in F)} == {E, full})
        cs = comps(F - {E, full}, cmp)
        diff = {i for i in full if any(i in T and T - {i} in F for T in F)}   # two members differ by i
        check('6 for each i, two members that differ exactly by i', diff == set(full))
        st['   the statement 5 for every nonempty member instead of C: %s' % all(i in diff or any(T - S == {i} for T in F) for S in F if S for i in full - S)] += 1
        for H in cs:
            cuts = sorted((x for x in H if all(x == y or cmp(x, y) for y in H)), key=len)
            check('2 one or two cuts', len(cuts) in (1, 2)); C, D = cuts[0], cuts[-1]
            check('5 each i outside the least cut C: a member T with T - C = {i}, or two members that differ by i', all(
                any(T - C == {i} for T in F) or any(i in T and T - {i} in F for T in F) for i in full - C))
            st['   the same with "T - C = {i}" only: %s' % all(any(T - C == {i} for T in F) for i in full - C)] += 1
            if len(cuts) == 2: check('3 middle part saturated', saturated({x for x in H if C <= x <= D}, C, D))
            low = {x for x in H if x < C}
            if low: st['   lower part saturated in its cube: %s' % saturated(low | {E, C}, E, C)] += 1
            else: check('4 every nonempty X inside the least cut is split by another component', all(
                any(any(X < T for T in K) and not all(X < T for T in K) for K in cs if K is not H) for X in between(E, C) if X and X != C))
    print('n =', n, 'families', count, 'smallest', small); [print('  ', k, v) for k, v in sorted(st.items())]
if __name__ == '__main__': main(*map(int, sys.argv[1:4]))
