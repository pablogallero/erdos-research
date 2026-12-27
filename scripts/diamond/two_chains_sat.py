"""Exact minima for the 2C2 problem (notes/poset-span.md, session 267). Needs python-sat. Sets are written as digits, the chain is [k] = 1..k.
usage: two_chains_sat.py link N       smallest maximal family with (P): T < W implies max T < mex W, counted without the sets [k] (conjecture: N - 1)
       two_chains_sat.py weak N       the same without (P) inside the family (only: every other set is linked to a member); smaller from N = 5
       two_chains_sat.py shackle N    smallest 2C2-free family that contains the sets [k] and has or blocks the N - 1 sets [k-1] + (k+1)
       two_chains_sat.py near N       the same, for all the sets [k] + x and [k] - x
Every run ends with an UNSAT answer of the solver for the size below the minimum (the solver's word; no certificate is kept)."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
mode, n = sys.argv[1], int(sys.argv[2]); N = 1 << n; C = [(1 << i) - 1 for i in range(n + 1)]
sub = lambda a, b: a & b == a
comp = lambda a, b: sub(a, b) or sub(b, a)
out = [X for X in range(N) if X not in C]; v = {X: i + 1 for i, X in enumerate(out)}; nv = len(out); cl = []
mex = lambda X: next(i for i in range(1, n + 2) if not X >> (i - 1) & 1)
if mode in ('link', 'weak'):
    link = lambda T, W: T != W and sub(T, W) and T.bit_length() >= mex(W)
    nb = {X: [Y for Y in out if link(X, Y) or link(Y, X)] for X in out}
    cl = [[v[X]] + [v[Y] for Y in nb[X]] for X in out]
    if mode == 'link': cl += [[-v[X], -v[Y]] for X in out for Y in nb[X] if X < Y]
else:
    pairs = [(a, b) for a in range(1, N - 1) for b in range(1, N - 1) if a != b and sub(a, b)]
    copies = [(a, b, c, d) for i, (a, b) in enumerate(pairs) for c, d in pairs[:i] if not (comp(a, c) or comp(a, d) or comp(b, c) or comp(b, d))]
    cl = [[-v[x] for x in t if x in v] for t in copies]
    size = lambda X: bin(X).count('1')
    need = {C[k - 1] | 1 << k for k in range(1, n)} if mode == 'shackle' else {X for X in out if size(X) in (X.bit_length() - 1, mex(X))}
    occ = {X: set() for X in need}; aux = {}
    for t in copies:
        for x in t:
            if x in need: occ[x].add(tuple(sorted(y for y in t if y != x and y in v)))
    for X in need:
        c = [v[X]]
        for T in occ[X]:
            if T not in aux: nv += 1; aux[T] = nv; cl += [[-nv, v[y]] for y in T]
            c.append(aux[T])
        cl.append(c)
f = lambda S: ''.join(str(i + 1) for i in range(n) if S >> i & 1) or '0'
ub, t0 = n - 1, time.time()
while True:
    card = CardEnc.atmost(lits=list(range(1, len(out) + 1)), bound=ub, top_id=nv, encoding=EncType.seqcounter)
    s = Cadical153(bootstrap_with=cl + card.clauses)
    if not s.solve(): print(f'{mode} n={n}: minimum {ub + 1} sets besides the chain (n-1 = {n - 1}), {time.time() - t0:.0f}s', flush=True); break
    m = [out[x - 1] for x in s.get_model() if 0 < x <= len(out)]; print(len(m), ' '.join(map(f, m)), flush=True); ub = len(m) - 1
