"""Second check of `two_chains_sat.py link N`, written separately: another solver (Glucose 4), another encoding of the sets and of the bound. usage: two_chains_sat2.py N   (needs python-sat; N = 8: 266 s)"""
import sys,time
from pysat.solvers import Glucose4
from pysat.card import ITotalizer
n=int(sys.argv[1]); full=set(range(1,n+1))
from itertools import combinations
S=[frozenset(c) for k in range(n+1) for c in combinations(range(1,n+1),k)]
init={frozenset(range(1,k+1)) for k in range(n+1)}
V=[s for s in S if s not in init]; idx={s:i+1 for i,s in enumerate(V)}
def mexx(s): return min((full|{n+1})-s)
cl=[]; nb={s:[] for s in V}
for t in V:
    for w in V:
        if t<w and max(t)>mexx(w): nb[t].append(w); nb[w].append(t); cl.append([-idx[t],-idx[w]])
for s in V: cl.append([idx[s]]+[idx[u] for u in nb[s]])
t0=time.time(); tot=ITotalizer(lits=list(range(1,len(V)+1)),ubound=n-1,top_id=len(V))
g=Glucose4(bootstrap_with=cl+tot.cnf.clauses)
print('n=%d Glucose4/totalizer: at most %d outside: %s, at most %d: %s (%.0fs)'%(n,n-2,g.solve(assumptions=[-tot.rhs[n-2]]),n-1,g.solve(assumptions=[-tot.rhs[n-1]]),time.time()-t0))
