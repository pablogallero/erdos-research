"""sat*(n, P) exactly for small n, for all posets P on K points up to duality (SAT solver with a cardinality bound; session 266,
notes/poset-span.md). usage: poset_min.py K N SECONDS_PER_POSET     (needs python-sat; K = 4: N <= 5 takes under a minute)
Prints the strict relations of P, `exact` or `<=` (time limit), the smallest size and one family of that size."""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); n=int(sys.argv[2]); LIM=float(sys.argv[3]); N=1<<n
def posets(k):
    pairs=[(i,j) for i in range(k) for j in range(i+1,k)]; seen=set()
    for bits in range(1<<len(pairs)):
        R=frozenset(p for t,p in enumerate(pairs) if bits>>t&1)
        if any((a,d) not in R for a,b in R for c,d in R if b==c): continue
        can=min(tuple(sorted((s[a],s[b]) for a,b in R)) for s in itertools.permutations(range(k)))
        if can not in seen: seen.add(can); yield R
def canon(R): return min(tuple(sorted((s[a],s[b]) for a,b in R)) for s in itertools.permutations(range(k)))
def r(A,B): return 1 if A!=B and A&B==A else (-1 if A!=B and A&B==B else 0)
REL=[[r(A,B) for B in range(N)] for A in range(N)]
def base(want):
    nv=N; cl0=[]; y={}
    for X in range(N):
        out=set()
        for role in range(k):
            oth=[i for i in range(k) if i!=role]
            cand=[[S for S in range(N) if S!=X and REL[X][S]==want[role][i]] for i in oth]
            if not all(cand): continue
            def go(t,ch):
                if t==len(oth): out.add(frozenset(ch)); return
                for S in cand[t]:
                    if S not in ch and all(REL[ch[u]][S]==want[oth[u]][oth[t]] for u in range(t)): go(t+1,ch+[S])
            go(0,[])
        for T in out: cl0.append([-(X+1)]+[-(S+1) for S in T])
        c=[X+1]
        for T in out:
            if T not in y:
                nv+=1; y[T]=nv
                for S in T: cl0.append([-nv,S+1])
            c.append(y[T])
        cl0.append(c)
    return nv,cl0
f=lambda S:''.join(str(i+1) for i in range(n) if S>>i&1) or '0'
done={}
for R in posets(k):
    d=canon(frozenset((b,a) for a,b in R))
    if d in done: continue
    want=[[1 if (i,j) in R else (-1 if (j,i) in R else 0) for j in range(k)] for i in range(k)]
    t0=time.time(); nv,cl=base(want); s=Cadical153(bootstrap_with=cl); s.solve(); m=set(x for x in s.get_model() if 0<x<=N); ub=len(m); best=[S for S in range(N) if S+1 in m]; st='exact'
    while True:
        c=CardEnc.atmost(lits=list(range(1,N+1)),bound=ub-1,top_id=nv,encoding=EncType.seqcounter)
        s=Cadical153(bootstrap_with=cl+c.clauses)
        if not s.solve(): break
        m=set(x for x in s.get_model() if 0<x<=N); ub=len(m); best=[S for S in range(N) if S+1 in m]
        if time.time()-t0>LIM: st='<='; break
    done[canon(R)]=ub
    print(sorted(R),'n=%d'%n,st,ub,'%.0fs'%(time.time()-t0),' '.join(f(S) for S in best) if ub<=16 else '',flush=True)
