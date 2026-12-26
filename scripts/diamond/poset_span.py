"""Do the members of a saturated family span Q^n? All posets on K points, exhaustively for one n (session 265).

For each poset P with K points and each hyperplane {a = 0} spanned by 0/1 vectors, a SAT solver decides whether some
induced-P-saturated family of subsets of [n] lies in {S : a(S) = 0}. The hyperplanes a = e_i - e_j are the families that do
not separate i and j; if one of those has a saturated family, sat*(n, P) is bounded (Keszegh et al.). Prints, over all
posets, how many have such a family, how many have only spanning families, and any COUNTEREXAMPLE: a non-spanning
saturated family for a poset all of whose saturated families (same n) separate the points. See notes/poset-span.md.

usage: poset_span.py K N SECONDS [vhat]     with `vhat` (K = 4): only the poset "V and an isolated point"
MAXCOEF is the largest 0/1 determinant of order N - 1 (Hadamard: 1, 1, 2, 3, 5 for orders 1..5), so the list of
hyperplanes is complete for 3 <= N <= 6. Needs python-sat."""
import sys, itertools, time
from pysat.solvers import Cadical153
k=int(sys.argv[1]); n=int(sys.argv[2]); mc={3:1,4:2,5:3,6:5}[n]; LIM=float(sys.argv[3]); N=1<<n
ONLY=frozenset([(0,1),(0,2)]) if sys.argv[4:]==['vhat'] else None
def posets(k):
    pairs=[(i,j) for i in range(k) for j in range(i+1,k)]; seen=set()
    for bits in range(1<<len(pairs)):
        R=frozenset(p for t,p in enumerate(pairs) if bits>>t&1)
        if any((a,d) not in R for a,b in R for c,d in R if b==c): continue
        can=min(tuple(sorted((s[a],s[b]) for a,b in R)) for s in itertools.permutations(range(k)))
        if can not in seen: seen.add(can); yield R
def r(A,B): return 1 if A!=B and A&B==A else (-1 if A!=B and A&B==B else 0)
REL=[[r(A,B) for B in range(N)] for A in range(N)]
def hyper():
    seen=set(); out=[]
    for a in itertools.combinations_with_replacement(range(-mc,mc+1),n):
        if not any(a) or tuple(sorted(-x for x in a))<a: continue
        K=tuple(S for S in range(N) if sum(a[i] for i in range(n) if S>>i&1)==0)
        if K not in seen: seen.add(K); out.append((a,K))
    nz=lambda a: sorted(x for x in a if x)
    sep=[(a,K) for a,K in out if len(nz(a))==2 and sum(a)==0]     # e_i - e_j : i, j not separated
    return sep,[h for h in out if h not in sep]
def solve(k,want,K,deadline):
    ids={S:i+1 for i,S in enumerate(K)}; nv=len(K); y={}; s=Cadical153()
    for X in range(N):
        out=set()
        for role in range(k):
            oth=[i for i in range(k) if i!=role]
            cand=[[S for S in K if S!=X and REL[X][S]==want[role][i]] for i in oth]
            if not all(cand): continue
            def go(t,ch):
                if t==len(oth): out.add(frozenset(ch)); return
                for S in cand[t]:
                    if S in ch: continue
                    if all(REL[ch[u]][S]==want[oth[u]][oth[t]] for u in range(t)): go(t+1,ch+[S])
            go(0,[])
            if time.time()>deadline: return None
        if X in ids:
            for T in out: s.add_clause([-ids[X]]+[-ids[S] for S in T])
        cl=[ids[X]] if X in ids else []
        for T in out:
            if T not in y:
                nv+=1; y[T]=nv
                for S in T: s.add_clause([-nv,ids[S]])
            cl.append(y[T])
        if not cl: return False
        s.add_clause(cl)
    if not s.solve(): return False
    m=set(x for x in s.get_model() if x>0); return [S for S in K if ids[S] in m]
sep,rest=hyper(); t0=time.time(); cnt={}
print('separating-type hyperplanes',len(sep),'others',len(rest),flush=True)
for R in ([ONLY] if ONLY else posets(k)):
    want=[[1 if (i,j) in R else (-1 if (j,i) in R else 0) for j in range(k)] for i in range(k)]
    dl=t0+LIM
    a=any(solve(k,want,K,dl) for _,K in sep)
    b=None
    if not a:
        for h,K in rest:
            F=solve(k,want,K,dl)
            if F is None: b='time'; break
            if F: b=(h,F); break
    key='non-separating exists' if a else ('all span' if b is None else ('timeout' if b=='time' else 'COUNTEREXAMPLE'))
    cnt[key]=cnt.get(key,0)+1
    if key=='COUNTEREXAMPLE': print(sorted(R),b[0],[''.join(str(i+1) for i in range(n) if S>>i&1) or '0' for S in b[1]],flush=True)
    if time.time()>dl: print('time limit'); break
print('k=',k,'n=',n,cnt,'%.0fs'%(time.time()-t0))
