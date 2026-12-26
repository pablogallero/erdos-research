"""Random saturated families for the poset "V and an isolated point": check rank n, size >= n + 2 and the structure lemmas
of notes/poset-span.md (session 265). usage: vhat_structure.py N SECONDS [SEED]

fails: rank = members do not span Q^n; small = fewer than n + 2 members; lemmaA, C, D, E, two, vj, step9 = the lemmas of the note
(all but D for inseparable families). gap = families in the case with no proof yet. inI is not an error: it counts the families whose members inside P & Q do not span Q^(P & Q)."""
import sys, random, itertools, time
n=int(sys.argv[1]); T=float(sys.argv[2]); random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1); N=1<<n; full=N-1
lt=lambda A,B: A!=B and A&B==A
inc=lambda A,B: A&B!=A and A&B!=B
def bad(F,X):  # X completes V+point with members of F
    I=[S for S in F if inc(S,X)]; U=[S for S in F if lt(X,S)]; D=[S for S in F if lt(S,X)]
    for p,q in itertools.combinations(I,2):
        for v,a,b in ((p,q,None),(q,p,None)):
            if lt(v,a) and any(lt(v,c) and inc(a,c) for c in I): return True   # X is the point
    for p,q in itertools.combinations(U,2):
        if inc(p,q) and any(inc(z,p) and inc(z,q) for z in I): return True      # X is v
    for v in D:
        for q in I:
            if lt(v,q) and any(inc(z,v) and inc(z,q) for z in I): return True   # X is p
    return False
def rank(vs):
    from fractions import Fraction as Fr
    M=[[Fr(S>>i&1) for i in range(n)] for S in vs]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]:
                f=M[i][c]/M[r][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
st=dict(fam=0,insep=0,branch=0,gap=0); fails=dict(rank=0,small=0,lemmaC=0,lemmaD=0,lemmaA=0,two=0,vj=0,lemmaE=0,step9=0,inI=0); ex={}; sizes={}; t0=time.time()
while time.time()-t0<T:
    F=[0,full]; order=list(range(1,full)); random.shuffle(order)
    mode=random.randrange(4)
    if mode==1: order.sort(key=lambda S:-bin(S).count('1')+random.random()*random.choice([1,3]))
    if mode==2: order.sort(key=lambda S:bin(S).count('1')+random.random()*3)
    if mode==3:
        P,Q=random.sample(range(1,full),2); order=[P,Q]+sorted(order,key=lambda S:(S&P!=S and S&Q!=S,random.random()))
        order=list(dict.fromkeys(order))
    for X in order:
        if not bad(F,X): F.append(X)
    st['fam']+=1
    if rank(F)<n: fails['rank']+=1; ex.setdefault('rank',F)
    sizes[len(F)]=sizes.get(len(F),0)+1
    if len(F)<n+2: fails['small']+=1
    Fs=set(F)
    for S in F:                                                    # lemma D: no hypothesis on F
        for i in range(n):
            X=S&~(1<<i)
            if S>>i&1 and X and X not in Fs and not any((u>>i&1 and lt(u,S)) or u&S==X for u in F): fails['lemmaD']+=1
    if any(all(not inc(X,S) for S in F) for X in range(1,full)): continue
    for M in F:                                                    # lemma C: span F + Q^M is everything, M nonempty
        if M and rank([S&~M for S in F])<n-bin(M).count('1'): fails['lemmaC']+=1
    st['insep']+=1
    G=[S for S in F if S]
    anti=[t for t in itertools.combinations(G,3) if inc(t[0],t[1]) and inc(t[0],t[2]) and inc(t[1],t[2])]
    if any(lt(v,x) and lt(v,y) for t in anti for x,y in itertools.combinations(t,2) for v in G): fails['lemmaA']+=1
    br=[v for v in G if any(inc(p,q) for p,q in itertools.combinations([S for S in G if lt(v,S)],2))]
    if not br: continue
    st['branch']+=1
    mx=[S for S in G if S!=full and not any(lt(S,U) and U!=full for U in G)]
    if len(mx)!=2: fails['two']+=1; continue
    P,Q=mx; I=P&Q
    if set(br)!={S for S in G if S&I==S} : fails['two']+=1
    for A,B in ((P,Q),(Q,P)):
        for j in range(n):
            if not A>>j&1 and A|1<<j!=full and not any(v>>j&1 and v&(A|1<<j)==v and v&B==v for v in G): fails['vj']+=1
        for q in G:
            if q&A==q and q&B!=q and any(lt(v,q) and v&I==v for v in G):
                for j in range(n):
                    if A>>j&1 and not (B|q)>>j&1:
                        c=[S for S in G if S&q==q and not S>>j&1]   # the chain above q, before j enters
                        if not any(S|1<<j in Fs for S in c): fails['lemmaE']+=1
    B=[S for S in G if S&I==S]; gap=[]                             # step 9: all largest members inside C branching
    for A_,B_ in ((P,Q),(Q,P)):
        c=[S for S in G if S&A_==S and S&B_!=S and any(lt(v,S) for v in B)]
        C=[S for S in c if not any(lt(U,S) for U in c)]
        ch=[U for U in G if lt(U,C[0])]; ch=[U for U in ch if not any(lt(U,V) for V in ch)]
        if len(C)!=1: fails['step9']+=1
        if all(U in B for U in ch):
            gap.append(ch[0])
            if ch!=[C[0]&B_] or bin(C[0]&~B_).count('1')!=1 or any(S&A_==S and S&B_!=S and S&C[0]!=C[0] for S in G): fails['step9']+=1
    if len(gap)==2:                                                # the case with no proof yet
        st['gap']+=1; mb=[S for S in B if not any(lt(S,U) for U in B)]
        if gap[0]==gap[1] or (len(mb)>1 and not (gap[0] in mb and gap[1] in mb and inc(*gap))): fails['step9']+=1
    k=bin(I).count('1'); inside=[S for S in G if S&I==S]
    if rank(inside+[I])<k: fails['inI']+=1; ex.setdefault('inI',(P,Q,F))
print('n',n,st,'fails',fails,'min size',min(sizes))
s=lambda S:''.join(str(i+1) for i in range(n) if S>>i&1) or '0'
for key,v in ex.items(): print(key,[s(x) for x in v] if key=='rank' else (s(v[0]),s(v[1]),[s(x) for x in v[2]]))
