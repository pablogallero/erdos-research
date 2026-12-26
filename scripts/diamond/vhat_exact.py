"""Exhaustive list of the saturated families for "V and an isolated point" (notes/poset-span.md, session 266).

usage: vhat_exact.py N [MAXSIZE]
Prints how many saturated families of each size there are (at most MAXSIZE members; all without it, N <= 3) and the smallest ones up
to permutations of the points. Written from the definition, sharing no code with vhat_structure.py or vhat_random.c.
Results: N = 2: 4; N = 3: 5; N = 4 (MAXSIZE 6): 6 members at least, two families up to permutation."""
import itertools,sys
n=int(sys.argv[1]); size=int(sys.argv[2]) if len(sys.argv)>2 else None
U=[frozenset(c) for k in range(n+1) for c in itertools.combinations(range(1,n+1),k)]
inc=lambda a,b: not a<=b and not b<=a
def copy(F):
    F=list(F)
    for p,q in itertools.combinations(F,2):
        if inc(p,q):
            for z in F:
                if inc(z,p) and inc(z,q):
                    for v in F:
                        if v<p and v<q and inc(z,v): return True
    return False
f=lambda S:''.join(map(str,sorted(S))) or '0'
full=U[-1]; mid=U[1:-1]; res={}; fams=[]
rng=range(len(mid)+1) if size is None else range(0,size-1)
for k in rng:
    for c in itertools.combinations(mid,k):
        F=(U[0],)+c+(full,)
        if copy(F): continue
        Fs=set(F)
        if all(copy(F+(X,)) for X in mid if X not in Fs): res[len(F)]=res.get(len(F),0)+1; fams.append(F)
print(n,sorted(res.items()))
def canon(F): return min(tuple(sorted(tuple(sorted(p[i-1] for i in S)) for S in F)) for p in itertools.permutations(range(1,n+1)))
m=min(res) if res else None
seen={}
for F in fams:
    if len(F)==m: seen.setdefault(canon(F),F)
for F in seen.values(): print(' '.join(f(S) for S in F))
