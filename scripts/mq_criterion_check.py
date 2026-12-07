# Session 156: brute-force check of the Mq criterion in paper/omega6-draft.md §3 (Lemma B), both directions.
# Run: python3 -I scripts/mq_criterion_check.py  (≈ 1 min; expected: "tested 4136 mismatches 0").
# Brute-force check of the Mq criterion (draft §3): for odd M and a prime q coprime to M (q > every prime of M),
# Mq is pseudoperfect  <=>  exists a in P with k = D + a >= 0 and (kq in P or kq - M in P),
# where P = subset sums of the proper divisors of M and D = 2M - sigma(M).
def divisors(n): return [d for d in range(1,n+1) if n%d==0]
def isprime(n): return n>1 and all(n%p for p in range(2,int(n**.5)+1))
def primefactors(n): return [p for p in divisors(n) if isprime(p)]
def ss(ds):
    s={0}
    for d in ds: s|={x+d for x in s}
    return s
def pseudo(n):
    return n in ss(divisors(n)[:-1])
bad=0; tested=0
for M in range(3,700,2):
    ds=divisors(M); P=ss(ds[:-1]); sg=sum(ds); D=2*M-sg
    pmax=max(primefactors(M))
    for q in range(pmax+1, 120):
        if not isprime(q): continue
        crit=any(D+a>=0 and ((D+a)*q in P or (D+a)*q-M in P) for a in P)
        tested+=1
        if crit!=pseudo(M*q): bad+=1; print("MISMATCH",M,q,crit)
print("tested",tested,"mismatches",bad)
