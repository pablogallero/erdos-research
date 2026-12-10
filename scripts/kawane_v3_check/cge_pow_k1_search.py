# Targeted non-vacuity search for the k=1 regime of Lean `KawaneCGEPow.pseudoperfect_cge_k1_pow` (session 186):
# k=1 with e >= 2 needs q >= D+2A and q < 2m/D, so D^2 < 2m (m almost perfect). Enumerate odd m < N built from primes < 60,
# keep sigma(m) even and D^2 < 2m, then test all the hypotheses exactly. Usage: python3 -I cge_pow_k1_search.py 30000000
import sys
N=int(sys.argv[1]); P=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
def isprime(n): return n>1 and all(n%p for p in range(2,int(n**.5)+1))
cands=[]
def rec(i,m,sig,fac):
    if i==len(P):
        if m>1 and sig%2==0 and sig<2*m:
            D=2*m-sig
            if D*D<2*m: cands.append((m,sig,fac))
        return
    rec(i+1,m,sig,fac)
    p=P[i]; pe=p; sp=1+p
    while m*pe<N:
        rec(i+1,m*pe,sig*sp,fac+[(p,pe)]); pe*=p; sp+=pe
rec(0,1,1,[])
print("candidates",len(cands),flush=True)
found=0
for m,sig,fac in sorted(cands):
    s=sig-m; D=m-s
    q=sig//D+1
    if not (q*D<2*m and isprime(q) and m%q): continue
    divs=[1]
    for p,pe in fac:
        pows=[];x=1
        while x<=pe: pows.append(x); x*=p
        divs=[d*y for d in divs for y in pows]
    bits=1
    for d in sorted(divs)[:-1]: bits|=bits<<d
    miss=(~bits)&((1<<(s//2+1))-1)
    A=max(miss.bit_length(),1)
    if 2*D+5*A>m or q<D+2*A: continue
    e=2; Q=q*q
    while True:
        n=m*Q; S=sig*(Q*q-1)//(q-1)
        if S>=2*n: break
        e+=1; Q*=q
    dl=S-2*n
    if s<dl+A and dl<m+A:
        found+=1; print("k1 m",m,fac,"s",s,"D",D,"A",A,"q",q,"e",e,"delta",dl,flush=True)
print("found",found,"m <",N)
