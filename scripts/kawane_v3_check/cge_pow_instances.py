# Non-vacuity check for Lean `KawaneCGEPow` (session 186): odd deficient m < N with core [A, s-A], sigma(m) even,
# q prime, q !| m, e >= 2, m q deficient, m q^e abundant, delta = sigma(m q^e) - 2 m q^e in the central gap (s-A, m+A).
# Reports k=1-regime instances (q >= D+2A, 2D+5A <= m) and general-regime ones (q*g+2A <= s+1, 2D+5A <= m).
# Usage: python3 -I cge_pow_instances.py 300000
import sys
def divisors(n):
    r=[d for d in range(1,int(n**.5)+1) if n%d==0]
    return sorted(set(r+[n//d for d in r]))
def isprime(n):
    return n>1 and all(n%p for p in range(2,int(n**.5)+1))
k1=gen=0
for m in range(3,int(sys.argv[1]),2):
    pd=divisors(m)[:-1]; s=sum(pd); sig=s+m
    if s>=m or sig%2: continue
    D=m-s
    # e >= 2 needs sigma(m) < qD < 2m (m q deficient, m q^inf abundant)
    q=sig//D+1
    if not (q*D<2*m and isprime(q) and m%q): continue
    bits=1
    for d in pd: bits|=bits<<d
    miss=(~bits)&((1<<(s//2+1))-1)
    A=max(miss.bit_length(),1)
    if 2*D+5*A>m: continue
    ss=[x for x in range(s+1) if bits>>x&1]
    g=max(b-a for a,b in zip(ss,ss[1:]))
    e=2; Q=q*q
    while True:
        n=m*Q; S=sig*(Q*q-1)//(q-1)
        if S>=2*n: break
        e+=1; Q*=q
    dl=S-2*n
    if not (s<dl+A and dl<m+A): continue
    if q>=D+2*A:
        k1+=1
        if k1<=3: print("k1  m",m,"s",s,"D",D,"A",A,"q",q,"e",e,"delta",dl,flush=True)
    if q*g+2*A<=s+1:
        gen+=1
        if gen<=3: print("gen m",m,"s",s,"D",D,"A",A,"g",g,"q",q,"e",e,"delta",dl,flush=True)
print("k1",k1,"general",gen,"m <",sys.argv[1])
