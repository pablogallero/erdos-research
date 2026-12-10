# Non-vacuity check for Lean `KawaneCGE.pseudoperfect_cge_k1` (session 185): odd deficient m < N with core [A, s-A],
# D >= 2, 2D+5A <= m, and a prime q >= D+2A, q !| m, with delta(mq) in the central gap (s-A, m+A). Usage: python3 -I cge_k1_instances.py 300000
import sys
def divisors(n):
    r=[d for d in range(1,int(n**.5)+1) if n%d==0]
    return sorted(set(r+[n//d for d in r]))
def isprime(n):
    return n>1 and all(n%p for p in range(2,int(n**.5)+1))
found=0
for m in range(3,int(sys.argv[1]),2):
    pd=divisors(m)[:-1]; s=sum(pd)
    if s>=m: continue
    D=m-s
    if D<2: continue
    bits=1
    for d in pd: bits|=bits<<d
    half=s//2
    miss=(~bits)&((1<<(half+1))-1)
    A=miss.bit_length()  # 1 + largest missing value <= s/2 (or 0)
    A=max(A,1)
    if 2*D+5*A>m: continue
    for q in range(D+2*A, (m+A)//D+1):
        if m%q==0 or not isprime(q): continue
        S=s+m+q*s; n=m*q
        if S<n: continue
        dl=S-n
        if s<dl+A and dl<m+A:
            found+=1
            if found<=5: print("m",m,"s",s,"D",D,"A",A,"q",q,"delta",dl,flush=True)
print("found",found,"m <",sys.argv[1])

# General-k regime (Lean `pseudoperfect_cge_general`): q < D + 2A, q*g + 2A <= s + 1, gaps <= g.
found=0
for m in range(3,int(sys.argv[1]),2):
    pd=divisors(m)[:-1]; s=sum(pd)
    if s>=m: continue
    D=m-s
    bits=1
    for d in pd: bits|=bits<<d
    half=s//2
    miss=(~bits)&((1<<(half+1))-1)
    A=max(miss.bit_length(),1)
    ss=[x for x in range(s+1) if (bits>>x)&1]
    g=max(b-a for a,b in zip(ss,ss[1:])) if len(ss)>1 else 0
    if g<1: continue
    for q in range(3, D+2*A):
        if m%q==0 or not isprime(q) or q*g+2*A>s+1: continue
        S=s+m+q*s; n=m*q
        if S<n: continue
        dl=S-n
        if s<dl+A:
            found+=1
            if found<=5: print("general: m",m,"s",s,"D",D,"A",A,"g",g,"q",q,"delta",dl,flush=True)
    if found>=5: break
print("general found",found)
