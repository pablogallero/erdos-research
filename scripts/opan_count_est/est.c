// Session 178 (2026-12-09): FEASIBILITY ESTIMATE ONLY (long double, no margins; not a proof, not a certified count).
// Usage: ./est K CAP BMAX SIEVE   e.g. gcc -O2 -o est est.c -lm && ./est 4 12 8 1000000  (prints count~576).
// Prefix exponents are capped at CAP and the last-prime exponent at BMAX, so for K=5 the count is a LOWER estimate.
// Results (loaded 2-core box, shared with owf): K=3 -> 8, K=4 -> 576 (both match notes/erdos-470.md), K=5 CAP=6 BMAX=3 -> 584741 in ~20 s CPU, maxU 2.4e6;
// K=5 CAP=10 BMAX=5 did not finish in 400 s. Do not run long: it takes CPU from the owf workers on the same node.
// Feasibility estimate: count odd primitive abundant n with omega(n)=K, last prime q (largest) handled by windows.
// Prefix M = p1^a1..p_{K-1}^a_{K-1} (exponents capped at CAP), q > p_{K-1}, exponent b (1..BMAX).
// Conditions: rho(M q^b) > 2; rho(M q^{b-1}) < 2; rho(M/p_i * q^b) < 2 for all i (using a_i-1).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NP 200000
static int pr[NP], np; static int K, CAP, BMAX; static int idx[8], a[8];
static long double maxU=0, sumcnt=0; static long long npref=0, nexact=0, nwin=0;
static unsigned char *sv; static long long SVN=200000000LL; static int *pc; // pi table up to SVN via blocks
static long long pi_small(long long x){ if(x<2) return 0; if(x>SVN) return -1; long long r=pc[x>>10]; for(long long y=(x>>10)<<10; y<=x; y++) if(y>=2 && !sv[y]) r++; return r; }
static long double rpow(int p,int e){ long double r=1,t=1; for(int i=0;i<e;i++){t*=p; r+=1.0L/t;} return r; } // sigma(p^e)/p^e
static void window(long double rho, long double *rhoi, int k1, int plast){
  // b=1..BMAX: need rho*f(b) > 2, rho*f(b-1) < 2, rhoi*f(b) < 2. f(b)=sigma(q^b)/q^b, increasing in b, decreasing in q.
  for(int b=1;b<=BMAX;b++){
    // q range: f_q(b) > 2/rho  (q < U_b) ; f_q(b) < 2/rhoi for all i (q > L) ; f_q(b-1) < 2/rho (q > L0)
    // solve numerically by bisection on q real
    long double lo, hi; long double tU=2/rho; // need f>tU
    #define F(q,b) rpow_real(q,b)
    long double U, L=plast;
    // f(q,b) = 1+1/q+...+1/q^b
    long double qlo=plast, qhi=1e30L;
    for(int it=0;it<70;it++){ long double m=sqrtl(qlo*qhi); long double f=1,t=1; for(int e=0;e<b;e++){t/=m; f+=t;} if(f>tU) qlo=m; else qhi=m; }
    U=qlo; if(U<=plast) continue;
    long double tmin=1e9; for(int i=0;i<k1;i++){ long double tt=2/rhoi[i]; if(tt<tmin) tmin=tt; }
    qlo=1; qhi=1e30L; for(int it=0;it<70;it++){ long double m=sqrtl(qlo*qhi); long double f=1,t=1; for(int e=0;e<b;e++){t/=m; f+=t;} if(f>=tmin) qlo=m; else qhi=m; }
    if(qhi>L) L=qhi;
    if(b>=2){ qlo=1; qhi=1e30L; for(int it=0;it<70;it++){ long double m=sqrtl(qlo*qhi); long double f=1,t=1; for(int e=0;e<b-1;e++){t/=m; f+=t;} if(f>=tU) qlo=m; else qhi=m; } if(qhi>L) L=qhi; }
    if(U<=L) continue;
    nwin++; if(U>maxU) maxU=U;
    long long pu=pi_small((long long)U), pl=pi_small((long long)L);
    if(pu>=0){ sumcnt+=pu-pl; nexact++; } else { sumcnt+= U/logl(U)-L/logl(L>3?L:3); }
  }
}
static void rec(int j, long double rho, long double supr_dummy){
  if(j==K-1){ // prefix complete: must be deficient, and each M/p_i deficient automatically
    if(rho>=2) return; npref++;
    long double rhoi[8]; for(int i=0;i<j;i++) rhoi[i]=rho/rpow(pr[idx[i]],a[i])*rpow(pr[idx[i]],a[i]-1);
    window(rho,rhoi,j,pr[idx[j-1]]); return; }
  int start = j? idx[j-1]+1 : 1; // skip 2
  for(int t=start;t<np;t++){ int p=pr[t];
    // upper bound: rho * prod_{remaining K-j primes from p} p/(p-1) must exceed 2
    long double ub=rho; for(int r=0;r<K-j && t+r<np;r++) ub*=(long double)pr[t+r]/(pr[t+r]-1);
    if(ub<=2) break;
    idx[j]=t;
    for(int e=1;e<=CAP;e++){ long double nr=rho*rpow(p,e); if(nr>=2) break; a[j]=e; rec(j+1,nr,0); }
  }
}
int main(int c,char**v){ K=atoi(v[1]); CAP=atoi(v[2]); BMAX=atoi(v[3]); if(c>4) SVN=atoll(v[4]);
  sv=calloc(SVN+1,1); sv[0]=sv[1]=1; for(long long i=2;i*i<=SVN;i++) if(!sv[i]) for(long long j=i*i;j<=SVN;j+=i) sv[j]=1;
  pc=malloc(sizeof(int)*((SVN>>10)+2)); long long cnt=0; for(long long x=0;x<=SVN;x++){ if((x&1023)==0) pc[x>>10]=cnt; if(x>=2&&!sv[x]) cnt++; }
  for(long long i=2;i<=SVN && np<NP;i++) if(!sv[i]) pr[np++]=i;
  rec(0,1,0);
  printf("K=%d CAP=%d BMAX=%d prefixes=%lld windows=%lld exact=%lld maxU=%.4Le count~%.6Le\n",K,CAP,BMAX,npref,nwin,nexact,maxU,sumcnt);
}
