// Session 198 (2026-12-13): FEASIBILITY ESTIMATE ONLY for option H (notes/root-independent-design.md). long double, no margins.
// Root 3^E, omega = 6: n = 3^E * p2^a2..p5^a5 * q^b, 5 <= p2 < .. < p5 < q. Prefix exponents capped at CAP, b <= BMAX.
// For each deficient prefix M, window of q (as in scripts/opan_count_est/est.c, but only the abundance condition and q > p5, no primitivity
// condition, so these are UPPER bounds on the windows owf/H must cover). Prints a log10 histogram of window upper ends U and of widths U-L.
// Optional 4th argument PRIM=1 adds the primitivity condition rho(n/p_i) < 2 for the prefix primes (lower end L of the window).
// Usage: gcc -O2 -o /tmp/west window_est.c -lm && /tmp/west E CAP BMAX [PRIM]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NP 20000
static int pr[NP], np, E, CAP, BMAX, K=6, PRIM=0, ps[8], as_[8];
static long long npref=0, hU[40], hW[40]; static long double maxU=0;
static long double rpow(int p,int e){ long double r=1,t=1; for(int i=0;i<e;i++){t*=p; r+=1.0L/t;} return r; }
static void window(long double rho, int plast){
  long double tU=2/rho;
  long double tmin=1e9; if(PRIM){ for(int i=0;i<K-1;i++){ long double ri=rho/rpow(ps[i],as_[i])*rpow(ps[i],as_[i]-1); long double tt=2/ri; if(tt<tmin) tmin=tt; } }
  for(int b=1;b<=BMAX;b++){
    long double qlo=plast, qhi=1e30L;
    for(int it=0;it<90;it++){ long double m=sqrtl(qlo*qhi); long double f=1,t=1; for(int e=0;e<b;e++){t/=m; f+=t;} if(f>tU) qlo=m; else qhi=m; }
    long double U=qlo; if(U<=plast) continue;
    long double L=plast;
    if(PRIM){ qlo=1; qhi=1e30L; for(int it=0;it<90;it++){ long double m=sqrtl(qlo*qhi); long double f=1,t=1; for(int e=0;e<b;e++){t/=m; f+=t;} if(f>=tmin) qlo=m; else qhi=m; } if(qhi>L) L=qhi; }
    if(b>=2){ qlo=1; qhi=1e30L; for(int it=0;it<90;it++){ long double m=sqrtl(qlo*qhi); long double f=1,t=1; for(int e=0;e<b-1;e++){t/=m; f+=t;} if(f>=tU) qlo=m; else qhi=m; } if(qhi>L) L=qhi; }
    if(U<=L) continue;
    if(U>maxU) maxU=U;
    int iu=(int)log10l(U); if(iu>39) iu=39; hU[iu]++;
    int iw=(int)log10l(U-L+1); if(iw>39) iw=39; hW[iw]++;
  }
}
static void rec(int j, int start, long double rho){
  if(j==K-1){ if(rho>=2) return; npref++; window(rho, pr[start-1]); return; }
  for(int t=start;t<np;t++){ int p=pr[t];
    long double ub=rho; for(int r=0;r<K-j && t+r<np;r++) ub*=(long double)pr[t+r]/(pr[t+r]-1);
    if(ub<=2) break;
    for(int e=1;e<=CAP;e++){ long double nr=rho*rpow(p,e); if(nr>=2) break; ps[j]=p; as_[j]=e; rec(j+1,t+1,nr); }
  }
}
int main(int c,char**v){ E=atoi(v[1]); CAP=atoi(v[2]); BMAX=atoi(v[3]); if(c>4) PRIM=atoi(v[4]); ps[0]=3; as_[0]=E;
  static unsigned char sv[2000000]; for(int i=2;i<2000000 && np<NP;i++){ if(!sv[i]){ pr[np++]=i; for(long long k=(long long)i*i;k<2000000;k+=i) sv[k]=1; } }
  // pr[0]=2, pr[1]=3, pr[2]=5: prefix starts with 3^E, then primes from index 2
  rec(1, 2, rpow(3,E));
  printf("PRIM=%d E=%d CAP=%d BMAX=%d prefixes=%lld maxU=%.3Le\nlog10(U) histogram:", PRIM, E, CAP, BMAX, npref, maxU);
  for(int i=0;i<40;i++) if(hU[i]) printf(" %d:%lld", i, hU[i]);
  printf("\nlog10(width) histogram:"); for(int i=0;i<40;i++) if(hW[i]) printf(" %d:%lld", i, hW[i]); printf("\n");
}
