// Session 176, check of 'odd weird, 3 ∤ n => ω >= 8'. Usage: enum DIGITS p1..p7 (cap: p^CAP <= 10^DIGITS).
// Candidate minimal abundant exponent vectors for 7 given odd primes (superset, loose float tests).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int P[7], CAP[7], a[7];
static long double U, F[7][64], SUP[8];
static long long nodes=0, out=0;
#define EPS 1e-13L
static void emit(int a7){
  long double A=1; for(int i=0;i<6;i++) A*=F[i][a[i]]; A*=F[6][a7];
  if(A<=2-EPS) return;
  int all[7]; for(int i=0;i<6;i++) all[i]=a[i]; all[6]=a7;
  for(int i=0;i<7;i++){ if(all[i]==1) continue; long double B=A/F[i][all[i]]*F[i][all[i]-1]; if(B>=2+EPS) return; }
  for(int i=0;i<7;i++) printf("%d ",all[i]); printf("\n"); out++;
}
static void rec(int j, long double pre){
  nodes++;
  if(j==6){
    long double sup=pre*(long double)P[6]/(P[6]-1); if(sup<=2-EPS) return;
    for(int x=1;x<=CAP[6];x++){ if(pre*U*0+pre*F[6][x]*1>2-EPS){ emit(x); if(x+1<=CAP[6]) emit(x+1); return;} }
    fprintf(stderr,"CAPHIT7"); for(int i=0;i<6;i++) fprintf(stderr," %d",a[i]); fprintf(stderr,"\n"); return;
  }
  for(int x=1;x<=CAP[j];x++){
    long double np=pre*F[j][x];
    // sup over remaining: np * prod_{k>j} p/(p-1)
    if(np*SUP[j+1]<=2-EPS) continue;
    a[j]=x; rec(j+1,np);
    if(x==CAP[j]) fprintf(stderr,"CAP %d reached\n",j);
  }
}
int main(int argc,char**argv){
  double digits=atof(argv[1]);
  for(int i=0;i<7;i++) P[i]=atoi(argv[2+i]);
  U=1; for(int i=0;i<7;i++) U*=(long double)P[i]/(P[i]-1);
  SUP[7]=1; for(int i=6;i>=0;i--) SUP[i]=SUP[i+1]*(long double)P[i]/(P[i]-1);
  for(int i=0;i<7;i++){ CAP[i]=(int)floor(digits/log10(P[i])); if(CAP[i]>63)CAP[i]=63;
    long double pw=P[i]; for(int x=0;x<64;x++){ pw*= (x? (long double)P[i]:1); }
    for(int x=1;x<64;x++){ F[i][x]=(long double)P[i]/(P[i]-1)*(1-powl(P[i],-(x+1))); } }
  // pre includes factors sigma(p^a)/p^a = p/(p-1)(1-p^{-(a+1)})
  rec(0,1);
  fprintf(stderr,"nodes=%lld out=%lld\n",nodes,out);
}
