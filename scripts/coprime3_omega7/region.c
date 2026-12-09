// Soundness argument (session 176). Let m be a minimal abundant exponent vector and T = {j : a_j > CAP_j} != {}.
// Write A_T(rest) for the abundancy with the T-exponents sent to infinity (p/(p-1) each), the other coordinates exact.
// Then A_T > A(m) > 2. For j in T, m - e_j is not abundant, so 2 >= A(m-e_j) = A_T * prod_{i in T}(1 - y_i) >= A_T (1 - sum y_i)
// with y_i <= p_i^-(CAP_i+1), hence 0 < A_T - 2 <= A_T * eps_T < 2.1 eps_T. No flagged rest vector => no such m.
// For each nonempty T (coords with exponent > CAP), DFS over the other coords (1..CAP) and flag
// rest vectors with A_T(rest) in (2 - 1e-15, 2 + 2.1*eps_T + 1e-15). Unflagged => no minimal abundant vector in region T.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int P[7], CAP[7], T, a[7]; static long double F[7][64], SUPR[8], epsT; static long long nodes, flags;
static void rec(int j, long double pre){
  nodes++;
  if(j==7){ long double d=pre-2; if(d>-1e-15L && d<2.1L*epsT+1e-15L){ flags++; printf("FLAG T=%d",T); for(int i=0;i<7;i++) printf(" %d",(T>>i&1)?-1:a[i]); printf(" d=%Lg\n",d);} return; }
  if(T>>j&1){ rec(j+1,pre*(long double)P[j]/(P[j]-1)); return; }
  for(int x=1;x<=CAP[j];x++){ long double np=pre*F[j][x]; if(np*SUPR[j+1]<=2-1e-15L) continue; a[j]=x; rec(j+1,np); }
}
int main(int argc,char**argv){
  double digits=atof(argv[1]); for(int i=0;i<7;i++) P[i]=atoi(argv[2+i]);
  SUPR[7]=1; for(int i=6;i>=0;i--) SUPR[i]=SUPR[i+1]*(long double)P[i]/(P[i]-1);
  for(int i=0;i<7;i++){ CAP[i]=(int)floor(digits/log10(P[i])); for(int x=1;x<64;x++) F[i][x]=(long double)P[i]/(P[i]-1)*(1-powl(P[i],-(x+1))); }
  for(T=1;T<128;T++){ epsT=0; for(int i=0;i<7;i++) if(T>>i&1) epsT+=powl(P[i],-(CAP[i]+1)); rec(0,1); }
  fprintf(stderr,"caps"); for(int i=0;i<7;i++) fprintf(stderr," %d",CAP[i]); fprintf(stderr," nodes=%lld flags=%lld\n",nodes,flags);
}
