// Session 179: EXACT (GMP integer) re-implementation of enum.c + region.c for 'odd weird, 3 ∤ n => ω >= 8'.
// No floating point anywhere. Usage: exact DIGITS p1..p7   (cap: CAP_i = max a with p_i^a <= 10^DIGITS, as in enum.c)
// Output: one line "V a1 .. a7" per primitive abundant exponent vector with all a_i <= CAP_i, then for every nonempty
// T ⊆ {1..7} (coordinates above their cap) the rest vectors that pass the near-equality test, as "FLAG T ...".
// Exit 0 and a final "SUMMARY" line on stderr. Soundness of the region test: see the comment in region.c; here the
// test is exact: flag iff A_T > 2 and A_T * (1 - eps_T) <= 2, with eps_T = sum_{i in T} p_i^-(CAP_i+1).
// Abundancy factors: sigma(p^a)/p^a = (p^(a+1)-1)/((p-1) p^a); for a coordinate in T the factor is p/(p-1).
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
static int P[7], CAP[7], a[7], T;
static mpz_t FN[7][64], FD[7][64], SN[8], SD[8], N[8], D[8], tmp1, tmp2, EN, ED;
static long long nodes, outv, flags;
// is num/den * SN[j]/SD[j] > 2 ?  (upper bound on the abundancy of every completion)
static int ub_gt2(mpz_t num, mpz_t den, int j){
  mpz_mul(tmp1, num, SN[j]); mpz_mul(tmp2, den, SD[j]); mpz_mul_ui(tmp2, tmp2, 2); return mpz_cmp(tmp1, tmp2) > 0;
}
static int gt2(mpz_t num, mpz_t den){ mpz_mul_ui(tmp2, den, 2); return mpz_cmp(num, tmp2) > 0; }
// abundancy of the full vector a[] with coordinate i lowered by one, > 2 ?  (exponent >= 1 required)
static int lowered_abundant(int i){
  mpz_t n, d; mpz_init_set_ui(n, 1); mpz_init_set_ui(d, 1);
  for(int k=0;k<7;k++){ int e = a[k] - (k==i); if(e==0) continue; mpz_mul(n, n, FN[k][e]); mpz_mul(d, d, FD[k][e]); }
  int r = gt2(n, d); mpz_clear(n); mpz_clear(d); return r;
}
static void enum_rec(int j){
  nodes++;
  if(j==7) return;
  for(int x=1;x<=CAP[j];x++){
    mpz_mul(N[j+1], N[j], FN[j][x]); mpz_mul(D[j+1], D[j], FD[j][x]);
    if(!ub_gt2(N[j+1], D[j+1], j+1)) continue;     // even with all later exponents -> infinity, abundancy <= 2
    a[j]=x;
    if(j<6){ enum_rec(j+1); continue; }
    if(!gt2(N[7], D[7])) continue;                  // not abundant yet: try a larger a7
    // smallest abundant a7 for this prefix (any larger a7 has m - e7 abundant, so it is not primitive)
    int prim = 1;
    for(int i=0;i<7 && prim;i++) if(a[i]>1 && lowered_abundant(i)) prim = 0;
    // a_i = 1: n/p_i has 6 primes >= 5, so it is deficient (Lean, OddWeirdCoprimeThree); still checked exactly here:
    for(int i=0;i<7 && prim;i++) if(a[i]==1 && lowered_abundant(i)) prim = 0;
    if(prim){ printf("V"); for(int i=0;i<7;i++) printf(" %d", a[i]); printf("\n"); outv++; }
    break;
  }
}
static void region_rec(int j){
  nodes++;
  if(j==7){
    if(!gt2(N[7], D[7])) return;                    // need A_T > 2
    // A_T * (1 - eps_T) <= 2  <=>  N*(ED-EN) <= 2*D*ED
    mpz_sub(tmp1, ED, EN); mpz_mul(tmp1, tmp1, N[7]); mpz_mul(tmp2, D[7], ED); mpz_mul_ui(tmp2, tmp2, 2);
    if(mpz_cmp(tmp1, tmp2) <= 0){ flags++; printf("FLAG T=%d", T); for(int i=0;i<7;i++) printf(" %d", (T>>i&1)?-1:a[i]); printf("\n"); }
    return;
  }
  if(T>>j&1){ mpz_mul_ui(N[j+1], N[j], P[j]); mpz_mul_ui(D[j+1], D[j], P[j]-1); region_rec(j+1); return; }
  for(int x=1;x<=CAP[j];x++){
    mpz_mul(N[j+1], N[j], FN[j][x]); mpz_mul(D[j+1], D[j], FD[j][x]);
    if(!ub_gt2(N[j+1], D[j+1], j+1)) continue;
    a[j]=x; region_rec(j+1);
  }
}
int main(int argc, char **argv){
  if(argc!=9){ fprintf(stderr, "usage: exact DIGITS p1..p7\n"); return 2; }
  int digits = atoi(argv[1]); mpz_t lim; mpz_init(lim); mpz_ui_pow_ui(lim, 10, digits);
  mpz_inits(tmp1, tmp2, EN, ED, NULL);
  for(int i=0;i<8;i++) mpz_inits(SN[i], SD[i], N[i], D[i], NULL);
  for(int i=0;i<7;i++){
    P[i]=atoi(argv[2+i]);
    mpz_t pw; mpz_init_set_ui(pw, P[i]); CAP[i]=0;
    while(mpz_cmp(pw, lim) <= 0 && CAP[i] < 62){ CAP[i]++; mpz_mul_ui(pw, pw, P[i]); }
    mpz_clear(pw);
    for(int x=1;x<64;x++){
      mpz_inits(FN[i][x], FD[i][x], NULL);
      mpz_ui_pow_ui(FN[i][x], P[i], x+1); mpz_sub_ui(FN[i][x], FN[i][x], 1);   // (p^(x+1)-1)
      mpz_ui_pow_ui(FD[i][x], P[i], x); mpz_mul_ui(FD[i][x], FD[i][x], P[i]-1); // (p-1) p^x
    }
  }
  mpz_set_ui(SN[7], 1); mpz_set_ui(SD[7], 1);
  for(int i=6;i>=0;i--){ mpz_mul_ui(SN[i], SN[i+1], P[i]); mpz_mul_ui(SD[i], SD[i+1], P[i]-1); }
  mpz_set_ui(N[0], 1); mpz_set_ui(D[0], 1);
  enum_rec(0);
  long long enodes = nodes; nodes = 0;
  for(T=1;T<128;T++){
    // eps_T = EN/ED
    mpz_set_ui(EN, 0); mpz_set_ui(ED, 1);
    for(int i=0;i<7;i++) if(T>>i&1){
      mpz_t q; mpz_init(q); mpz_ui_pow_ui(q, P[i], CAP[i]+1);                // EN/ED + 1/q
      mpz_mul(EN, EN, q); mpz_add(EN, EN, ED); mpz_mul(ED, ED, q); mpz_clear(q);
    }
    region_rec(0);
  }
  fprintf(stderr, "SUMMARY caps"); for(int i=0;i<7;i++) fprintf(stderr, " %d", CAP[i]);
  fprintf(stderr, " enum_nodes=%lld vectors=%lld region_nodes=%lld flags=%lld\n", enodes, outv, nodes, flags);
  return 0;
}
