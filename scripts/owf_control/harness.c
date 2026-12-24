/* Session 257: test harness for the FUNCTIONS of scripts/odd_weird_family.c (never the search itself: base 2, no checkpoint, no root of 3).
 * Built by weird_control.py, which writes owf_patched.inc = the C source with THREE calls redirected: search1 calls family_collect
 * instead of family, family calls mq_hook instead of pp_Mq (mq_hook is pp_Mq, except in the mode "windows"), and search calls node_hook
 * instead of search1 (node_hook is search1 plus the log of the mode "tree").
 *   harness search K E   run search() from the prefix 2^E for numbers with K distinct primes; every number that family() rejects
 *                        is printed ("REC (...)") and the family goes on with the next prime.  A family without a usable structure
 *                        ("nostruct", the program leaves it open) is printed too ("OPEN exact|region (...)") and then counted as done;
 *                        in a region node only once an exponent has reached OPENMAX, before that the exponent is split as usual.
 *                        Last line: "END result counters".
 *   harness first K E    the same call with the original family(): ends False at the first rejected number, as the real search does.
 *   harness digits       stdin lines "STEP L p1 e1 ... pL eL q e": for x = 0, STEP, 2 STEP, ... <= sigma(N)-N, N = M q^e, does the
 *                        digit search of the star loop accept x?  Prints "DIG <give-ups> <answers, one 0 or 1 per x>".
 *   harness mq           stdin lines "D q L p1 e1 ... pL eL": prints "MQ <form> <answer of pp_Mq(q, M, D)>" for an arbitrary D
 *                        (form 1: the subset sums of M are stored in compressed form, 0: exactly, -1: no structure).
 *   harness windows      stdin lines "D q0 L p1 e1 ... pL eL": prints "WIN <form> <every q <= q_top that family() tests one by one>".
 *                        P is the set of subset sums of the proper divisors of M, s its largest element.  family() is called with
 *                        M' = s + D and sigma' = s + M' (D = 0: with the real M and sigma(M)); P comes from its cache.  The window
 *                        rule (Lean: window_mem) needs only s < M', so it has to hold for every D > 0.
 *   harness tree K E     like "search", and prints every node: "N L un ud j q0 M sigma p1 e1 ... pL eL" on entry, "R result" on exit.
 *   harness star         stdin lines "D q0 un ud L p1 e1 ... pL eL": one call of family() with M' and sigma' as in "windows" and the bound
 *                        un/ud: prints "FAM <form> <result> <what it rejects, or ->". */
#define main owf_main
static int family_collect();
static int mq_hook();
static int node_hook();
#include "owf_patched.inc"
#undef main

#define OPENMAX 3
static int collect = 1, logging = 0;
static int mq_hook(const mpz_t q, const mpz_t M, const mpz_t D, const PS *ps) {
  if (!logging) return pp_Mq(q, M, D, ps);
  gmp_printf(" %Zd", q);
  return 1;
}
static int tree = 0;
static int node_hook(int L, const mpz_t M, const mpz_t sigma, const mpz_t un, const mpz_t ud, int j, const mpz_t q0) {
  if (!tree) return search1(L, M, sigma, un, ud, j, q0);
  gmp_printf("N %d %Zd %Zd %d %Zd %Zd %Zd", L, un, ud, j, q0, M, sigma);
  for (int i = 0; i < L; i++) gmp_printf(" %Zd %ld", fp[i], fe[i]);
  int r = (printf("\n"), search1(L, M, sigma, un, ud, j, q0));
  printf("R %d\n", r);
  return r;
}
static int family_collect(int L, const mpz_t M, const mpz_t sigma, const mpz_t un, const mpz_t ud, const mpz_t q0) {
  if (!collect) return family(L, M, sigma, un, ud, q0);
  mpz_t q;
  mpz_init_set(q, q0);
  int res;
  for (;;) {
    st_nfail = 0;
    res = family(L, M, sigma, un, ud, q);
    if (res || st_nfail == 0) break;       /* closed, or a region that is too wide (nothing rejected) */
    if (gmp_sscanf(strrchr(fails[0], ']'), "], %Zd", q) == 1) { /* 'Mq' and 'star' name the prime q; 'nostruct' does not */
      printf("REC %s\n", fails[0]);
      free(fails[0]);
      mpz_add_ui(q, q, 2);
      continue;
    }
    mpz_t a, b;
    mpz_init(a); mpz_init(b);
    mpz_mul(a, un, M); mpz_mul(b, sigma, ud);
    int region = mpz_cmp(a, b) > 0;
    long emax = 0;
    for (int i = 1; i < L; i++) if (fe[i] > emax) emax = fe[i];
    mpz_clear(a); mpz_clear(b);
    if (!region || emax >= OPENMAX) { printf("OPEN %s %s\n", region ? "region" : "exact", fails[0]); res = 1; }
    free(fails[0]);
    break;
  }
  mpz_clear(q);
  return res;
}

static void init(void) {
  const char *p = getenv("PSLOW");
  if (p && *p) PSLOW = atoi(p);
  t0 = time(NULL);
  sieve();
  for (int i = 0; i < MAXK; i++) { mpz_init(fp[i]); mpz_init(pc_kp[i]); }
  mpz_init(PC.sp);
  K = MAXK - 1; /* so that search1 never takes the top-level branch for the prime 3 */
}

static int digits(void) {
  int L;
  long step;
  mpz_t M, S, s, pe, q, x, sn, n;
  mpz_inits(M, S, s, pe, q, x, sn, n, NULL);
  while (scanf("%ld %d", &step, &L) == 2) {
    long e;
    mpz_set_ui(M, 1); mpz_set_ui(S, 1);
    for (int i = 0; i < L; i++) {
      if (gmp_scanf("%Zd %ld", fp[i], &fe[i]) != 2) return 1;
      sig(s, fp[i], fe[i]); mpz_mul(S, S, s);
      mpz_pow_ui(pe, fp[i], fe[i]); mpz_mul(M, M, pe);
    }
    if (gmp_scanf("%Zd %ld", q, &e) != 2) return 1;
    PS *ps = Pstruct(L, M, S);
    if (ps->none) { printf("DIG none\n"); continue; }
    sig(s, q, e); mpz_mul(sn, S, s);
    mpz_pow_ui(pe, q, e); mpz_mul(n, M, pe); mpz_sub(sn, sn, n);
    g_q = (const mpz_t *)&q; g_M = (const mpz_t *)&M; g_sigma = (const mpz_t *)&S; g_ps = ps; g_e = e;
    long top = mpz_get_si(sn), gave_up = 0;
    char *out = malloc(top / step + 2);
    for (long y = 0; y <= top / step; y++) {
      mpz_set_si(x, y * step);
      budget = 5000;
      int r = go(x, 0);
      if (!r && budget <= 0) gave_up++;
      out[y] = '0' + r;
    }
    out[top / step + 1] = 0;
    printf("DIG %ld %s\n", gave_up, out);
    free(out);
  }
  return 0;
}

static int star(void) {
  int L;
  mpz_t M, S, s, pe, D, q, un, ud;
  mpz_inits(M, S, s, pe, D, q, un, ud, NULL);
  while (gmp_scanf("%Zd %Zd %Zd %Zd %d", D, q, un, ud, &L) == 5) {
    mpz_set_ui(M, 1); mpz_set_ui(S, 1);
    for (int i = 0; i < L; i++) {
      if (gmp_scanf("%Zd %ld", fp[i], &fe[i]) != 2) return 1;
      sig(s, fp[i], fe[i]); mpz_mul(S, S, s);
      mpz_pow_ui(pe, fp[i], fe[i]); mpz_mul(M, M, pe);
    }
    PS *ps = Pstruct(L, M, S);
    mpz_add(M, ps->sp, D); mpz_add(S, ps->sp, M);
    st_nfail = 0;
    int r = family(L, M, S, un, ud, q);
    printf("FAM %d %d %s\n", ps->none ? -1 : ps->c >= 0, r, st_nfail ? strrchr(fails[0], ']') + 1 : "-");
    if (st_nfail) free(fails[0]);
  }
  return 0;
}

static int functions(void) { /* modes "mq" and "windows" */
  int L;
  mpz_t M, S, s, pe, D, q;
  mpz_inits(M, S, s, pe, D, q, NULL);
  while (gmp_scanf("%Zd %Zd %d", D, q, &L) == 3) {
    mpz_set_ui(M, 1); mpz_set_ui(S, 1);
    for (int i = 0; i < L; i++) {
      if (gmp_scanf("%Zd %ld", fp[i], &fe[i]) != 2) return 1;
      sig(s, fp[i], fe[i]); mpz_mul(S, S, s);
      mpz_pow_ui(pe, fp[i], fe[i]); mpz_mul(M, M, pe);
    }
    PS *ps = Pstruct(L, M, S);
    int form = ps->none ? -1 : ps->c >= 0;
    if (!logging) { printf("MQ %d %d\n", form, ps->none ? 0 : pp_Mq(q, M, D, ps)); continue; }
    if (mpz_sgn(D)) { mpz_add(M, ps->sp, D); mpz_add(S, ps->sp, M); }
    printf("WIN %d", form);
    family(L, M, S, S, M, q);
    printf("\n");
  }
  return 0;
}

int main(int argc, char **argv) {
  init();
  logging = argc == 2 && !strcmp(argv[1], "windows");
  if (logging || (argc == 2 && !strcmp(argv[1], "mq"))) return functions();
  if (argc == 2 && !strcmp(argv[1], "digits")) return digits();
  if (argc == 2 && !strcmp(argv[1], "star")) return star();
  if (argc != 4) return 1;
  tree = !strcmp(argv[1], "tree");
  collect = strcmp(argv[1], "first") != 0;
  long k = atol(argv[2]), E = atol(argv[3]);
  mpz_t M, S, q0;
  mpz_init(M); mpz_init(S); mpz_init_set_ui(q0, 3);
  mpz_ui_pow_ui(M, 2, E);
  mpz_mul_2exp(S, M, 1); mpz_sub_ui(S, S, 1);
  mpz_set_ui(fp[0], 2); fe[0] = E;
  int r = search(1, M, S, S, M, k - 1, q0);
  printf("END %s n=%ld fam=%ld qchk=%ld star=%ld\n", r ? "True" : "False", st_n, st_fam, st_qchk, st_star);
  return 0;
}
