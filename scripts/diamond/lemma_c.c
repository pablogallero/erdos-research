/* Session 266, notes/poset-span.md. gcc -O2 -o lemma_c lemma_c.c
   Random P-saturated families (P given by its strict relations): rank of all members, and "Lemma C": for every nonempty member M, the traces S \ M span Q^([n]\M).
   usage: lemma_c N SECONDS SEED K rel...   e.g. V3: 4 01 02 03 ; N: 4 02 12 13 ; 2C2: 4 01 23 */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef unsigned u; static int n,K,want[6][6]; static u full,F[4096]; static int m;
#define lt(a,b) ((a)!=(b)&&((a)&(b))==(a))
#define pc __builtin_popcount
static unsigned long long s=88172645463325252ULL; static u rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return (u)(s>>16);}
static int rel(u a,u b){return a==b?9:(a&b)==a?1:(a&b)==b?-1:0;}
static u ch[6]; static int go(int k,int role){ if(k==K) return 1; if(k==role) return go(k+1,role); for(int i=0;i<m;i++){int ok=rel(F[i],ch[role])==want[k][role]; for(int j=0;j<k&&ok;j++) if(j!=role&&rel(F[i],ch[j])!=want[k][j]) ok=0; if(ok){ch[k]=F[i]; if(go(k+1,role)) return 1;}} return 0;}
static int bad(u X){ for(int r=0;r<K;r++){ch[r]=X; if(go(0,r)) return 1;} return 0;}
static int rk(u mask){ const long long p=1000003; static long long M[4096][12]; for(int i=0;i<m;i++)for(int c=0;c<n;c++)M[i][c]=(F[i]&~mask)>>c&1; int r=0; for(int c=0;c<n;c++){int q=-1;for(int i=r;i<m;i++)if(M[i][c]){q=i;break;} if(q<0)continue; for(int z=0;z<n;z++){long long t=M[r][z];M[r][z]=M[q][z];M[q][z]=t;} long long b=1,a=M[r][c],e=p-2;while(e){if(e&1)b=b*a%p;a=a*a%p;e>>=1;} for(int i=r+1;i<m;i++)if(M[i][c]){long long f=M[i][c]*b%p;for(int z=c;z<n;z++)M[i][z]=((M[i][z]-f*M[r][z])%p+p)%p;} r++;} return r;}
typedef struct{double k;u S;}W; static int cw(const void*a,const void*b){double x=((W*)a)->k,y=((W*)b)->k;return x<y?-1:x>y;}
static void pr(u S){ if(!S){printf(" 0");return;} printf(" "); for(int i=0;i<n;i++) if(S>>i&1) putchar('1'+i);}
int main(int c,char**v){ n=atoi(v[1]); double T=atof(v[2]); s^=(unsigned long long)atoi(v[3])*0x9E3779B97F4A7C15ULL; K=atoi(v[4]); full=(1u<<n)-1; for(int i=5;i<c;i++){int a=v[i][0]-'0',b=v[i][1]-'0'; want[a][b]=1;want[b][a]=-1;}
 clock_t t0=clock(); static W w[4096]; long fam=0,rf=0,lc=0,shown=0; int mn=9999; while((double)(clock()-t0)/CLOCKS_PER_SEC<T){ int mode=rnd()%3; double sc=(rnd()%30)/10.0; for(u S=0;S<=full;S++){double r=(rnd()%10007)/10007.0; w[S].S=S; w[S].k=mode==0?r:(mode==1?-1:1)*pc(S)+sc*r;} qsort(w,full+1,sizeof(W),cw); m=0; for(u q=0;q<=full;q++) if(!bad(w[q].S)) F[m++]=w[q].S; fam++; if(m<mn) mn=m; int r=rk(0); if(r<n) rf++; int L=0; for(int i=0;i<m&&!L;i++) if(F[i]&&F[i]!=full&&rk(F[i])<n-pc(F[i])){L=1; if(shown<3){shown++; printf("LEMMA C fails at");pr(F[i]);printf(" :"); for(int k=0;k<m;k++)pr(F[k]); puts("");}} lc+=L; }
 printf("n=%d fam=%ld min=%d rank<n: %ld LemmaC fails: %ld\n",n,fam,mn,rf,lc);}
