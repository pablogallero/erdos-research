/* Random saturated families for "V and an isolated point" (notes/poset-span.md, session 266): smallest size, and whether the members
   without [n] span Q^n when no set separates the family (theorem Insep.eq_zero of ErdosResearch/VPointSaturation.lean).
   gcc -O2 -o vhat_random vhat_random.c && ./vhat_random N SECONDS SEED SHOW      (N <= 8; the rank is computed modulo 1000003) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned u; int n; u full; 
#define lt(a,b) ((a)!=(b)&&((a)&(b))==(a))
#define le(a,b) (((a)&(b))==(a))
#define inc(a,b) (((a)&(b))!=(a)&&((a)&(b))!=(b))
static unsigned long long s=88172645463325252ULL; static u rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return (u)(s>>16);}
static int bad(u*F,int m,u X){ static u I[512],U[512],D[512],up[512]; int a=0,b=0,d=0; for(int i=0;i<m;i++){u S=F[i]; if(inc(S,X))I[a++]=S; else if(lt(X,S))U[b++]=S; else if(lt(S,X))D[d++]=S;}
 for(int i=0;i<a;i++){int k=0; for(int j=0;j<a;j++) if(lt(I[i],I[j])) up[k++]=I[j]; for(int x=0;x<k;x++)for(int y=0;y<x;y++) if(inc(up[x],up[y])) return 1;}
 for(int x=0;x<b;x++)for(int y=0;y<x;y++) if(inc(U[x],U[y])) for(int z=0;z<a;z++) if(inc(I[z],U[x])&&inc(I[z],U[y])) return 1;
 for(int x=0;x<d;x++)for(int y=0;y<a;y++) if(lt(D[x],I[y])) for(int z=0;z<a;z++) if(inc(I[z],D[x])&&inc(I[z],I[y])) return 1;
 return 0;}
static long long pw(long long a){long long p=1000003,e=p-2,b=1;a%=p;while(e){if(e&1)b=b*a%p;a=a*a%p;e>>=1;}return b;}
static int rk(u*F,int m,u T){ long long p=1000003; static long long M[512][12]; int k=0; for(int i=0;i<m;i++) if(le(F[i],T)){for(int c=0;c<n;c++)M[k][c]=F[i]>>c&1;k++;} int r=0;
 for(int c=0;c<n;c++){int q=-1;for(int i=r;i<k;i++)if(M[i][c]){q=i;break;} if(q<0)continue; for(int z=0;z<n;z++){long long t=M[r][z];M[r][z]=M[q][z];M[q][z]=t;} long long iv=pw(M[r][c]); for(int i=r+1;i<k;i++) if(M[i][c]){long long f=M[i][c]*iv%p; for(int z=c;z<n;z++) M[i][z]=((M[i][z]-f*M[r][z])%p+p)%p;} r++;} return r;}
static void pr(u S){ if(!S){printf(" 0");return;} printf(" "); for(int i=0;i<n;i++) if(S>>i&1) putchar('1'+i);}
#define pc __builtin_popcount
typedef struct{double k;u S;}W; static int cw(const void*a,const void*b){double x=((W*)a)->k,y=((W*)b)->k;return x<y?-1:x>y;}
static int cs(const void*a,const void*b){u x=*(u*)a,y=*(u*)b;int p=pc(x),q=pc(y);return p!=q?p-q:(x<y?-1:x>y);}

int main(int c,char**v){ n=atoi(v[1]); double T0=atof(v[2]); s^=(unsigned long long)atoi(v[3])*0x9E3779B97F4A7C15ULL; int show=atoi(v[4]); full=(1u<<n)-1; clock_t t0=clock(); static u F[4096]; static W w[4096]; long fam=0,insep=0,nofull=0,nodep=0,red[8]={0}; int shown=0,minm=999,minin=999;
 while((double)(clock()-t0)/CLOCKS_PER_SEC<T0){ int m=0; int mode=rnd()%4; double sc=(rnd()%30)/10.0; for(u S=1;S<full;S++){ double r=(rnd()%10007)/10007.0; w[S-1].S=S; w[S-1].k= mode==0||mode==3? r : (mode==1?-1:1)*pc(S)+sc*r; } qsort(w,full-1,sizeof(W),cw);
  F[m++]=0;F[m++]=full; for(u q=0;q<full-1;q++) if(!bad(F,m,w[q].S)) F[m++]=w[q].S; fam++; if(m<minm) minm=m; int sep=0; for(u X=1;X<full&&!sep;X++){int all=1; for(int i=0;i<m;i++) if(inc(X,F[i])){all=0;break;} sep=all;} if(m-1<=n) nodep++; if(sep) continue; insep++; if(m<minin) minin=m;
  // rank without full
  u H[4096]; int k=0; for(int i=0;i<m;i++) if(F[i]!=full) H[k++]=F[i]; if(rk(H,k,full)<n){ nofull++; if(shown<show){shown++; qsort(F,m,sizeof(u),cs); for(int i=0;i<m;i++) pr(F[i]); puts("");}}
 }
 printf("n=%d fam=%ld min|F|=%d indep=%ld insep=%ld min=%d rank-without-[n] <n: %ld\n",n,fam,minm,nodep,insep,minin,nofull);}
