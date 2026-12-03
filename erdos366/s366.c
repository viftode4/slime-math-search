// Erdos 366: is there n>0 with n 2-full and n+1 3-full?  Enumerates every 3-full m<=N as a^3 b^4 c^5
// (b,c squarefree, coprime: unique), tests m-1 for 2-full (main question) and 3-full (variant: consecutive
// 3-full pair), and m+1 for 2-full (solved variant 3-full,2-full: 8, 12167 -> validation).
// Test: trial division by primes <= N^(1/5); cofactor R>1 has all primes > B and R < B^5, so
// R powerful <=> R square or cube; R 3-full <=> R cube or 4th power.
// Usage: s366 LOG10N SHARD NSHARDS   (shard on a mod NSHARDS)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
static u64 *pr; static int npr; static u128 N;
static u128 iroot(u128 v,int k){ long double g=powl((long double)v,1.0L/k); u128 r=(u128)g; if(r>2) r-=2; else r=0;
  for(;;){ u128 t=1,q=r+1; int ov=0; for(int i=0;i<k;i++){ if(t>((u128)-1)/q){ov=1;break;} t*=q;} if(ov||t>v) return r; r=q; } }
static int ispow(u128 v,int k){ u128 r=iroot(v,k),t=1; for(int i=0;i<k;i++) t*=r; return t==v; }
static int full(u128 v,int k){ // v is k-full (k=2,3)
  if(v<1) return 0;
  for(int i=0;i<npr;i++){ u64 p=pr[i]; if((u128)p*p*p*p*p > v && (u128)p*p > v) break;
    if(v%p==0){ int e=0; do{v/=p;e++;}while(v%p==0); if(e<k) return 0; } }
  if(v==1) return 1;
  if(k==2) return ispow(v,2)||ispow(v,3); return ispow(v,3)||ispow(v,4); }
static int sqfree(u64 x){ for(u64 p=2;p*p<=x;p++) if(x%(p*p)==0) return 0; return 1; }
static u64 gcd(u64 a,u64 b){ while(b){u64 t=a%b;a=b;b=t;} return a; }
int main(int c,char**v){ int L=atoi(v[1]); u64 sh=atoll(v[2]), ns=atoll(v[3]); N=1; for(int i=0;i<L;i++) N*=10;
  u64 B=(u64)powl((long double)N,0.2L)+2; char*cmp=calloc(B+1,1); pr=malloc(8*(B/2+10));
  for(u64 i=2;i<=B;i++) if(!cmp[i]){ pr[npr++]=i; for(u64 j=i*i;j<=B;j+=i) cmp[j]=1; }
  u64 cnt=0,hit=0;
  for(u64 cc=1; (u128)cc*cc*cc*cc*cc<=N; cc++){ if(!sqfree(cc)) continue; u128 c5=(u128)cc*cc*cc*cc*cc;
    for(u64 b=1; c5*b*b*b*b<=N; b++){ if(!sqfree(b)||gcd(b,cc)!=1) continue; u128 cb=c5*b*b*b*b;
      u128 am=iroot(N/cb,3);
      for(u64 a=1+((sh+ns-1)%ns); a<=am; a+=ns){ u128 m=cb*a*a*a; cnt++;
        if(full(m-1,2)){ printf("HIT366 n=%llu%019llu? m-1 2-full m=a^3b^4c^5 a=%llu b=%llu c=%llu%s\n",(u64)((m-1)/10000000000000000000ULL),(u64)((m-1)%10000000000000000000ULL),a,b,cc, full(m-1,3)?" (also 3-full)":""); hit++; fflush(stdout);}
        if(m>1 && full(m+1,2)){ printf("VAL m=%llu%019llu 3-full, m+1 2-full\n",(u64)(m/10000000000000000000ULL),(u64)(m%10000000000000000000ULL)); fflush(stdout);} } } }
  printf("DONE N=1e%d shard %llu/%llu threefull=%llu hits=%llu\n",L,sh,ns,cnt,hit); return 0; }
