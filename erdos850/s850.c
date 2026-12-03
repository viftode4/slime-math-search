// Erdos 850: find x<y with rad(x)=rad(y), rad(x+1)=rad(y+1), rad(x+2)=rad(y+2), y in [lo,hi).
// K=2 mode reports pairs for the first two offsets only (validation). Usage: s850 lo hi K
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
#define S (1<<18)
#define W (S+2)
#define MP 15
static u64 res[W], rad[W]; static u64 pl[W][MP]; static unsigned char np[W];
static unsigned *pr; static size_t npr;
static int K;
static u64 hits=0, found=0;
static int ok_rad(u64 v, const u64*ps, int n){ // primeFactors(v) == ps
  for(int i=0;i<n;i++){ if(v%ps[i]) return 0; do v/=ps[i]; while(v%ps[i]==0);} return v==1; }
static u64 Y; static int YI;
static void dfs(u64 x, int i, const u64*ps, int n, u64 lim){ // x has all primes; multiply further
  if(i==n){ if(x<Y){ int ok=1; for(int k=1;k<K&&ok;k++) ok=ok_rad(x+k,pl[YI+k],np[YI+k]);
      if(ok){ printf("FOUND x=%llu y=%llu K=%d\n",x,Y,K); fflush(stdout); found++; } } return; }
  for(u64 v=x; v<lim; ){ dfs(v,i+1,ps,n,lim); if((u128)v*ps[i]>=lim) break; v*=ps[i]; }
}
int main(int c,char**v){ u64 lo=strtoull(v[1],0,10), hi=strtoull(v[2],0,10); K=atoi(v[3]);
  u64 sq=(u64)sqrtl((long double)(hi+4))+2; char*isc=calloc(sq+1,1); pr=malloc(sizeof(unsigned)*(sq/2+10));
  for(u64 i=2;i<=sq;i++) if(!isc[i]){ pr[npr++]=i; for(u64 j=i*i;j<=sq;j+=i) isc[j]=1; }
  if(lo<2) lo=2;
  for(u64 base=lo; base<hi; base+=S){
    u64 end=base+W; for(u64 i=0;i<W;i++){ res[i]=base+i; rad[i]=1; np[i]=0; }
    for(size_t k=0;k<npr;k++){ u64 p=pr[k]; if(p*p>end) break; u64 st=(base+p-1)/p*p;
      for(u64 m=st;m<end;m+=p){ u64 i=m-base; do res[i]/=p; while(res[i]%p==0); rad[i]*=p; pl[i][np[i]++]=p; } }
    for(u64 i=0;i<W;i++) if(res[i]>1){ rad[i]*=res[i]; pl[i][np[i]++]=res[i]; }
    u64 lim=S; if(base+S>hi) lim=hi-base;
    for(u64 i=0;i<lim;i++){ u64 y=base+i; int all=1; for(int k=0;k<K;k++) if(rad[i+k]==y+k){all=0;break;}
      if(!all) continue; hits++; Y=y; YI=i; dfs(rad[i],0,pl[i],np[i],y); }
  }
  printf("DONE lo=%llu hi=%llu K=%d candidates=%llu found=%llu\n",lo,hi,K,hits,found); return 0; }
