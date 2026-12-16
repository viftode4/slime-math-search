// flipmm3: partner chosen among flippable pairs (same factor), not random pairs
// Flip-graph random walk for GF(2) 4x4 matrix multiplication (tensor 16x16x16).
// usage: flipmm TARGET SEED MAXFLIPS PLATEAU_RESTART OUTPREFIX
// Terms (a,b,c), a bit (i*4+j) of A, b bit (j*4+k) of B, c bit (i*4+k) of C.
// Flip: two terms sharing factor s: p_i ^= p_j, q_j ^= q_i (keeps the sum).
// Reduction: two terms sharing two factors merge; zero terms are dropped.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint16_t u16;
#define MAXR 128
static u16 X[3][MAXR]; static int R;
static uint64_t rs;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static void rem(int k){ R--; for(int f=0;f<3;f++) X[f][k]=X[f][R]; }
static void reduce_all(void){
  int ch=1;
  while(ch){ ch=0;
    for(int i=0;i<R && !ch;i++){
      if(!X[0][i]||!X[1][i]||!X[2][i]){ rem(i); ch=1; break; }
      for(int j=i+1;j<R && !ch;j++){
        int same[3]; int ns=0, odd=-1;
        for(int f=0;f<3;f++){ if(X[f][i]==X[f][j]) ns++; else odd=f; }
        if(ns==3){ rem(j); rem(i); ch=1; }            // identical terms cancel over GF(2)
        else if(ns==2){ X[odd][i]^=X[odd][j]; rem(j); ch=1; }
      }
    }
  }
}
static u16 BX[3][MAXR]; static int BR=1000;
static int verify(void){
  static unsigned char T[16][16][16];
  memset(T,0,sizeof T);
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){
    int a=i*4+j,b=j*4+k,c=i*4+k; T[a][b][c]^=1; }
  // compare the sum of current terms with the target, cell by cell
  for(int x=0;x<16;x++)for(int y=0;y<16;y++)for(int z=0;z<16;z++){
    int v=0;
    for(int r=0;r<R;r++) v^=((X[0][r]>>x)&1)&((X[1][r]>>y)&1)&((X[2][r]>>z)&1);
    if(v!=T[x][y][z]) return 0; }
  return 1;
}
static void init_naive(void){
  R=0;
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){
    X[0][R]=1u<<(i*4+j); X[1][R]=1u<<(j*4+k); X[2][R]=1u<<(i*4+k); R++; }
}
static void dump(const char*fn){
  FILE*o=fopen(fn,"w"); if(!o){perror(fn);return;}
  fprintf(o,"# GF(2) 4x4 matmul rank %d; each line: a b c as hex masks\n",R);
  for(int r=0;r<R;r++) fprintf(o,"%x %x %x\n",X[0][r],X[1][r],X[2][r]);
  fclose(o);
}
int main(int argc,char**argv){
  if(argc<6){ fprintf(stderr,"usage: flipmm2 TARGET SEED MAXFLIPS RESTART_AFTER OUTPREFIX [PLUS_EVERY [START_FILE]]\n"); return 1; }
  int target=atoi(argv[1]); rs=strtoull(argv[2],0,10)*2654435761ULL+88172645463325252ULL;
  long long maxf=atoll(argv[3]); long long restart=atoll(argv[4]); const char*out=argv[5];
  long long plus_every = argc>6 ? atoll(argv[6]) : 0;
  long long flips=0, since=0; int restarts=0, pluses=0;
  init_naive();
  if(argc>7){ // optional start scheme file: lines "a b c" hex masks
    FILE*fi=fopen(argv[7],"r"); if(!fi){perror(argv[7]);return 3;}
    char line[256]; R=0;
    while(fgets(line,sizeof line,fi)){
      if(line[0]=='#'||line[0]=='\n') continue;
      unsigned a,b,c; if(sscanf(line,"%x %x %x",&a,&b,&c)==3){ X[0][R]=a; X[1][R]=b; X[2][R]=c; R++; }
    }
    fclose(fi);
    fprintf(stderr,"start scheme rank %d from %s\n",R,argv[7]);
  }
  if(!verify()){ fprintf(stderr,"start fails verify\n"); return 2; }
  BR=R; memcpy(BX,X,sizeof X);
  while(flips<maxf){
    // pick a factor and a term, then a partner that shares that factor (flippable pairs only)
    int f=rnd()%3; int i=rnd()%R; int cand[MAXR], nc=0;
    for(int t=0;t<R;t++) if(t!=i && X[f][t]==X[f][i]) cand[nc++]=t;
    int j;
    if(nc>0) j=cand[rnd()%nc];
    else { // no flippable partner: only a plus transition can fire here
      if(!(plus_every && since>0 && since%plus_every==0 && R<=BR && R+1<MAXR)){ since++; flips++; continue; }
      j=(i+1+rnd()%(R-1))%R; }
    if(plus_every && since>0 && since%plus_every==0 && R<=BR && R+1<MAXR && i!=j){
      // plus transition: a b c + a' b' c' = a b c + a' b c + a' b' c + a' b' c' (regrouped as 3 terms)
      // (a+a') b c  +  a' (b+b') c  +  a' b' (c+c')
      int a=X[0][i],b=X[1][i],c=X[2][i],a2=X[0][j],b2=X[1][j],c2=X[2][j];
      X[0][i]=a^a2; X[1][i]=b; X[2][i]=c;
      X[0][j]=a2; X[1][j]=b^b2; X[2][j]=c;
      X[0][R]=a2; X[1][R]=b2; X[2][R]=c^c2; R++;
      pluses++; since++; flips++;
      int before=R; reduce_all(); (void)before;
      continue;
    }
    int p=(f+1)%3, q=(f+2)%3;
    if(rnd()&1){ int t=i;i=j;j=t; }
    X[p][i]^=X[p][j]; X[q][j]^=X[q][i];
    int before=R; reduce_all(); flips++;
    if(R<before) since=0; else since++;
    if(R<BR){
      BR=R; memcpy(BX,X,sizeof X);
      fprintf(stderr,"flips %lld rank %d\n",flips,R);
      if(R<=target){
        if(verify()){ char fn[256]; sprintf(fn,"%s_r%d_s%s.txt",out,R,argv[2]); dump(fn); fprintf(stderr,"WITNESS rank %d -> %s\n",R,fn); }
        else fprintf(stderr,"BUG: rank %d fails verify\n",R);
        break;
      }
    }
    if(since>restart){
      // restart from the best scheme found so far, not from naive
      if(BR<1000){ memcpy(X,BX,sizeof X); R=BR; } else init_naive();
      since=0; restarts++;
    }
  }
  fprintf(stderr,"done flips %lld best %d restarts %d pluses %d\n",flips,BR,restarts,pluses);
  return 0;
}
