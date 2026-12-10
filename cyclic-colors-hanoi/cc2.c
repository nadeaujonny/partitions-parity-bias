// Cyclic-Colors Tower of Hanoi (arXiv 2612.09902): exact optimal move counts by BFS.
// Disks 0..n-1 (0 smallest). State: peg of each disk (base 3) + color of each peg (all disks on a peg share a color);
// empty pegs get color 0 (canonical). Move: top disk of p goes to q if q empty, or top(q) larger and col[p]+1 == col[q] (mod 3);
// the moved disk's color becomes col[p]+1.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n; long long P3;
static inline long long enc(int*peg,int*col){ long long a=0; for(int i=n-1;i>=0;i--) a=a*3+peg[i]; int c[3]; int ne[3]={0,0,0}; for(int i=0;i<n;i++) ne[peg[i]]=1; for(int k=0;k<3;k++) c[k]=ne[k]?col[k]:0; return a*27+c[0]*9+c[1]*3+c[2]; }
static inline void dec(long long s,int*peg,int*col){ int cc=s%27; long long a=s/27; col[0]=cc/9; col[1]=(cc/3)%3; col[2]=cc%3; for(int i=0;i<n;i++){peg[i]=a%3;a/=3;} }
int main(int argc,char**argv){
  n=atoi(argv[1]); int c0=0; P3=1; for(int i=0;i<n;i++) P3*=3; long long NS=P3*27;
  uint8_t*vis=calloc((NS+7)/8,1); long long capc=1<<20,capn=1<<20; long long*cur=malloc(8*capc),*nxt=malloc(8*capn);
  // NOTE: frontier sizes are far below NS/4 in practice (reachable states <= NS)
  int peg[64],col[3]; for(int i=0;i<n;i++) peg[i]=0; col[0]=c0; col[1]=col[2]=0;
  long long s0=enc(peg,col); long long nc=0,nn; cur[nc++]=s0; vis[s0>>3]|=1<<(s0&7);
  long long best[3]={-1,-1,-1}; long long dist=0; long long goal_assign=0; for(int i=0;i<n;i++) goal_assign=goal_assign*3+2;
  int found=0;
  while(nc>0 && found<3){
    for(long long t=0;t<nc;t++){ long long s=cur[t];
      if(s/27==goal_assign){ int cc=s%27%3; if(best[(cc-c0+3)%3]<0){best[(cc-c0+3)%3]=dist; found++;} } }
    if(found==3) break;
    nn=0;
    for(long long t=0;t<nc;t++){ long long s=cur[t]; dec(s,peg,col);
      int top[3]={99,99,99}; for(int i=n-1;i>=0;i--) top[peg[i]]=i;
      for(int p=0;p<3;p++){ if(top[p]==99) continue; int d=top[p];
        for(int q=0;q<3;q++){ if(q==p) continue; int nc2=(col[p]+1)%3;
          if(top[q]!=99){ if(top[q]<d) continue; if(col[q]!=nc2) continue; }
          int pc[3]={col[0],col[1],col[2]}; peg[d]=q; pc[q]=nc2;
          long long ns=enc(peg,pc); peg[d]=p;
          if(!(vis[ns>>3]&(1<<(ns&7)))){ vis[ns>>3]|=1<<(ns&7); if(nn==capn){capn*=2;nxt=realloc(nxt,8*capn);} nxt[nn++]=ns; } } } }
    long long*tmp=cur;cur=nxt;nxt=tmp; long long tc=capc;capc=capn;capn=tc; nc=nn;dist++; }
  printf("%d %lld %lld %lld\n",n,best[0],best[1],best[2]); return 0; }
