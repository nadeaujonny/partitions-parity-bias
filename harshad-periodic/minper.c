/* Minimal w with s(w)=S2 and s(15625 w)=S1 (base 10), via w = 64*N1 + j, N = 15625 w = 10^6 N1 + 15625 j.
   DP over the digits of N1 (from the least significant), digit = 9-e, tracking
   carry of 64*N1+j (0..63), deficit sum(e) (offset), and [min,max] of the digit sum of 64*N1+j so far.
   Usage: ./minper S1 S2 Lmax   -> prints minimal feasible length and a witness N1 (minimal), j. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdlib.h>
#define OFF 54
typedef short i16;
static int dsum(long v){int s=0; while(v){s+=v%10; v/=10;} return s;}
int S1,S2,Lmax,DM;
#define IDX(c,d) ((c)*(DM+1)+(d))
int main(int argc,char**argv){
  S1=atoi(argv[1]); S2=atoi(argv[2]); Lmax=atoi(argv[3]);
  DM = 9*Lmax - S1 + OFF; if(DM<OFF) DM=OFF;
  size_t layer=(size_t)64*(DM+1);
  int store=argc>4; int Lstore=store?atoi(argv[4]):0;
  i16 *mn=malloc(layer*2), *mx=malloc(layer*2), *mn2=malloc(layer*2), *mx2=malloc(layer*2);
  i16 *MN=NULL,*MX=NULL;
  if(store){ MN=malloc((size_t)(Lstore+1)*layer*2); MX=malloc((size_t)(Lstore+1)*layer*2); if(!MN||!MX){printf("oom\n");return 1;} }
  for(size_t k=0;k<layer;k++){mn[k]=32767; mx[k]=-1;}
  int jmax=getenv("ONLYJ0")?1:64; for(int j=0;j<jmax;j++){ int d=OFF-dsum(15625L*j); int k=IDX(j,d); mn[k]=0; mx[k]=0; }
  int found=-1;
  for(int i=0;i<=Lmax;i++){
    if(store && i<=Lstore){ memcpy(MN+(size_t)i*layer,mn,layer*2); memcpy(MX+(size_t)i*layer,mx,layer*2); }
    /* check stop at length i */
    int dt = 9*i - S1 + OFF;
    if(i>0 && dt>=0 && dt<=DM){
      for(int c=0;c<64;c++){ int k=IDX(c,dt); if(mx[k]<0) continue; int need=S2-dsum(c);
        if(need>=mn[k] && need<=mx[k]){ found=i; break; } }
    }
    if(found>=0){ printf("feasible_length %d\n",found); break; }
    if(i==Lmax) break;
    for(size_t k=0;k<layer;k++){mn2[k]=32767; mx2[k]=-1;}
    int dlim = 9*(i+1) + OFF; if(dlim>DM) dlim=DM;
    for(int c=0;c<64;c++) for(int d=0;d<=DM;d++){ int k=IDX(c,d); if(mx[k]<0) continue;
      for(int e=0;e<=9 && d+e<=DM;e++){ int v=64*(9-e)+c; int o=v%10, nc=v/10; int k2=IDX(nc,d+e);
        int a=mn[k]+o, b=mx[k]+o; if(a<mn2[k2]) mn2[k2]=a; if(b>mx2[k2]) mx2[k2]=b; } }
    i16*t=mn;mn=mn2;mn2=t; t=mx;mx=mx2;mx2=t;
  }
  if(found<0){ printf("none up to %d\n",Lmax); return 0; }
  if(!store) return 0;
  /* backtrack from top: choose final carry and digits greedily (smallest digit first = largest e) */
  int L=found; int dt=9*L - S1 + OFF;
  /* try each final carry c in order (any works; N1 minimal is what matters, choose by exploring) */
  char *best=NULL; int bestj=-1;
  for(int cf=0;cf<64;cf++){
    int k=IDX(cf,dt); i16*mnL=MN+(size_t)L*layer, *mxL=MX+(size_t)L*layer;
    if(mxL[k]<0) continue; int need=S2-dsum(cf); if(need<mnL[k]||need>mxL[k]) continue;
    char *dig=malloc(L+1); int c=cf,d=dt,s=need, ok=1;
    for(int i=L;i>=1;i--){ /* choose digit at position i-1 (from top), predecessor at layer i-1 */
      i16*mnP=MN+(size_t)(i-1)*layer,*mxP=MX+(size_t)(i-1)*layer; int done=0;
      for(int e=9;e>=0 && !done;e--){ if(d-e<0) continue;
        for(int cp=0;cp<64;cp++){ int v=64*(9-e)+cp; if(v/10!=c) continue; int o=v%10; int kp=IDX(cp,d-e);
          if(mxP[kp]<0) continue; int sp=s-o; if(sp<mnP[kp]||sp>mxP[kp]) continue;
          dig[i-1]='0'+(9-e); c=cp; d=d-e; s=sp; done=1; break; } }
      if(!done){ ok=0; break; }
    }
    if(!ok){ fprintf(stderr,"cf %d backtrack dead end\n",cf); free(dig); continue; }
    /* at layer 0 must be start state: c=j, d=OFF-dsum(15625j), s=0 */
    if(s!=0 || d!=OFF-dsum(15625L*c)){ fprintf(stderr,"cf %d bad start\n",cf); free(dig); continue; }
    fprintf(stderr,"cf %d ok j=%d\n",cf,c);
    dig[L]=0;
    /* dig[L-1] is most significant: build string MSB first */
    char *str=malloc(L+1); for(int i=0;i<L;i++) str[i]=dig[L-1-i]; str[L]=0;
    if(!best || strcmp(str,best)<0 || (strcmp(str,best)==0 && c<bestj)){ free(best); best=str; bestj=c; } else free(str);
    free(dig);
  }
  if(!best){ printf("backtrack failed\n"); return 0; }
  printf("j %d\nN1 %s\n",bestj,best);
  return 0;
}
