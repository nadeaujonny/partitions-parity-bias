/* Base-b generalization of minper.c: minimal w with s_b(w)=S2 and s_b(beta*w)=S1=beta, where
   b^K = c*beta. Write w = c*N1 + j (0<=j<c); then beta*w = b^K*N1 + beta*j, s(beta*w)=s(N1)+s(beta*j).
   DP over digits (b-1-e) of N1 from the least significant: carry of c*N1+j, deficit sum(e)+offset,
   exact [min,max] of s(c*N1+j). Usage: ./minperb b beta K S2 Lmax [Lstore]  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef int i32;
long b,beta,K,c,S2; int Lmax,DM,OFF,CM;
static long dsum(long v){ long s=0; while(v){s+=v%b; v/=b;} return s; }
#define IDX(cc,d) ((cc)*(DM+1)+(d))
int main(int argc,char**argv){
  b=atol(argv[1]); beta=atol(argv[2]); K=atol(argv[3]); S2=atol(argv[4]); Lmax=atoi(argv[5]);
  long bK=1; for(int i=0;i<K;i++) bK*=b; if(bK%beta){printf("beta does not divide b^K\n");return 1;} c=bK/beta;
  OFF=0; for(long j=0;j<c;j++){ long s=dsum(beta*j); if(s>OFF) OFF=s; }
  long S1=beta; DM=(b-1)*Lmax - S1 + OFF; if(DM<OFF) DM=OFF; CM=c+1;
  size_t layer=(size_t)CM*(DM+1);
  int store=argc>6; int Ls=store?atoi(argv[6]):0;
  i32 *mn=malloc(layer*4),*mx=malloc(layer*4),*mn2=malloc(layer*4),*mx2=malloc(layer*4); short *MN=NULL,*MX=NULL;
  if(store){ MN=malloc((size_t)(Ls+1)*layer*2); MX=malloc((size_t)(Ls+1)*layer*2); if(!MN||!MX){printf("oom\n");return 1;} }
  for(size_t k=0;k<layer;k++){mn[k]=1<<30; mx[k]=-1;}
  long jmax=getenv("ONLYJ0")?1:c; for(long j=0;j<jmax;j++){ int d=OFF-dsum(beta*j); size_t k=IDX(j,d); mn[k]=0; mx[k]=0; }
  int found=-1;
  for(int i=0;i<=Lmax;i++){
    if(store&&i<=Ls){ short*a=MN+(size_t)i*layer,*q=MX+(size_t)i*layer; for(size_t k=0;k<layer;k++){ a[k]=mn[k]>32000?32000:mn[k]; q[k]=mx[k]>32000?32000:mx[k]; } }
    long dt=(b-1)*i - S1 + OFF;
    if(i>0 && dt>=0 && dt<=DM) for(long cc=0;cc<CM;cc++){ size_t k=IDX(cc,dt); if(mx[k]<0) continue; long need=S2-dsum(cc);
      if(need>=mn[k]&&need<=mx[k]){ found=i; break; } }
    if(found>=0){ printf("feasible_length %d\n",found); break; }
    if(i==Lmax) break;
    for(size_t k=0;k<layer;k++){mn2[k]=1<<30; mx2[k]=-1;}
    for(long cc=0;cc<CM;cc++) for(int d=0;d<=DM;d++){ size_t k=IDX(cc,d); if(mx[k]<0) continue;
      for(long e=0;e<b && d+e<=DM;e++){ long v=c*(b-1-e)+cc; long o=v%b, nc=v/b; if(nc>=CM){printf("carry overflow\n");return 1;}
        size_t k2=IDX(nc,d+e); int a=mn[k]+o, bb=mx[k]+o; if(a<mn2[k2]) mn2[k2]=a; if(bb>mx2[k2]) mx2[k2]=bb; } }
    i32*t=mn;mn=mn2;mn2=t; t=mx;mx=mx2;mx2=t;
  }
  if(found<0){ printf("none up to %d\n",Lmax); return 0; }
  if(!store) return 0;
  int L=found; long dt=(b-1)*L - S1 + OFF; char *best=NULL; long bestj=-1;
  for(long cf=0;cf<CM;cf++){ size_t k=IDX(cf,dt); short*mnL=MN+(size_t)L*layer,*mxL=MX+(size_t)L*layer; if(mxL[k]<0) continue;
    long need=S2-dsum(cf); if(need<mnL[k]||need>mxL[k]) continue;
    long *dig=malloc(sizeof(long)*L); long cc=cf,d=dt,s=need; int ok=1;
    for(int i=L;i>=1;i--){ short*mnP=MN+(size_t)(i-1)*layer,*mxP=MX+(size_t)(i-1)*layer; int done=0;
      for(long e=b-1;e>=0&&!done;e--){ if(d-e<0) continue;
        for(long cp=0;cp<CM;cp++){ long v=c*(b-1-e)+cp; if(v/b!=cc) continue; long o=v%b; size_t kp=IDX(cp,d-e);
          if(mxP[kp]<0) continue; long sp=s-o; if(sp<mnP[kp]||sp>mxP[kp]) continue; dig[L-i]=b-1-e; cc=cp; d-=e; s=sp; done=1; break; } }
      if(!done){ ok=0; break; } }
    if(!ok){ fprintf(stderr,"cf %ld dead end\n",cf); free(dig); continue; }
    if(s!=0||cc>=c||d!=OFF-dsum(beta*cc)){ fprintf(stderr,"cf %ld bad start\n",cf); free(dig); continue; }
    char *str=malloc(L*4+1); str[0]=0; for(int q=0;q<L;q++){ char tb[8]; sprintf(tb,"%ld,",dig[q]); strcat(str,tb);} 
    int better=!best; if(best){ char *p=str,*q=best; while(*p&&*q){ long x=strtol(p,&p,10),y=strtol(q,&q,10); p++;q++; if(x!=y){better=x<y;break;} } if(!better && strcmp(str,best)==0 && cc<bestj) better=1; }
    if(better){ free(best); best=str; bestj=cc; } else free(str); free(dig);
  }
  printf("j %ld\nN1 %s\n",bestj,best?best:"none");
  return 0;
}
