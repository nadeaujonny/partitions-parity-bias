/* Minimal w (base b) with s_b(w)=A and s_b(B*w)=B. Exact layered reachability over states
   (carry of B*w, partial s(w), partial s(B*w)); minimal length, then lexicographically minimal.
   Usage: ./perb b A B maxlen   -> prints "len L" and the digits of w (MSB first, base b), or "none". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static long b,A,B; static long NS;
static inline long ID(long c,long s1,long s2){ return (c*(A+1)+s1)*(B+1)+s2; }
static long dsum(long v){ long s=0; while(v){s+=v%b; v/=b;} return s; }
int main(int argc,char**argv){
  b=atol(argv[1]); A=atol(argv[2]); B=atol(argv[3]); int maxlen=atoi(argv[4]);
  NS=B*(A+1)*(B+1); long W=(NS+63)/64;
  u64 **lay=malloc(sizeof(u64*)*(maxlen+1));
  lay[0]=calloc(W,8); lay[0][0]|=1ULL; /* state (0,0,0) */
  int found=-1;
  for(int i=0;i<maxlen;i++){
    u64 *cur=lay[i], *nx=calloc(W,8); lay[i+1]=nx; long cnt=0;
    for(long w=0;w<W;w++){ u64 x=cur[w]; while(x){ int t=__builtin_ctzll(x); x&=x-1; long id=w*64+t;
      long s2=id%(B+1), r=id/(B+1), s1=r%(A+1), c=r/(A+1);
      for(long d=0; d<b && s1+d<=A; d++){ long v=B*d+c, o=v%b, nc=v/b; if(s2+o>B) continue;
        long nid=ID(nc,s1+d,s2+o); nx[nid>>6]|=1ULL<<(nid&63); } } }
    /* terminal check at length i+1: need top digit nonzero -> check via predecessor with d>=1; simpler: check states and verify top digit later */
    for(long c=0;c<B;c++){ long need=B-dsum(c); if(need<0) continue; long id=ID(c,A,need); if(nx[id>>6]>>(id&63)&1){ found=i+1; break; } }
    if(found>0) break;
  }
  if(found<0){ printf("none up to %d\n",maxlen); return 0; }
  /* backtrack MSB first; leading digit must be >=1 (if 0 were forced, a shorter length would have been found) */
  int L=found; char *best=NULL;
  for(long cf=0; cf<B; cf++){ long need=B-dsum(cf); if(need<0) continue; long id=ID(cf,A,need); if(!(lay[L][id>>6]>>(id&63)&1)) continue;
    long *dig=malloc(sizeof(long)*L); long c=cf,s1=A,s2=need; int ok=1;
    for(int i=L;i>=1;i--){ int done=0;
      for(long d=(i==L?1:0); d<b && !done; d++){
        /* predecessor carry cp: (B*d+cp)/b == c, cp in [0,B-1] */
        long lo=c*b-B*d, hi=lo+b-1; if(lo<0) lo=0; if(hi>B-1) hi=B-1;
        for(long cp=lo; cp<=hi && !done; cp++){ long v=B*d+cp; if(v/b!=c) continue; long o=v%b;
          if(s1-d<0||s2-o<0) continue; long pid=ID(cp,s1-d,s2-o);
          if(lay[i-1][pid>>6]>>(pid&63)&1){ dig[L-i]=d; c=cp; s1-=d; s2-=o; done=1; } } }
      if(!done){ ok=0; break; } }
    if(ok && c==0 && s1==0 && s2==0){
      char *str=malloc(L*4+1); str[0]=0; for(int k=0;k<L;k++){ char t[8]; sprintf(t,"%ld,",dig[k]); strcat(str,t);} 
      if(!best || strlen(str)<strlen(best) || (strlen(str)==strlen(best) && 0)) ; 
      /* compare digit vectors lexicographically */
      if(!best) best=str; else { /* parse compare */ 
        int better=0; char *p=str,*q=best; while(*p&&*q){ long x=strtol(p,&p,10), y=strtol(q,&q,10); p++; q++; if(x!=y){ better=x<y; break;} }
        if(better){ free(best); best=str;} else free(str); }
    } else fprintf(stderr,"cf %ld dead\n",cf);
    free(dig);
  }
  printf("len %d\n%s\n",L,best?best:"backtrack-failed");
  return 0;
}
