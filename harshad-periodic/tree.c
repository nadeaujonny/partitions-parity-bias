/* BFS of the Harshad quotient tree T_b(a0): children of m are m*x with x = digitsum_b(m*x), x>=2.
   Nodes stored as base-b digit arrays (little-endian). Usage: ./tree b a0 maxlevel [maxseconds] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned char u8;
typedef struct { int d; u8 *dig; } Node;
static int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a<0?-a:a; }
int main(int argc,char**argv){
  int b=atoi(argv[1]); long a0=atol(argv[2]); int maxlev=atoi(argv[3]); double maxsec=argc>4?atof(argv[4]):1e18;
  clock_t t0=clock();
  Node *cur=malloc(sizeof(Node)); int ncur=1;
  { u8 tmp[64]; int d=0; long v=a0; while(v){tmp[d++]=v%b; v/=b;} cur[0].d=d; cur[0].dig=malloc(d); memcpy(cur[0].dig,tmp,d); }
  long total=1; int maxd=0;
  unsigned *work=NULL; int workcap=0;
  for(int lev=0; lev<maxlev; lev++){
    int cap=1024, nnext=0; Node *next=malloc(cap*sizeof(Node));
    for(int i=0;i<ncur;i++){
      Node *m=&cur[i]; int d=m->d;
      int ds=0; for(int k=0;k<d;k++) ds+=m->dig[k];
      int mm=ds%(b-1); /* m mod (b-1) */
      int s=(b-1)/gcd(mm-1,b-1);
      if(workcap<d+40){ workcap=d+40; work=realloc(work,workcap*sizeof(unsigned)); }
      for(long x=s; ; x+=s){
        if(x<2) continue;
        int dx=0; long t=x; while(t){dx++; t/=b;}
        if(x > (long)(b-1)*(d+dx)) break;
        /* digit sum of m*x in base b */
        unsigned long carry=0; long sum=0; int len=0;
        for(int k=0;k<d;k++){ unsigned long v=(unsigned long)m->dig[k]*x+carry; work[len++]=v%b; sum+=v%b; carry=v/b; }
        while(carry){ work[len++]=carry%b; sum+=carry%b; carry/=b; }
        if(sum==x){
          if(nnext==cap){cap*=2; next=realloc(next,cap*sizeof(Node));}
          next[nnext].d=len; next[nnext].dig=malloc(len); for(int k=0;k<len;k++) next[nnext].dig[k]=work[k];
          if(len>maxd) maxd=len;
          nnext++;
        }
      }
    }
    for(int i=0;i<ncur;i++) free(cur[i].dig); free(cur);
    cur=next; ncur=nnext; total+=nnext;
    double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
    if(lev%25==0 || nnext==0) { printf("level %d nodes %d total %ld maxdigits %d time %.1f\n",lev+1,nnext,total,maxd,el); fflush(stdout); }
    if(nnext==0){ printf("FINITE b=%d a0=%ld height %d size %ld maxdigits_deepest %d\n",b,a0,lev,total,maxd); return 0; }
    if(el>maxsec){ printf("STOP at level %d (time)\n",lev+1); return 0; }
  }
  printf("STOP maxlevel\n"); return 0;
}
