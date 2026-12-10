// Screen for m in M_{1,l} \ M*_{1,l} (arXiv 2612.09467, Question): sqrt(m) = [b, overline(a_1..a_l)], integer a_i in [-A,A].
// X = M(a_1..a_l) = [[p,q],[r,s]], M(c)=[[c,1],[1,0]].  E = M(b) X M(b)^-1 = [[bq+s, bp+r-b^2 q-bs],[q, p-bq]].
// Need E = [[u, m v],[v, u]]: b=(p-s)/(2q), v=q!=0, m=E12/q. Value +sqrt(m) iff u*v>0. Convergence (BEJ Thm 4.3):
// (i) automatic (v!=0); (iii) l even: u!=0 (u^2>=1); l odd: fine; (ii) every cyclic shift W: W21!=0 or |W22|<=1.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
int L,A,MMAX; int a[16]; unsigned char *any,*nd; ll cntany=0,cntnd=0;
static void mul(ll*X,int c){ // X = X * M(c)
  ll p=X[0],q=X[1],r=X[2],s=X[3]; X[0]=p*c+q; X[1]=p; X[2]=r*c+s; X[3]=r; }
static int issq(ll m){ ll t=(ll)sqrtl((long double)m); while(t*t>m)t--; while((t+1)*(t+1)<=m)t++; return t*t==m;}
static void check(){
  ll X[4]={1,0,0,1}; for(int i=0;i<L;i++) mul(X,a[i]);
  ll p=X[0],q=X[1],r=X[2],s=X[3]; if(q==0) return; if((p-s)%(2*q)) return; ll b=(p-s)/(2*q);
  ll u=b*q+s, E12=b*p+r-b*b*q-b*s; if(E12%q) return; ll m=E12/q; if(m<=0||m>MMAX) return; if(issq(m)) return;
  if(!(u*q>0)) return; if(L%2==0 && u==0) return;
  for(int j=0;j<L;j++){ ll W[4]={1,0,0,1}; for(int i=0;i<L;i++) mul(W,a[(j+i)%L]); if(W[2]==0 && llabs(W[3])>1) return; }
  int z=0; for(int i=0;i<L;i++) if(a[i]==0) z=1;
  if(!any[m]){any[m]=1;} if(!z) nd[m]=1;
}
static void rec(int i){ if(i==L){check();return;} for(int c=-A;c<=A;c++){a[i]=c;rec(i+1);} }
int main(int argc,char**argv){ L=atoi(argv[1]);A=atoi(argv[2]);MMAX=atoi(argv[3]); any=calloc(MMAX+1,1); nd=calloc(MMAX+1,1); rec(0);
  int na=0,nn=0; printf("l=%d A=%d m<=%d\n",L,A,MMAX); for(int m=2;m<=MMAX;m++){ na+=any[m]; nn+=nd[m]; }
  printf("|M|=%d |M*|=%d\nin M not M*:",na,nn); for(int m=2;m<=MMAX;m++) if(any[m]&&!nd[m]) printf(" %d",m); printf("\n");
  printf("in M* not M (should be none):"); for(int m=2;m<=MMAX;m++) if(nd[m]&&!any[m]) printf(" %d",m); printf("\nM list:"); int k=0; for(int m=2;m<=MMAX&&k<60;m++) if(any[m]){printf(" %d",m);k++;} printf("\n"); return 0;}
