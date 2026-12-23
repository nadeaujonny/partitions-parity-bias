// anneal: block on k vertices, ends 0,1 with one link each, min degree delta: maximize R - rho*k, rho=(delta-2)/(delta(delta-1))
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;mt19937_64 rg;static double rnd(){return (rg()>>11)*0x1p-53;}
static double RR(int n,const U*a,int D){double M[24][24],h[24];for(int i=0;i<n;i++){int d=__builtin_popcount(a[i])+(i<2);if(d<D)return -1;h[i]=.5-1./d;for(int j=0;j<n;j++)M[i][j]=0;}
 for(int u=0;u<n;u++)for(U f=a[u]>>(u+1)<<(u+1);f;f&=f-1){int v=__builtin_ctz(f);double g=1/(h[u]+h[v]+1e-9);M[u][u]+=g;M[v][v]+=g;M[u][v]-=g;M[v][u]-=g;}
 for(int k=n-1;k>=2;k--){if(M[k][k]<1e-9)return -1;double p=1/M[k][k];for(int i=0;i<k;i++){double f=M[i][k]*p;if(f!=0)for(int j=0;j<k;j++)M[i][j]-=f*M[k][j];}}
 if(M[0][0]<1e-9)return -1;return h[0]+h[1]+1/M[0][0];}
int main(int c,char**v){int D=atoi(v[1]),k1=atoi(v[2]),k2=atoi(v[3]);rg.seed(atoi(v[4]));double rho=(D-2.)/(D*(D-1.));
 for(int n=k1;n<=k2;n++){double best=-9;U B[24];for(int r=0;r<12;r++){U a[24];for(int i=0;i<n;i++)a[i]=((1u<<n)-1)&~(1u<<i);double cur=RR(n,a,D);long IT=400000;
  for(long k=0;k<IT;k++){double T=.05*pow(.004,double(k)/IT);U s[24];memcpy(s,a,sizeof s);int m=1+(rnd()<.6)+(rnd()<.3)+(rnd()<.1);while(m--){int x=rg()%n,y=rg()%n;if(x==y)continue;if(rnd()<.5){int z=rg()%n;if(z!=x&&z!=y&&(a[x]>>z&1)&&!(a[x]>>y&1)){a[x]^=1u<<z|1u<<y;a[z]^=1u<<x;a[y]^=1u<<x;}}else{a[x]^=1u<<y;a[y]^=1u<<x;}}
   double R=RR(n,a,D);if(R>=0&&(R>=cur||rnd()<exp((R-cur)/T)))cur=R;else memcpy(a,s,sizeof s);if(cur>best+1e-9){best=cur;memcpy(B,a,sizeof B);}}}
  printf("delta=%d k=%d R=%.6f excess=%+.6f ratio %.5f vs %.5f",D,n,best,best-rho*n,best/n,rho);if(best-rho*n>-1e-6){printf(" :");for(int u=0;u<n;u++)for(int w=u+1;w<n;w++)if(B[u]>>w&1)printf(" %d-%d",u,w);}puts("");fflush(stdout);}}
