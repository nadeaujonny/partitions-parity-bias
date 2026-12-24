// largest relaxation time 1/(1-lambda_2) (simple random walk; uses: relaxation time <= Kemeny constant, so graphs with small K are skipped) over all connected graphs on n vertices. Callbacks for nauty's geng (-DOUTPROC=myproc -DSUMMARY=mysum, MAXN=32), run: ./kem -c -q n [res/mod]
#include <bits/stdc++.h>
typedef unsigned U; static long cnt=0; static int gn; static double b1=-1,b2=-1; static U g1[32],g2[32];
static double K(int n,const U*a){ double M[16][16]; int d[16],m2=0,k=n-1; for(int i=0;i<n;i++)m2+=d[i]=__builtin_popcount(a[i]);
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)M[i][j]=i==j?d[i]:-(double)(a[i]>>j&1);
  // in-place inverse of an SPD matrix by symmetric sweeps
  for(int p=0;p<k;p++){double q=1/M[p][p];double c[16];for(int i=0;i<k;i++)c[i]=M[i][p];for(int i=0;i<k;i++)if(i!=p){double f=c[i]*q;for(int j=0;j<k;j++)if(j!=p)M[i][j]-=f*c[j];}
    for(int i=0;i<k;i++)if(i!=p)M[i][p]=M[p][i]=c[i]*q; M[p][p]=-q;}
  double s=0,t=0;for(int i=0;i<k;i++){s-=d[i]*M[i][i];double r=0;for(int j=0;j<k;j++)r-=M[i][j]*d[j];t+=d[i]*r;} return s-t/m2;}
static double T(int n,const U*a){ // power iteration on the lazy walk is slow, so: Jacobi eigenvalues of the normalized adjacency matrix
  double A[16][16];int d[16];for(int i=0;i<n;i++)d[i]=__builtin_popcount(a[i]);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=(a[i]>>j&1)/sqrt((double)d[i]*d[j]);
  for(int s=0;s<60;s++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=A[i][j]*A[i][j];if(o<1e-26)break;
    for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){if(fabs(A[p][q])<1e-300)continue;double h=(A[q][q]-A[p][p])/(2*A[p][q]),t=(h>=0?1:-1)/(fabs(h)+sqrt(h*h+1)),c=1/sqrt(t*t+1),z=t*c;
      for(int k=0;k<n;k++){double x=A[k][p],y=A[k][q];A[k][p]=c*x-z*y;A[k][q]=z*x+c*y;}for(int k=0;k<n;k++){double x=A[p][k],y=A[q][k];A[p][k]=c*x-z*y;A[q][k]=z*x+c*y;}}}
  double w[16];for(int i=0;i<n;i++)w[i]=A[i][i];std::sort(w,w+n);return 1/(1-w[n-2]);}
extern "C" void myproc(FILE*,unsigned*g,int n){U a[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);cnt++;double k=K(n,a);if(k<b2-1e-9)return;k=T(n,a);
  if(k>b1+1e-9){b2=b1;memcpy(g2,g1,sizeof g1);b1=k;memcpy(g1,a,sizeof a);}else if(k>b2+1e-9){b2=k;memcpy(g2,a,sizeof a);}}
static void pr(const char*s,double b,const U*g){printf("  %s tau=%.10f edges",s,b);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(g[u]>>v&1)printf(" %d-%d",u,v);puts("");}
extern "C" void mysum(unsigned long long,double){printf("n=%d graphs=%ld\n",gn,cnt);pr("largest",b1,g1);pr("second",b2,g2);fflush(stdout);}
