// largest additive degree-Kirchhoff index sum_{i<j} (d_i+d_j) R_ij over all connected graphs on n vertices. Callbacks for nauty's geng (-DOUTPROC=myproc -DSUMMARY=mysum, MAXN=32), run: ./kem -c -q n [res/mod]
#include <bits/stdc++.h>
typedef unsigned U; static long cnt=0; static int gn; static double b1=-1,b2=-1; static U g1[32],g2[32];
static double K(int n,const U*a){ double M[16][16]; int d[16],m2=0,k=n-1; for(int i=0;i<n;i++)m2+=d[i]=__builtin_popcount(a[i]);
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)M[i][j]=i==j?d[i]:-(double)(a[i]>>j&1);
  // in-place inverse of an SPD matrix by symmetric sweeps
  for(int p=0;p<k;p++){double q=1/M[p][p];double c[16];for(int i=0;i<k;i++)c[i]=M[i][p];for(int i=0;i<k;i++)if(i!=p){double f=c[i]*q;for(int j=0;j<k;j++)if(j!=p)M[i][j]-=f*c[j];}
    for(int i=0;i<k;i++)if(i!=p)M[i][p]=M[p][i]=c[i]*q; M[p][p]=-q;}
  // G = -M is the inverse of the reduced Laplacian; R_ij=G_ii+G_jj-2G_ij, last vertex grounded
  double r=0;for(int i=0;i<k;i++){r+=(d[i]+d[k])*(-M[i][i]);for(int j=0;j<i;j++)r+=(d[i]+d[j])*(-M[i][i]-M[j][j]+2*M[i][j]);}return r;}
extern "C" void myproc(FILE*,unsigned*g,int n){U a[32];gn=n;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);cnt++;double k=K(n,a);
  if(k>b1+1e-7){b2=b1;memcpy(g2,g1,sizeof g1);b1=k;memcpy(g1,a,sizeof a);}else if(k>b2+1e-7){b2=k;memcpy(g2,a,sizeof a);}}
static void pr(const char*s,double b,const U*g){printf("  %s R+=%.8f edges",s,b);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(g[u]>>v&1)printf(" %d-%d",u,v);puts("");}
extern "C" void mysum(unsigned long long,double){printf("n=%d graphs=%ld\n",gn,cnt);pr("largest",b1,g1);pr("second",b2,g2);fflush(stdout);}
