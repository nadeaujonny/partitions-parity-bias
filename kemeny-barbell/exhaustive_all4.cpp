// Connected graphs on n vertices from nauty's geng (-DOUTPROC=myproc -DSUMMARY=mysum -DMAXN=32 -DWORDSIZE=32): largest and second largest
// Kemeny constant, relaxation time, multiplicative and additive degree-Kirchhoff index, for the ordinary random walk.
#include <bits/stdc++.h>
typedef unsigned U; static long cnt=0,eig=0; static int gn; static const double T0=34; struct Top{long ties=0;double a=-1,b=-1;U g[32],h[32];
 inline void put(double k,const U*x,int n){if(fabs(k-a)<=1e-7)ties++;if(k<=b+1e-7)return;if(k>a+1e-7){ties=1;b=a;memcpy(h,g,sizeof g);a=k;memcpy(g,x,4*n);}else if(k<a-1e-7){b=k;memcpy(h,x,4*n);}}}; static Top K,T,R,S;
static double tau(int n,const U*a){double A[16][16];int d[16];for(int i=0;i<n;i++)d[i]=__builtin_popcount(a[i]);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=(a[i]>>j&1)/sqrt((double)d[i]*d[j]);
  for(int s=0;s<60;s++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=A[i][j]*A[i][j];if(o<1e-26)break;
    for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){if(fabs(A[p][q])<1e-300)continue;double h=(A[q][q]-A[p][p])/(2*A[p][q]),t=(h>=0?1:-1)/(fabs(h)+sqrt(h*h+1)),c=1/sqrt(t*t+1),z=t*c;
      for(int k=0;k<n;k++){double x=A[k][p],y=A[k][q];A[k][p]=c*x-z*y;A[k][q]=z*x+c*y;}for(int k=0;k<n;k++){double x=A[p][k],y=A[q][k];A[p][k]=c*x-z*y;A[q][k]=z*x+c*y;}}}
  double w[16];for(int i=0;i<n;i++)w[i]=A[i][i];std::sort(w,w+n);return 1/(1-w[n-2]);}
extern "C" void myproc(FILE*,unsigned*g,int n){U a[32];gn=n;if(!cnt&&n==12)T.a=T.b=T0;cnt++;int d[16],m2=0,k=n-1;for(int i=0;i<n;i++)a[n-1-i]=g[i]>>(32-n);for(int i=0;i<n;i++)m2+=d[i]=__builtin_popcount(a[i]);
  alignas(64) double M[16][16]; for(int i=0;i<k;i++){for(int j=0;j<k;j++)M[i][j]=-(double)(a[i]>>j&1);M[i][i]=d[i];for(int j=k;j<16;j++)M[i][j]=0;}
  for(int p=0;p<k;p++){double q=1/M[p][p];alignas(64) double r[16];for(int j=0;j<16;j++)r[j]=M[p][j];r[p]=0;
    for(int i=0;i<k;i++)if(i!=p){double f=r[i]*q;for(int j=0;j<16;j++)M[i][j]-=f*r[j];M[i][p]=f;} for(int j=0;j<16;j++)M[p][j]=r[j]*q;M[p][p]=-q;}
  // G=-M; with sums: s=sum d_i G_ii, t=sum d_i d_j G_ij, u=sum G_ii, v=sum d_i G_ij (all j)
  double s=0,t=0,u=0,v=0;for(int i=0;i<k;i++){s-=d[i]*M[i][i];u-=M[i][i];double x=0,y=0;for(int j=0;j<k;j++){x-=M[i][j]*d[j];y-=M[i][j];}t+=d[i]*x;v+=d[i]*y;}
  double kk=s-t/m2;K.put(kk,a,n);R.put(kk*m2,a,n);S.put(n*s+m2*u-2*v,a,n);if(kk>T.b){eig++;T.put(tau(n,a),a,n);}}
static void pr(const char*s,Top&t){printf("%s %.8f",s,t.a);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(t.g[u]>>v&1)printf(" %d-%d",u,v);printf(" | second %.8f",t.b);for(int u=0;u<gn;u++)for(int v=u+1;v<gn;v++)if(t.b>0&&(t.h[u]>>v&1))printf(" %d-%d",u,v); printf(" ties=%ld\n",t.ties);}
extern "C" void mysum(unsigned long long,double){printf("n=%d graphs=%ld eig=%ld\n",gn,cnt,eig);pr("kemeny",K);pr("relax",T);pr("mult",R);pr("add",S);fflush(stdout);}
