/* Leading constant alpha(H) of every kernel H: the maximum of x^T A x on the simplex, where 2mK = l^T A l - sum l.
   stdin: records from kernels.cpp. usage: alpha W K THRESH -- records i with i % K == W; prints those with alpha >= THRESH:
   alpha, number of undominated edges, support of the maximizer | kernel edges.
   Rejection: if (THRESH - 1e-4) J - A = (PSD) + (entrywise >= -5e-5), then alpha < THRESH. Otherwise all faces are enumerated.
   Floating point throughout. Build: gcc -O3 -march=native -ffast-math -fno-finite-math-only -o alpha alpha.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define M 48
#ifndef LOG
#define LOG 50000
#endif
static int solve(double a[M][M+1],int n){for(int c=0;c<n;c++){int p=c;for(int r=c+1;r<n;r++)if(fabs(a[r][c])>fabs(a[p][c]))p=r;if(fabs(a[p][c])<1e-11)return 0;
 if(p!=c)for(int j=c;j<=n;j++){double t=a[p][j];a[p][j]=a[c][j];a[c][j]=t;}
 for(int r=c+1;r<n;r++){double f=a[r][c]/a[c][c];if(f!=0)for(int j=c;j<=n;j++)a[r][j]-=f*a[c][j];}}
 for(int i=n-1;i>=0;i--){double s=a[i][n];for(int j=i+1;j<n;j++)s-=a[i][j]*a[j][n];a[i][n]=s/a[i][i];}return 1;}

static void jac(double a[M][M],double v[M][M],int n){for(int i=0;i<n;i++)for(int j=0;j<n;j++)v[i][j]=(i==j);
 for(int s=0;s<30;s++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=a[i][j]*a[i][j];if(o<1e-22)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double g=a[p][q];if(fabs(g)<1e-15)continue;double th=(a[q][q]-a[p][p])/(2*g),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),z=t*c;
  for(int k=0;k<n;k++){double x=a[k][p],y=a[k][q];a[k][p]=c*x-z*y;a[k][q]=z*x+c*y;}
  for(int k=0;k<n;k++){double x=a[p][k],y=a[q][k];a[p][k]=c*x-z*y;a[q][k]=z*x+c*y;}
  for(int k=0;k<n;k++){double x=v[k][p],y=v[k][q];v[k][p]=c*x-z*y;v[k][q]=z*x+c*y;}}}}
/* Dykstra: find P PSD with P <= B entrywise. returns max(P-B) for an explicitly PSD P (V D+ V^T) */
static double cert(double B[M][M],int n,int it,double eps){static double X[M][M],p[M][M],q[M][M],Y[M][M],a[M][M],v[M][M],Z[M][M];double best=1e9;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){X[i][j]=B[i][j];p[i][j]=q[i][j]=0;}
 for(int t=0;t<it;t++){for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i][j]=X[i][j]+p[i][j];for(int i=0;i<n;i++)for(int j=0;j<n;j++)Z[i][j]=a[i][j];jac(a,v,n);
  double w=-1e9;for(int i=0;i<n;i++)for(int j=0;j<=i;j++){double s=0;for(int k=0;k<n;k++)if(a[k][k]>0)s+=v[i][k]*a[k][k]*v[j][k];Y[i][j]=Y[j][i]=s;if(s-B[i][j]>w)w=s-B[i][j];}
  if(w<best)best=w;if(best<=eps)return best;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){p[i][j]=Z[i][j]-Y[i][j];double u=Y[i][j]+q[i][j],x=u<B[i][j]-eps/2?u:B[i][j]-eps/2;q[i][j]=u-x;X[i][j]=x;}}
 return best;}
int main(int c,char**v){int W=atoi(v[1]),K=atoi(v[2]);double th=atof(v[3]);int V,E;setvbuf(stdout,0,_IOLBF,0);long i=-1,nk=0,nc=0,ne=0;int maxf=0;double gb=0;
 while((V=getchar_unlocked())!=EOF){E=getchar_unlocked();int u[M],w[M];for(int e=0;e<E;e++){u[e]=getchar_unlocked();w[e]=getchar_unlocked();}i++;if(i%K!=W)continue;nk++;
  int D=2*E,t[2*M],h[2*M];for(int e=0;e<E;e++){t[2*e]=u[e];h[2*e]=w[e];t[2*e+1]=w[e];h[2*e+1]=u[e];}
  static double T[M][M],A[M][M];memset(T,0,sizeof T);memset(A,0,sizeof A);
  for(int a=0;a<D;a++){int n=0;for(int b=0;b<D;b++)n+=(t[b]==h[a]&&b!=(a^1));for(int b=0;b<D;b++)if(t[b]==h[a]&&b!=(a^1))T[a][b]=1.0/n;}
  for(int a=0;a<D;a++)A[a/2][a/2]+=.5;
  for(int Y=1;Y<D;Y++){static double a[M][M+1];int S[M],n=0;for(int b=0;b<D;b++)if(b!=Y)S[n++]=b;
   for(int p=0;p<n;p++){for(int q=0;q<n;q++)a[p][q]=(p==q)-T[S[q]][S[p]];a[p][n]=(S[p]==0);}
   if(!solve(a,n)){fprintf(stderr,"singular\n");return 2;}
   for(int z=0;z<n;z++){double x=a[z][n]/2;A[Y/2][S[z]/2]+=x;A[S[z]/2][Y/2]+=x;}}
  /* drop dominated edges: A_f >= A_e entrywise => mass on e can move to f */
  int al[M],F[M],n=0;for(int e=0;e<E;e++)al[e]=1;
  for(int e=0;e<E;e++)for(int f=0;f<E&&al[e];f++)if(f!=e&&al[f]){int ok=1;for(int g=0;g<E&&ok;g++)if(al[g]&&A[f][g]<A[e][g]-1e-12)ok=0;if(ok)al[e]=0;}
  for(int e=0;e<E;e++)if(al[e])F[n++]=e;if(n>maxf)maxf=n;
  {static double Bm[M][M];double g=1e-4;for(int i1=0;i1<n;i1++)for(int j1=0;j1<n;j1++)Bm[i1][j1]=(th-g)-A[F[i1]][F[j1]];double e1=cert(Bm,n,60,g/2);if(e1<=g/2){nc++;goto done;}}
  ne++;double best=-1;long bs=0;for(long s=1;s<(1L<<n);s++){int S[M],k=0;for(int j=0;j<n;j++)if(s>>j&1)S[k++]=F[j];
   static double a[M][M+1];for(int p=0;p<k;p++){for(int q=0;q<k;q++)a[p][q]=A[S[p]][S[q]];a[p][k]=1;}
   if(!solve(a,k))continue;double sm=0;int ok=1;for(int p=0;p<k;p++){sm+=a[p][k];}if(sm<=0)continue;for(int p=0;p<k;p++)if(a[p][k]/sm<1e-10)ok=0;
   if(ok&&1/sm>best){best=1/sm;bs=s;}}
  if(best>gb)gb=best;
  if(best>=th){printf("%.10f n=%d ",best,n);for(int j=0;j<n;j++)if(bs>>j&1)printf("(%d,%d)",u[F[j]],w[F[j]]);printf(" |");for(int e=0;e<E;e++)printf(" %d-%d",u[e],w[e]);puts("");fflush(stdout);}
  done:;
  if(nk%(long)LOG==0){fprintf(stderr,"%ld kernels, %ld below THRESH by certificate, %ld enumerated, best enumerated %.10f, max reduced edges %d\n",nk,nc,ne,gb,maxf);}}
 fprintf(stderr,"END %ld kernels, %ld below THRESH by certificate, %ld enumerated, best enumerated %.10f, max reduced edges %d\n",nk,nc,ne,gb,maxf);}
