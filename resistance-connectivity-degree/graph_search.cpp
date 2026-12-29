// Annealing over real periodic simple graphs: N vertices per period, edges (a,b) inside a period and (a, b+1).
// Minimise N*energy(drop 1 per period) subject to degree >= L and every potential cut >= L (penalised).
// usage: gr L N seconds seed runs
#include <bits/stdc++.h>
using namespace std; typedef double D; int N,L; int S[40][40][2]; int dg[40]; D x[40];
mt19937_64 R; D rnd(){return (R()>>11)*0x1p-53;}
D energy(){ static D A[40][41]; int n=N-1; for(int i=0;i<n;i++)for(int j=0;j<=n;j++)A[i][j]=0; D c=0;
 auto add=[&](int a,int b,int k){ // (x_b+k-x_a)^2
   c+=k; if(a){A[a-1][a-1]+=1;A[a-1][n]+=k;} if(b){A[b-1][b-1]+=1;A[b-1][n]-=k;} if(a&&b){A[a-1][b-1]-=1;A[b-1][a-1]-=1;} };
 for(int a=0;a<N;a++){for(int b=a+1;b<N;b++)if(S[a][b][0])add(a,b,0);for(int b=0;b<N;b++)if(S[a][b][1]){if(a==b)c+=1;else add(a,b,1);}}
 for(int i=0;i<n;i++){D p=A[i][i];if(p<1e-9)return 1e9;for(int r=i+1;r<n;r++){D f=A[r][i]/p;if(f!=0)for(int j=i;j<=n;j++)A[r][j]-=f*A[i][j];}}
 x[0]=0;for(int i=n-1;i>=0;i--){D s=A[i][n];for(int j=i+1;j<n;j++)s-=A[i][j]*x[j+1];x[i+1]=s/A[i][i];}
 D e=0;for(int a=0;a<N;a++){for(int b=a+1;b<N;b++)if(S[a][b][0])e+=(x[b]-x[a])*(x[b]-x[a]);for(int b=0;b<N;b++)if(S[a][b][1]){D d=x[b]+1-x[a];e+=d*d;}}
 return e;}
int viol(){int v=0;for(int a=0;a<N;a++)v+=max(0,L-dg[a]);
 static D f[40];static int o[40];for(int i=0;i<N;i++){f[i]=x[i]-floor(x[i]);o[i]=i;}sort(o,o+N,[&](int a,int b){return f[a]<f[b];});
 // cut after t-th vertex in cyclic order: number of crossings
 static int rk[40];for(int i=0;i<N;i++)rk[o[i]]=i; static int df[41];memset(df,0,sizeof df);int base=0;
 auto cr=[&](int a,int b,int k){long pa=(long)floor(x[a])*N+rk[a],pb=((long)floor(x[b])+k)*N+rk[b];if(pa>pb)swap(pa,pb);long full=(pb-pa)/N;base+=full;int s=((pa%N)+N)%N;int len=(pb-pa)%N;for(int i=0;i<len;i++)df[(s+i)%N]++;};
 for(int a=0;a<N;a++){for(int b=a+1;b<N;b++)if(S[a][b][0])cr(a,b,0);for(int b=0;b<N;b++)if(S[a][b][1])cr(a,b,1);}
 for(int i=0;i<N;i++){ // skip ties
   int j=(i+1)%N; D g=f[o[j]]-f[o[i]]+(j==0); if(N>1&&g<1e-9)continue; v+=max(0,L-base-df[i]);}
 return v;}
void flip(int a,int b,int k){int s=S[a][b][k]?-1:1;S[a][b][k]^=1;dg[a]+=s;dg[b]+=s;}
int main(int c,char**v){L=atoi(v[1]);N=atoi(v[2]);D T=atof(v[3]);R.seed(atoi(v[4])*7919+L*100+N);int runs=atoi(v[5]);D best=1e9;
 for(int r=0;r<runs;r++){memset(S,0,sizeof S);memset(dg,0,sizeof dg);
  for(int a=0;a<N;a++){for(int b=a+1;b<N;b++)if(rnd()<.8)flip(a,b,0);for(int b=0;b<N;b++)if(rnd()<.35)flip(a,b,1);}
  D W=L*.12*N; auto cost=[&](D&e,int&vi){e=energy();if(e>1e8){vi=99;return 1e9;}vi=viol();return N*e+W*vi;};
  D e;int vi;D cur=cost(e,vi),rb=1e9;auto t0=chrono::steady_clock::now();D fr=0;long it=0;
  while(1){if((it++&255)==0){fr=chrono::duration<D>(chrono::steady_clock::now()-t0).count()/T;if(fr>1)break;}
   D tp=W*.6*pow(.004,fr);int m=1+(rnd()<.6)+(rnd()<.2);int q[3][3];
   for(int i=0;i<m;i++){int a,b,k;if(i&&rnd()<.7){a=q[i-1][0];}else a=R()%N;b=R()%N;k=rnd()<.5;if(k==0){if(a==b)k=0;if(a>b)swap(a,b);if(a==b){b=(a+1)%N;if(a>b)swap(a,b);}}
     if(k==1&&a==b){} q[i][0]=a;q[i][1]=b;q[i][2]=k;flip(a,b,k);}
   D n=cost(e,vi);if(n<=cur||rnd()<exp((cur-n)/tp)){cur=n;if(vi==0&&N*e<rb-1e-9){rb=N*e;if(rb<best-1e-9){best=rb;printf("L %d N %d best %.6f formula %.6f :",L,N,best,(L*L-L+4)/2.-(L%2?((L+1)/2+1.)/(2.*((L+1)/2)*((L+1)/2)-1):0));for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int k=0;k<2;k++)if(S[a][b][k])printf(" %d,%d,%d",a,b,k);puts("");fflush(stdout);}}}
   else for(int i=m-1;i>=0;i--)flip(q[i][0],q[i][1],q[i][2]);}
  fprintf(stderr,"L %d N %d run %d %.6f\n",L,N,r,rb);}
}
