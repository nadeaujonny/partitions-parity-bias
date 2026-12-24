// anneal: max R(0,1) over lambda-edge-connected simple graphs on h vertices
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int h,L; U A[32];
mt19937_64 rng; double rnd(){return (rng()>>11)*0x1p-53;}
double Rs(){ // solve grounded at 1
  static double M[32][33]; int n=h-1; auto id=[&](int v){return v==0?0:v-1;};
  for(int i=0;i<n;i++)for(int j=0;j<=n;j++)M[i][j]=0;
  for(int v=0;v<h;v++){if(v==1)continue;int i=id(v);M[i][i]=__builtin_popcount(A[v]);for(int u=0;u<h;u++)if(u!=1&&(A[v]>>u&1))M[i][id(u)]-=1;}
  // eliminate from last to first, get Schur at 0
  for(int k=n-1;k>0;k--){double p=M[k][k];if(p<1e-9)return 0;for(int i=0;i<k;i++){double f=M[i][k]/p;if(f)for(int j=0;j<k;j++)M[i][j]-=f*M[k][j];}}
  return 1/M[0][0];}
bool flowok(int t){ // 0->t flow >= L, unit capacities both directions
  static signed char f[32][32];memset(f,0,sizeof f);
  for(int it=0;it<L;it++){int par[32];fill(par,par+h,-1);par[0]=0;int q[32],a=0,b=0;q[b++]=0;
    while(a<b&&par[t]<0){int v=q[a++];for(U m=A[v];m;m&=m-1){int u=__builtin_ctz(m);if(par[u]<0&&f[v][u]<1){par[u]=v;q[b++]=u;}}}
    if(par[t]<0)return false;for(int v=t;v!=0;v=par[v]){f[par[v]][v]++;f[v][par[v]]--;}}
  return true;}
bool ok(){for(int v=0;v<h;v++)if(__builtin_popcount(A[v])<L)return false;for(int t=1;t<h;t++)if(!flowok(t))return false;return true;}
int main(int c,char**v){h=atoi(v[1]);L=atoi(v[2]);int runs=atoi(v[3]);long its=atol(v[4]);rng.seed(h*100+L);double best=0;U B[32];
 for(int r=0;r<runs;r++){for(int i=0;i<h;i++)A[i]=((1u<<h)-1)^(1u<<i);double cur=Rs(),rb=0;
  for(long k=0;k<its;k++){double T=0.15*pow(0.002/0.15,(double)k/its);U S[32];memcpy(S,A,sizeof S);int m=1+rng()%3;
   for(int j=0;j<m;j++){int a=rng()%h,b=rng()%h;if(a==b)continue;A[a]^=1u<<b;A[b]^=1u<<a;}
   double x=Rs();if(x<cur&&rnd()>=exp((x-cur)/T)||!ok()){memcpy(A,S,sizeof S);continue;}cur=x;if(x>best+1e-10){best=x;memcpy(B,A,sizeof B);}rb=max(rb,x);}
 }
 printf("%d %d %.6f  edges",L,h,best);for(int i=0;i<h;i++)for(int j=0;j<i;j++)if(B[i]>>j&1)printf(" %d-%d",j,i);puts("");}
