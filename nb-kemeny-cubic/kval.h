// K_E^nb from the resistance form on the kernel (degree-2 chains suppressed): 2mK+m = 2 sum l_e l_f R_ef + 2m^2 + m sum q_e l_e
// n<=32, connected, min degree>=2, not a cycle
#include <bits/stdc++.h>
typedef unsigned U;
static double Kval(int n,const U*adj){
  double h[32]; int m2=0,id[32],k=0,g0=-1,bd=0;
  for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]);if(d<2)return -1;m2+=d;h[v]=.5-1./d;id[v]=d>2?k++:-1;if(d>2&&d>bd)bd=d,g0=id[v];}
  int m=m2/2; if(!k)return -1;
  static double M[32][33]; for(int i=0;i<k;i++)for(int j=0;j<=k;j++)M[i][j]=0;
  struct E{int u,v;double l,hu,hv;}; static E es[500]; int ne=0,tot=0;
  for(int u=0;u<n;u++)if(id[u]>=0)for(U f=adj[u];f;f&=f-1){int p=u,c=__builtin_ctz(f),l=1;while(id[c]<0){U o=adj[c]&~(1u<<p);p=c;c=__builtin_ctz(o);l++;}
     // chain u..p-c ; count once
     if(c<u)continue; if(c==u){ if(p<__builtin_ctz(f))continue; } 
     es[ne++]={id[u],id[c],(double)l,h[u],h[c]};tot+=l;
     if(c!=u){double g=1/(h[u]+h[c]);int a=id[u],b=id[c];M[a][a]+=g;M[b][b]+=g;M[a][b]-=g;M[b][a]-=g;}}
  if(tot!=m)return -2; // disconnected pieces that are cycles
  for(int i=0;i<k;i++)M[g0][i]=M[i][g0]=0; M[g0][g0]=1;
  for(int q=0;q<k;q++){ if(q==g0)continue; double p=M[q][q]; if(!(p>1e-10))return -1; p=1/p; M[q][q]=1; for(int j=0;j<k;j++)M[q][j]*=p;
    for(int i=0;i<k;i++)if(i!=q){double f=M[i][q];if(f==0)continue;M[i][q]=0;for(int j=0;j<k;j++)M[i][j]-=f*M[q][j];}}
  for(int i=0;i<k;i++)M[g0][i]=M[i][g0]=0;
  double W[32]={0},sG=0,sq=0;
  for(int e=0;e<ne;e++){int u=es[e].u,v=es[e].v;double l=es[e].l,r=es[e].hu+es[e].hv,a=es[e].hv/r,b=es[e].hu/r;
    W[u]+=l*a;W[v]+=l*b; sG+=l*(es[e].hu*es[e].hv/r+a*a*M[u][u]+b*b*M[v][v]+2*a*b*M[u][v]);
    double x=(M[u][u]+M[v][v]-2*M[u][v])/r; if(u==v)x=0; sq+=l*(1-x)/r;}
  double s=0;for(int e=0;e<ne;e++){double r=es[e].hu+es[e].hv;(void)r;}
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)s+=W[i]*W[j]*M[i][j];
  for(int e=0;e<ne;e++)s+=es[e].l*es[e].l*es[e].hu*es[e].hv/(es[e].hu+es[e].hv); // self part of G_ee' for edges on the same chain
  return (2*(2*m*sG-2*s)+2.*m*m+m*sq-m)/(2.*m);
}
