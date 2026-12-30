// All free trees on n vertices (Wright-Richmond-Odlyzko-McKay successor): for profiles F non-decreasing,
// compare the partial sums of 1/mu_2+...+1/mu_m of the tree with c(s)=s(n-s)/F(s) with those of the path.
// mode 0: conjecture. mode 1: generalized tree shifts (no partial sum may increase).
// usage: treex mode n worker workers seed
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef long double D;
static bool nextRooted(V&t,int p=-1){int n=t.size(); if(p<0){p=n-1; while(t[p]==1)p--;} if(p==0)return false;
  int q=p-1; while(t[q]!=t[p]-1)q--; for(int i=p;i<n;i++)t[i]=t[i-(p-q)]; return true;}
static void split(const V&t,V&L,V&R){int m=-1;bool one=false;int n=t.size(); for(int i=0;i<n;i++) if(t[i]==1){ if(one){m=i;break;} one=true;} if(m<0)m=n;
  L.clear();R.clear(); for(int i=1;i<m;i++)L.push_back(t[i]-1); R.push_back(0); for(int i=m;i<n;i++)R.push_back(t[i]);}
static bool nextTree(V&c){V L,R; split(c,L,R); int lh=*max_element(L.begin(),L.end()),rh=*max_element(R.begin(),R.end()); bool ok=rh>=lh;
  if(ok&&rh==lh){ if(L.size()>R.size())ok=false; else if(L.size()==R.size()&&L>R)ok=false;}
  if(ok)return true; int p=L.size(); V nw=c; if(!nextRooted(nw,p))return false;
  if(c[p]>2){V a,b; split(nw,a,b); int h=*max_element(a.begin(),a.end()); for(int i=0;i<=h;i++) nw[nw.size()-(h+1)+i]=i+1;}
  c=nw; return true;}
static int N; static D a[40][40],d[40],e[40];
static void eig(int n){ // eigenvalues of symmetric a -> d, descending (Householder + implicit QL)
  for(int i=n-1;i>=1;i--){int l=i-1;D h=0,sc=0; if(l>0){for(int k=0;k<=l;k++)sc+=fabs(a[i][k]); if(sc==0)e[i]=a[i][l]; else{for(int k=0;k<=l;k++){a[i][k]/=sc;h+=a[i][k]*a[i][k];}
      D f=a[i][l],g=f>=0?-sqrt(h):sqrt(h);e[i]=sc*g;h-=f*g;a[i][l]=f-g;f=0;for(int j=0;j<=l;j++){g=0;for(int k=0;k<=j;k++)g+=a[j][k]*a[i][k];for(int k=j+1;k<=l;k++)g+=a[k][j]*a[i][k];e[j]=g/h;f+=e[j]*a[i][j];}
      D hh=f/(h+h);for(int j=0;j<=l;j++){f=a[i][j];e[j]=g=e[j]-hh*f;for(int k=0;k<=j;k++)a[j][k]-=f*e[k]+g*a[i][k];}}}else e[i]=a[i][l]; d[i]=h;}
  e[0]=0; for(int i=0;i<n;i++)d[i]=a[i][i]; for(int i=1;i<n;i++)e[i-1]=e[i]; e[n-1]=0;
  for(int l=0;l<n;l++){int it=0,m;do{for(m=l;m<n-1;m++){D dd=fabs(d[m])+fabs(d[m+1]);if(fabs(e[m])<=1e-20L*dd)break;} if(m!=l){if(it++>200){fprintf(stderr,"QL\n");exit(2);}
      D g=(d[l+1]-d[l])/(2*e[l]),r=hypot(g,1.);g=d[m]-d[l]+e[l]/(g+copysign(r,g));D s=1,c=1,p=0;int i;for(i=m-1;i>=l;i--){D f=s*e[i],b=c*e[i];e[i+1]=r=hypot(f,g);if(r==0){d[i+1]-=p;e[m]=0;break;}s=f/r;c=g/r;g=d[i+1]-p;r=(d[i]-g)*s+2*c*b;d[i+1]=g+(p=s*r);g=c*r-b;}
      if(r==0&&i>=l)continue;d[l]-=p;e[l]=g;e[m]=0;}}while(m!=l);}
  sort(d,d+n,greater<D>());}
static void partial(const V&par,const vector<D>&F,D*out){ // par[v]<v
  int n=par.size(); static unsigned S[40]; int sz[40]; for(int v=0;v<n;v++)S[v]=1u<<v; for(int v=n-1;v>0;v--)S[par[v]]|=S[v];
  D w[40]; for(int v=1;v<n;v++){sz[v]=__builtin_popcount(S[v]); w[v]=sqrt(F[min(sz[v],n-sz[v])]/((D)sz[v]*(n-sz[v])));}
  for(int i=1;i<n;i++)for(int j=1;j<=i;j++)a[i-1][j-1]=(__builtin_popcount(S[i]&S[j])*(D)n-(D)sz[i]*sz[j])*w[i]*w[j];
  eig(n-1); D c=0; for(int i=0;i<n-1;i++){c+=d[i];out[i]=c;}}
int main(int ac,char**av){int mode=atoi(av[1]);N=atoi(av[2]);int w=atoi(av[3]),W=atoi(av[4]);mt19937_64 rg(atoi(av[5])*1000003ull+N*101+w);
  uniform_real_distribution<double>U(0,1); V c; for(int i=0;i<N/2+1;i++)c.push_back(i); for(int i=1;i<(N+1)/2;i++)c.push_back(i);
  int h=N/2; const int K=7; vector<vector<D>>F(K,vector<D>(h+1)); vector<array<D,40>>P(K); V path(N); for(int i=1;i<N;i++)path[i]=i-1;
  long cnt=0,cases=0,bad=0; D worst=-1,worst0=-1; V par(N),last(N);
  auto newF=[&](){for(int k=0;k<K;k++){ if(k==0)fill(F[k].begin(),F[k].end(),1.); else if(k==1)for(int s=0;s<=h;s++)F[k][s]=s*(D)(N-s);
      else{ // step profiles: a few jumps of random size (factor 1 to 10^4), or random walks
        D x=1; int jumps=1+rg()%3; vector<int>J(jumps); for(int&j:J)j=2+rg()%(h-1); if(k<6){for(int s=0;s<=h;s++){for(int j:J)if(j==s)x*=powl(10,(k==2?1:k==3?2:k==4?.3:4)*U(rg)); F[k][s]=x;}}
        else {x=.01;for(int s=0;s<=h;s++){D z=powl(-logl(1-U(rg)),4);if(U(rg)<.5)x+=z;F[k][s]=x;}}} partial(path,F[k],P[k].data());}};
  newF(); D out[40],o2[40]; bool more=nextTree(c);
  while(more){ if(cnt%W==w){ int mx=0; V deg(N,0); for(int v=0;v<N;v++){last[c[v]]=v; if(v){par[v]=last[c[v]-1];deg[v]++;deg[par[v]]++;}} for(int x:deg)mx=max(mx,x);
      if(mode==0){ if(mx>2) for(int k=0;k<K;k++){partial(par,F[k],out);cases++; for(int m=0;m<N-2;m++){D r=out[m]/P[k][m]-1; (k?worst:worst0)=max(k?worst:worst0,r); if(r>1e-15L){bad++;printf("VIOLATION k %d m %d r %.3Le par",k,m,r);for(int v=1;v<N;v++)printf(" %d",par[v]);printf(" F");for(D z:F[k])printf(" %.21Lg",z);puts("");fflush(stdout);break;}}}}
      else { vector<V>ad(N); for(int v=1;v<N;v++){ad[v].push_back(par[v]);ad[par[v]].push_back(v);}
        for(int x=0;x<N;x++) if(deg[x]>1) for(int s:ad[x]){ int pr=x,y=s; while(deg[y]==2){int nx=ad[y][0]==pr?ad[y][1]:ad[y][0];
              // y interior or endpoint: shift with endpoint y (all interior vertices have degree 2)
              goto test; next: pr=y;y=nx; continue;
              test:; { vector<V> B=ad; int pp=pr; V nb; for(int z:B[y]) if(z!=pp){B[x].push_back(z); for(int&q:B[z]) if(q==y)q=x;} B[y]={pp};
                V o={0},pa(N,-1),id(N,-1); id[0]=0; V np(N); for(size_t i=0;i<o.size();i++)for(int z:B[o[i]])if(id[z]<0){id[z]=o.size();np[id[z]]=i;o.push_back(z);}
                for(int k=0;k<K;k++){partial(par,F[k],out);partial(np,F[k],o2);cases++;for(int m=0;m<N-2;m++){D r=o2[m]/out[m]-1;worst=max(worst,r);if(r>1e-15L){bad++;printf("SHIFT VIOLATION k %d m %d r %.3Le x %d y %d par",k,m,r,x,y);for(int v=1;v<N;v++)printf(" %d",par[v]);printf(" F");for(D z:F[k])printf(" %.21Lg",z);puts("");fflush(stdout);break;}}} }
              goto next; }
            if(deg[y]>2){ vector<V> B=ad; int pp=pr; for(int z:B[y]) if(z!=pp){B[x].push_back(z); for(int&q:B[z]) if(q==y)q=x;} B[y]={pp};
                V o={0},id(N,-1); id[0]=0; V np(N); for(size_t i=0;i<o.size();i++)for(int z:B[o[i]])if(id[z]<0){id[z]=o.size();np[id[z]]=i;o.push_back(z);}
                for(int k=0;k<K;k++){partial(par,F[k],out);partial(np,F[k],o2);cases++;for(int m=0;m<N-2;m++){D r=o2[m]/out[m]-1;worst=max(worst,r);if(r>1e-15L){bad++;printf("SHIFT VIOLATION k %d m %d r %.3Le x %d y %d par",k,m,r,x,y);for(int v=1;v<N;v++)printf(" %d",par[v]);printf(" F");for(D z:F[k])printf(" %.21Lg",z);puts("");fflush(stdout);break;}}} } } }
      if(cnt/W%20==19)newF(); }
    cnt++; if(bad>50)break; more=nextRooted(c)&&nextTree(c); }
  printf("mode %d n %d worker %d: trees %ld cases %ld violations %ld largest rel. excess: constant F %.3Le, other %.3Le\n",mode,N,w,cnt,cases,bad,worst0,worst);}
