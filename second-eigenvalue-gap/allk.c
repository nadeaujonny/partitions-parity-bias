/* For every graph from geng: the smallest mu_k - lambda_k - 1 over all k with lambda_k >= 1
   (k-th largest Laplacian and adjacency eigenvalues).
   Compile nauty's geng.c with -DMAXN=WORDSIZE -DWORDSIZE=32 -DOUTPROC=hookout -DSUMMARY=hooksum and link
   this file (same -D flags for MAXN and WORDSIZE). Example: ./geng -cq 11 0/600
   A line "VIOLATION" is a graph with mu_k < lambda_k + 1 (tolerance 1e-7); the last line gives the number of
   graphs and, for each delta, the smallest value and a graph that has it.
   Eigenvalues only: Householder tridiagonalization and QL. Written with Claude (Anthropic). */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "gtools.h"
#include <stdlib.h>
static int cmp(const void*x,const void*y){double p=*(double*)x,q=*(double*)y;return p<q?-1:p>q;}
static void eig(double*a,int n,double*d){static double e[40];
#define a(i,j) a[(i)*n+(j)]
 for(int i=n-1;i>0;i--){int l=i-1;double h=0,s=0;if(l>0){for(int k=0;k<=l;k++)s+=fabs(a(i,k));if(s==0)e[i]=a(i,l);else{for(int k=0;k<=l;k++){a(i,k)/=s;h+=a(i,k)*a(i,k);}double f=a(i,l),g=f>=0?-sqrt(h):sqrt(h);e[i]=s*g;h-=f*g;a(i,l)=f-g;f=0;for(int j=0;j<=l;j++){g=0;for(int k=0;k<=j;k++)g+=a(j,k)*a(i,k);for(int k=j+1;k<=l;k++)g+=a(k,j)*a(i,k);e[j]=g/h;f+=e[j]*a(i,j);}double hh=f/(h+h);for(int j=0;j<=l;j++){f=a(i,j);e[j]=g=e[j]-hh*f;for(int k=0;k<=j;k++)a(j,k)-=f*e[k]+g*a(i,k);}}}else e[i]=a(i,l);}
 for(int i=0;i<n;i++)d[i]=a(i,i);for(int i=1;i<n;i++)e[i-1]=e[i];e[n-1]=0;
 for(int l=0;l<n;l++){int it=0,m;do{for(m=l;m<n-1;m++){double dd=fabs(d[m])+fabs(d[m+1]);if(fabs(e[m])<=1e-14*dd)break;}if(m!=l){if(it++>80){printf("NOCONV\n");break;}double g=(d[l+1]-d[l])/(2*e[l]),r=sqrt(g*g+1);g=d[m]-d[l]+e[l]/(g+(g>=0?r:-r));double s=1,c=1,p=0;int i;for(i=m-1;i>=l;i--){double f=s*e[i],b=c*e[i];e[i+1]=r=sqrt(f*f+g*g);if(r==0){d[i+1]-=p;e[m]=0;break;}s=f/r;c=g/r;g=d[i+1]-p;r=(d[i]-g)*s+2*c*b;d[i+1]=g+(p=s*r);g=c*r-b;}if(r==0&&i>=l)continue;d[l]-=p;e[l]=g;e[m]=0;}}while(m!=l);}
 qsort(d,n,sizeof(double),cmp);}
static long long cnt=0,viol=0;static double best[40];static char bg[40][64];static int init=0;
void hookout(FILE*f,graph*g,int n){
 if(!init){for(int q=0;q<40;q++)best[q]=99;init=1;}
 double a[1024],b[1024],m[40],l[40];int dl=99,md=0;memset(a,0,sizeof(double)*n*n);
 for(int i=0;i<n;i++){int d=0;for(int j=0;j<n;j++)if(g[i]&bit[j]){a[i*n+j]=-1;d++;}a[i*n+i]=d;if(d<dl)dl=d;}
 for(int q=0;q<n*n;q++)b[q]=(q%(n+1))?-a[q]:0;eig(b,n,l);cnt++;
 double w=99;for(int k=0;k<n;k++){double x=l[n-1-k];if(x<1-1e-9)break;if(!md)eig(a,n,m),md=1;double z=m[n-1-k]-x-1;if(z<w)w=z;}
 if(w<best[dl]-1e-9){best[dl]=w;strncpy(bg[dl],ntog6(g,1,n),63);bg[dl][strcspn(bg[dl],"\n")]=0;}
 if(w<-1e-7){viol++;printf("VIOLATION %.9f %s",w,ntog6(g,1,n));fflush(stdout);}}
void hooksum(nauty_counter nout,double cpu){printf("SUM n graphs %lld viol %lld",cnt,viol);for(int d=0;d<40;d++)if(init&&best[d]<98)printf(" | d%d %.5f %s",d,best[d],bg[d]);printf("\n");}
