// Mbar(n) mod 2^64 for n<=N: prod_k (1+3q^k) * prod_{k odd} (1-q^k)   [1/(-q;q) = (q;q^2)]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){int N=atoi(v[1]); uint64_t*a=calloc(N+1,8); a[0]=1;
 for(int k=1;k<=N;k++){ for(int n=N;n>=k;n--) a[n]+=3*a[n-k]; }
 for(int k=1;k<=N;k+=2){ for(int n=N;n>=k;n--) a[n]-=a[n-k]; }
 FILE*f=fopen(v[2],"wb"); fwrite(a,8,N+1,f); fclose(f); return 0;}
