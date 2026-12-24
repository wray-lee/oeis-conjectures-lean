// mk_orb.c: orbit sums of vincular pattern counts.
// argv: n K mask norb seed startidx
// mask bit i (i=0..K-2) set => pattern positions i,i+1 must be consecutive in sigma.
// Row order: pattern index = Lehmer rank of alpha: idx = sum_j d_j*(K-1-j)! where
// d_j = #{later letters of alpha smaller than alpha_j}  (factorial number system).
// Orbit r: start code from splitmix64(seed, startidx+r); idx=0 => zero code.
// For each t=0..P-1 (P=lcm(1..n)): digits = (start_p + t) mod (n-p), unrank to sigma,
// count pattern occurrences over admissible position subsets.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <windows.h>
static uint64_t sm_state;
static uint64_t splitmix64(void){ uint64_t z=(sm_state+=0x9E3779B97F4A7C15ULL);
 z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static long long gg(long long a,long long b){return b?gg(b,a%b):a;}
int main(int argc,char**v){ SetPriorityClass(GetCurrentProcess(),IDLE_PRIORITY_CLASS);
 if(argc<7){fprintf(stderr,"usage: mk_orb n K mask norb seed start\n");return 1;}
 int n=atoi(v[1]),K=atoi(v[2]),req=atoi(v[3]),R=atoi(v[4]);
 long long seed=atoll(v[5]); int start=atoi(v[6]);
 long long P=1; for(int i=2;i<=n;i++) P=P/gg(P,i)*i;
 int F=1; for(int i=2;i<=K;i++) F*=i;
 int fact[16]; fact[0]=1; for(int i=1;i<16;i++) fact[i]=fact[i-1]*i;
 // admissible subsets
 int maxsub=40000; int *subs=malloc(sizeof(int)*maxsub*16); int nsub=0;
 int x[16]; for(int i=0;i<K;i++) x[i]=i;
 for(;;){
   int ok=1;
   for(int i=0;i<K-1;i++) if(((req>>i)&1) && x[i+1]!=x[i]+1){ok=0;break;}
   if(ok){ if(nsub>=maxsub){fprintf(stderr,"too many subsets\n");return 1;}
     for(int i=0;i<K;i++) subs[nsub*16+i]=x[i]; nsub++; }
   int i=K-1; while(i>=0 && x[i]==n-K+i) i--; if(i<0) break;
   x[i]++; for(int j=i+1;j<K;j++) x[j]=x[j-1]+1;
 }
 long long *S=malloc(sizeof(long long)*(size_t)F);
 int L[24], s[24], avail[24];
 for(int r=0;r<R;r++){ int idx=start+r;
   if(idx==0){ for(int i=0;i<n;i++) L[i]=0; }
   else{
     sm_state = (uint64_t)(seed*1000003ULL + (uint64_t)idx*2654435761ULL) ^ 0xD1B54A32D192ED03ULL;
     splitmix64();
     for(int i=0;i<n;i++) L[i]=(int)(splitmix64()%(uint64_t)(n-i));
   }
   memset(S,0,sizeof(long long)*(size_t)F);
   for(long long t=0;t<P;t++){
     for(int i=0;i<n;i++) avail[i]=i;
     int m=n;
     for(int i=0;i<n;i++){ int mm=n-i; int d=L[i]+(int)(t%mm); if(d>=mm)d-=mm;
       s[i]=avail[d]; for(int j=d;j<m-1;j++) avail[j]=avail[j+1]; m--; }
     for(int q=0;q<nsub;q++){ int *X=subs+q*16; int id=0;
       for(int i=0;i<K;i++){ int si=s[X[i]]; int cc=0;
         for(int j=i+1;j<K;j++) cc += (s[X[j]]<si);
         id += cc*fact[K-1-i]; }
       S[id]++; }
   }
   for(int p=0;p<F;p++) printf("%lld%c",S[p],p==F-1?'\n':' ');
   fflush(stdout);
 }
 return 0; }
