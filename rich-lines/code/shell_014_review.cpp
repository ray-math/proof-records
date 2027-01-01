// 014 유한 구간의 두 번째 검산. 별도 AI 검토자가 shell_014.cpp를 보고 설명을 확인한 뒤 다른 방법으로 따로 짰다.
//   g++ -std=c++17 -O3 -march=native -fopenmp -o my shell_014_review.cpp && ./my lo R n0 n1 2
// 평면을 법벡터 대신 Z^3/Zp = Z^2의 원시 방향으로 묶고, 궤도쌍도 다른 순서의 하강법으로 고른다.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <set>
#include <numeric>
#include <array>
#include <cmath>
#include <omp.h>
using namespace std; typedef int64_t I; typedef array<I,3> A;
#define CK(x) do{if(!(x)){printf("FAIL %s line %d\n",#x,__LINE__);exit(2);}}while(0)
I eg(I a,I b,I&x,I&y){ if(!b){x=a<0?-1:1;y=0;return llabs(a);} I u,w; I g=eg(b,a%b,u,w); x=w;y=u-(a/b)*w; return g;}
int main(int c,char**v){
  I lo=atoll(v[1]),R=atoll(v[2]);int n0=atoi(v[3]),n1=atoi(v[4]);int step=atoi(v[5]);const char*dump=c>6?v[6]:0;
  vector<A> rep,L;vector<int> orb;vector<I> sz;
  for(I a=1;a*a<=R;a++)for(I b=0;b<=a;b++)for(I d=0;d<=b;d++){I s=a*a+b*b+d*d;if(s<=lo||s>R||gcd(a,gcd(b,d))!=1)continue;
    set<A> im;A t={a,b,d};int pm[3]={0,1,2};
    do for(int m=0;m<8;m++){A w;for(int i=0;i<3;i++)w[i]=t[pm[i]]*((m>>i&1)?-1:1);A nw={-w[0],-w[1],-w[2]};im.insert(max(w,nw));}while(next_permutation(pm,pm+3));
    for(auto&w:im){L.push_back(w);orb.push_back(rep.size());}rep.push_back(t);sz.push_back(im.size());}
  int K=L.size(),M=rep.size();{set<A>q(L.begin(),L.end());CK((int)q.size()==K);}
  // independent direct count of primitive vectors
  {I B=sqrt((double)R)+1,t=0;for(I x=-B;x<=B;x++)for(I y=-B;y<=B;y++)for(I z=-B;z<=B;z++){I s=x*x+y*y+z*z;if(s>lo&&s<=R&&gcd(x,gcd(y,z))==1)t++;}CK(t==2*K);}
  vector<I> cov(M);vector<vector<I>> hist(M);vector<vector<int>> T(M,vector<int>(M));
  #pragma omp parallel for schedule(dynamic)
  for(int o=0;o<M;o++){A p=rep[o];
    // linear forms f=(p1/g,-p0/g,0)..., built so that (f,h):Z^3->Z^2 is onto with kernel Zp
    I x,y;I g=eg(p[0],p[1],x,y);CK(p[0]*x+p[1]*y==g&&g>0);
    A f={p[1]/g,-p[0]/g,0}; I s,t;I one=eg(g,p[2],s,t);CK(one==1);
    // coords: u=f.q ; e=(x q0+y q1) with p->g ; h = p2*e - g*q2 
    A h={p[2]*x,p[2]*y,-g};
    // f x h must be +-p (<=> onto with kernel Zp)
    A cr={f[1]*h[2]-f[2]*h[1],f[2]*h[0]-f[0]*h[2],f[0]*h[1]-f[1]*h[0]};
    CK((cr==p)||(cr==A{-p[0],-p[1],-p[2]}));
    vector<array<int32_t,3>> k;k.reserve(K);int self=0;
    for(int i=0;i<K;i++){I a=0,b=0;for(int j=0;j<3;j++){a+=f[j]*L[i][j];b+=h[j]*L[i][j];}
      if(!a&&!b){self++;CK(L[i]==p);continue;}I d=gcd(a,b);if(a<0||(a==0&&b<0))d=-d;a/=d;b/=d;CK(llabs(a)<2000000000&&llabs(b)<2000000000);k.push_back({(int)a,(int)b,orb[i]});}
    CK(self==1);sort(k.begin(),k.end());hist[o].assign(200000/1,0);I tot=0;
    for(size_t i=0,j;i<k.size();i=j){j=i+1;while(j<k.size()&&k[j][0]==k[i][0]&&k[j][1]==k[i][1])j++;int r=j-i+1;tot+=r-1;CK(r<200000);hist[o][r]++;if(r==2)T[o][k[i][2]]++;else cov[o]++;}
    CK(tot==K-1);while(hist[o].size()&&!hist[o].back())hist[o].pop_back();}
  size_t mr=0;for(auto&x:hist)mr=max(mr,x.size());I S3=0;
  for(size_t r=3;r<mr;r++){I s=0;for(int o=0;o<M;o++)if(r<hist[o].size())s+=hist[o][r]*sz[o];CK(s%r==0);S3+=s/r;}
  for(int o=0;o<M;o++)for(int q=0;q<M;q++)CK(sz[o]*T[o][q]==sz[q]*T[q][o]);
  for(int o=0;o<M;o++)CK(sz[o]*T[o][o]%2==0);
  // global pair list
  vector<I> av(M);for(int o=0;o<M;o++)for(int q=0;q<M;q++)av[o]+=T[o][q];
  struct P{int o,q;double w;};vector<P> base;for(int o=0;o<M;o++)for(int q=o;q<M;q++)if(T[o][q])base.push_back({o,q,0});
  double worst=0;int wn=0,bad=0,cntn=0;I fixbad=0;(void)fixbad;
  #pragma omp parallel for schedule(dynamic)
  for(int n=n0;n<=n1;n+=step){
    vector<I> cc=cov;auto e=base;vector<double> need(M);
    for(int o=0;o<M;o++)need[o]=max<I>(0,n-cov[o])/(double)(av[o]+1); // fraction of available planes wanted
    for(auto&p:e){double a=need[p.o],b=need[p.q];p.w=min(a,b)<=0?1e9:-(max(a,b)+0.3*min(a,b));}
    sort(e.begin(),e.end(),[](const P&a,const P&b){return a.w!=b.w?a.w<b.w:a.o!=b.o?a.o<b.o:a.q<b.q;});
    vector<char> on(e.size());
    auto D=[&](int o,I ch){return sz[o]*(max<I>(0,n-cc[o]-ch)-max<I>(0,n-cc[o]));};
    for(int pass=0;pass<3;pass++){int chg=0;for(size_t i=0;i<e.size();i++){auto&p=e[i];if(p.w>1e8)break;int sg=on[i]?-1:1;I dl;
        if(p.o==p.q)dl=sg*sz[p.o]*T[p.o][p.o]/2+D(p.o,sg*T[p.o][p.o]);
        else dl=sg*sz[p.o]*T[p.o][p.q]+D(p.o,sg*T[p.o][p.q])+D(p.q,sg*T[p.q][p.o]);
        if(dl<0){on[i]^=1;chg++;cc[p.o]+=sg*T[p.o][p.q];if(p.o!=p.q)cc[p.q]+=sg*T[p.q][p.o];}}if(!chg)break;}
    // recompute from scratch
    I S=S3;vector<I> c2=cov;for(size_t i=0;i<e.size();i++)if(on[i]){auto&p=e[i];c2[p.o]+=T[p.o][p.q];if(p.o!=p.q){c2[p.q]+=T[p.q][p.o];S+=sz[p.o]*T[p.o][p.q];}else S+=sz[p.o]*T[p.o][p.o]/2;}
    CK(c2==cc);I def=0;for(int o=0;o<M;o++)def+=sz[o]*max<I>(0,n-c2[o]);S+=def;double r=S/(double)n/n;
    #pragma omp critical
    {cntn++;if(r>worst){worst=r;wn=n;}if(S>(I)n*n||K<3*n+4){bad++;printf("BAD n=%d K=%d S/n2=%.5f\n",n,K,r);}
     if(dump&&n==n0){FILE*F=fopen(dump,"w");fprintf(F,"%d %d %ld\n",n,K,(long)S);for(size_t i=0;i<e.size();i++)if(on[i]){A a=rep[e[i].o],b=rep[e[i].q];fprintf(F,"%ld %ld %ld %ld %ld %ld\n",a[0],a[1],a[2],b[0],b[1],b[2]);}fclose(F);}}
  }
  printf("(%ld,%ld] K=%d M=%d 3n1+4=%d S3=%ld n=%d..%d step %d checked %d bad %d worst %.5f at n=%d\n",(long)lo,(long)R,K,M,3*n1+4,(long)S3,n0,n1,step,cntn,bad,worst,wn);
}
