// Exact pi(sigma) for remaining candidates via Lehmer (validated on known values).
#include <bits/stdc++.h>
using namespace std;
struct Lehmer{
 int N; vector<int> primes,pi_small; int f[30030][7];
 Lehmer(int n=50000000):N(n){
  vector<char> is(N+1,1); pi_small.assign(N+1,0);
  for(int i=2;i<=N;i++){ if(is[i]){primes.push_back(i); if((long long)i*i<=N) for(long long j=1LL*i*i;j<=N;j+=i)is[j]=0;} pi_small[i]=pi_small[i-1]+(is[i]?1:0); }
  int small[]={2,3,5,7,11,13};
  for(int s=0;s<=6;s++)f[0][s]=0;
  for(int i=1;i<30030;i++){ f[i][0]=i; for(int s=1;s<=6;s++){ bool ok=true; for(int k=0;k<s;k++) if(i%small[k]==0){ok=false;break;} f[i][s]=f[i-1][s]+(ok?1:0); } }
 }
 long long phi(long long x,int s) const {
  if(s<=6) return (x/30030)*(long long)f[30029][s]+f[x%30030][s];
  if(primes[s-1]>=x) return 1;
  if(x<=N && s>=pi_small[(int)sqrtl((long double)x)]) return pi_small[x]-s+1;
  return phi(x,s-1)-phi(x/primes[s-1],s-1);
 }
 long long pi(long long x) const {
  if(x<N)return pi_small[x];
  auto iroot=[&](int k)->long long{ long long r=pow((long double)x,1.0L/k); auto pw=[&](long long v){ __int128 p=1; for(int i=0;i<k;i++){p*=v; if(p>x)return p;} return p; }; while(pw(r+1)<=x)r++; while(pw(r)>x)r--; return r; };
  long long a=pi(iroot(4)),b=pi(iroot(2)),c=pi(iroot(3));
  long long sum=phi(x,a)+(b+a-2)*(b-a+1)/2;
  for(long long i=a;i<b;i++){ long long w=x/primes[i]; sum-=pi(w);
    if(i<c){ long long lim=pi((long long)sqrtl((long double)w)); for(long long j=i;j<lim;j++) sum-=pi(w/primes[j])-j; } }
  return sum;
 }
};
int main(){
 Lehmer leh;
 // validation against known pi values
 vector<pair<long long,long long>> known={{1000000000LL,50847534LL},{19035709163LL,841508302LL},{100000000000LL,4118054813LL},{1000000000000LL,37607912018LL},{100000000000000LL,3204941750802LL}};
 for(auto&kv:known){ long long v=leh.pi(kv.first); printf("check pi(%lld)=%lld expected %lld %s\n",kv.first,v,kv.second,v==kv.second?"OK":"FAIL"); if(v!=kv.second)return 1; }
 ifstream in("/home/hatch/workspace/proactivity/a067787/remain.txt");
 struct Cand{string n,phi,sig;};
 vector<Cand> cs; string line;
 while(getline(in,line)){ stringstream ss(line); string tok; Cand c;
   while(ss>>tok){ if(tok.rfind("n=",0)==0)c.n=tok.substr(2); else if(tok.rfind("phi=",0)==0)c.phi=tok.substr(4); else if(tok.rfind("sigma=",0)==0)c.sig=tok.substr(6); }
   cs.push_back(c); }
 sort(cs.begin(),cs.end(),[](const Cand&a,const Cand&b){return stoll(a.sig)>stoll(b.sig);});
 printf("candidates=%zu\n",cs.size()); fflush(stdout);
 vector<string> out(cs.size()); long long hits=0;
 auto T0=chrono::steady_clock::now();
 #pragma omp parallel for schedule(dynamic,1) reduction(+:hits)
 for(size_t i=0;i<cs.size();i++){
   long long sig=stoll(cs[i].sig);
   #pragma omp critical
   { printf("start %zu sigma=%lld\n",i+1,sig); fflush(stdout); }
   long long piv=leh.pi(sig);
   bool hit=(to_string(piv)==cs[i].phi);
   if(hit)hits++;
   char buf[512]; snprintf(buf,sizeof buf,"n=%s phi=%s sigma=%s pi_sigma=%lld hit=%d",cs[i].n.c_str(),cs[i].phi.c_str(),cs[i].sig.c_str(),piv,hit?1:0);
   out[i]=buf;
   #pragma omp critical
   { printf("[%zu/%zu] %s elapsed=%.0fs\n",i+1,cs.size(),buf,chrono::duration<double>(chrono::steady_clock::now()-T0).count()); fflush(stdout); }
 }
 ofstream fout("/home/hatch/workspace/proactivity/a067787/exact_results.txt");
 for(auto&s:out)fout<<s<<"\n";
 printf("done candidates=%zu hits=%lld time=%.1fs\n",cs.size(),hits,chrono::duration<double>(chrono::steady_clock::now()-T0).count());
 return 0;
}
