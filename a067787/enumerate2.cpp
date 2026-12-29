// A067787 completeness enumeration, revised.
// n=m*t, m 83-smooth, t prime factors >83.
// sigma>=60184 => Dusart: log sigma-1.1 <= A*s <= log sigma-1, A=prod p/(p-1), s=sigma(n)/n.
// omega(t)<=18 (proved in report via Mertens/theta bounds), Ats<=Ahat(omega),
// log t>=Slog(omega). DFS prune: max_omega C*Ahat(omega)-Slog(omega) <= logs-1.1,
// C=upper bound for A_m*s_m from partial state. Leaves give log t<=10.907, so t<=100000 generated.
#include <bits/stdc++.h>
using namespace std;
using u128=__uint128_t;
string toString(u128 x){ if(x==0)return "0"; string s; while(x){s.push_back('0'+int(x%10));x/=10;} reverse(s.begin(),s.end()); return s; }
vector<int> ps; vector<double> sufM,Ahat,Slog;
struct Leaf{u128 m,phi,sig; double As,logs;};
vector<Leaf> leaves; long long nodes=0;
const double EPS=1e-9;
unsigned char exps[32];
double G(double C){ double best=C; for(int om=1;om<=18;om++) best=max(best,C*Ahat[om]-Slog[om]); return best; }
void dfs(int i,double logn,double A,double s){
  nodes++;
  double logs=logn+log(s);
  double M=sufM[i];
  if(G(A*s*M*M) <= logs-1.1-EPS) return;
  if(i==(int)ps.size()){
    u128 m=1,phi=1,sig=1;
    for(size_t j=0;j<ps.size();j++) if(exps[j]){ u128 pp=1; for(int e=0;e<exps[j];e++)pp*=ps[j]; m*=pp; phi*=pp-pp/ps[j]; sig*=(pp*ps[j]-1)/(ps[j]-1); }
    leaves.push_back({m,phi,sig,A*s,logs}); return;
  }
  int p=ps[i]; exps[i]=0; dfs(i+1,logn,A,s);
  double A2=A*(double)p/(p-1); double pinv=1.0/p,pw=pinv; double Mn=sufM[i+1]; double logp=log((double)p);
  for(int e=1;;e++){
    double logn2=logn+e*logp;
    double sfac=(1.0-pw*pinv)/(1.0-pinv);
    double C2=A2*s*sfac*Mn*Mn;
    double logs2min=logn2+log(s*sfac);
    if(G(C2) <= logs2min-1.1-EPS){
      double Cmax=A2*s*(1.0/(1.0-pinv))*Mn*Mn;
      if(G(Cmax) <= logn2+log(s)-1.1-EPS) break;
    }else{ exps[i]=(unsigned char)e; dfs(i+1,logn2,A2,s*sfac); }
    pw*=pinv; if(e>300)break;
  }
  exps[i]=0;
}
long double pi_upper(long double x){ long double L=logl(x),inv=1.0L/L;
  return x*inv*(1+inv+2*inv*inv+6.35L*powl(inv,3)+24.35L*powl(inv,4)+121.75L*powl(inv,5)+730.5L*powl(inv,6)+6801.4L*powl(inv,7)); }
long double pi_lower(long double x){ long double L=logl(x),inv=1.0L/L;
  return x*inv*(1+inv+2*inv*inv+5.65L*powl(inv,3)+23.65L*powl(inv,4)+118.25L*powl(inv,5)+709.5L*powl(inv,6)+4966.5L*powl(inv,7)); }
struct Lehmer{
  int N; vector<int> primes,pi_small;
  Lehmer(int n=5000000):N(n){
    vector<char> is(N+1,1); pi_small.assign(N+1,0);
    for(int i=2;i<=N;i++){ if(is[i]){primes.push_back(i); if((long long)i*i<=N) for(long long j=1LL*i*i;j<=N;j+=i)is[j]=0;} pi_small[i]=pi_small[i-1]+(is[i]?1:0); }
  }
  long long phi(long long x,int s){
    if(s==0)return x;
    if(primes[s-1]>=x)return 1;
    if(x<=N && s>=pi_small[(int)sqrtl((long double)x)]) return pi_small[x]-s+1;
    return phi(x,s-1)-phi(x/primes[s-1],s-1);
  }
  long long pi(long long x){
    if(x<N)return pi_small[x];
    long long a=pi(pow((long double)x,0.25L)),b=pi(sqrtl((long double)x)),c=pi(cbrtl((long double)x));
    long long sum=phi(x,a)+(b+a-2)*(b-a+1)/2;
    for(long long i=a;i<b;i++){ long long w=x/primes[i]; sum-=pi(w);
      if(i<c){ long long lim=pi(sqrtl((long double)w)); for(long long j=i;j<lim;j++) sum-=pi(w/primes[j])-j; } }
    return sum;
  }
};
struct TVal{ long long t,phi,sig; double logt,Ats,logs_t; };
vector<TVal> ts; vector<int> bigprimes; const long long TMAX=100000;
void gen_t(size_t start,long long t,long long phi,long long sig,double Ats,double logs_t){
  ts.push_back({t,phi,sig,log((double)t),Ats,logs_t});
  for(size_t i=start;i<bigprimes.size();i++){
    long long p=bigprimes[i];
    if(t>TMAX/p)break;
    long long pp=p;
    for(int e=1;;e++){
      if(t>TMAX/pp)break;
      long long t2=t*pp;
      long long phi2=phi*(pp-pp/p);
      long long sig2=sig*((pp*p-1)/(p-1));
      double sfac=(double)((pp*p-1)/(p-1))/(double)pp;
      double Ats2=Ats*((double)p/(p-1))*sfac;
      gen_t(i+1,t2,phi2,sig2,Ats2,logs_t+log(sfac));
      if(pp>TMAX/p)break; pp*=p;
    }
  }
}
int main(){
  auto T0=chrono::steady_clock::now();
  int P=83; vector<bool> sieve(P+1,true);
  for(int i=2;i<=P;i++) if(sieve[i]){ps.push_back(i); for(int j=i*i;j<=P;j+=i)sieve[j]=false;}
  sufM.assign(ps.size()+1,1.0);
  for(int i=(int)ps.size()-1;i>=0;i--) sufM[i]=sufM[i+1]*(double)ps[i]/(ps[i]-1);
  vector<int> q; {int N=1000; vector<bool> sv(N+1,true); for(int i=2;i<=N;i++) if(sv[i]){ if(i>83)q.push_back(i); if(i*i<=N) for(int j=i*i;j<=N;j+=i)sv[j]=false; }}
  Ahat.assign(19,1); Slog.assign(19,0);
  for(int i=1;i<=18;i++){Ahat[i]=Ahat[i-1]*pow((double)q[i-1]/(q[i-1]-1),2); Slog[i]=Slog[i-1]+log((double)q[i-1]);}
  dfs(0,0,1,1);
  double Dmax=-1e9,maxlogt=0; int argom=0;
  for(auto&lf:leaves){ double D=lf.As-lf.logs; Dmax=max(Dmax,D);
    for(int om=0;om<=18;om++){ double rhs=D+lf.As*(Ahat[om]-1)+1.1; if(Slog[om]<=rhs&&rhs>maxlogt){maxlogt=rhs;argom=om;} } }
  printf("DFS nodes=%lld leaves=%zu Dmax=%.6f maxlogt=%.6f omega=%d time=%.1fs\n",nodes,leaves.size(),Dmax,maxlogt,argom,chrono::duration<double>(chrono::steady_clock::now()-T0).count()); fflush(stdout);
  // t list: all t<=TMAX with prime factors >83, recursive generation
  {int N=TMAX; vector<char> comp(N+1,0); for(long long i=2;i*i<=N;i++) if(!comp[i]) for(long long j=i*i;j<=N;j+=i)comp[j]=1;
   for(int i=89;i<=N;i++) if(!comp[i])bigprimes.push_back(i);}
  gen_t(0,1,1,1,1,0);
  sort(ts.begin(),ts.end(),[](const TVal&a,const TVal&b){return a.logt<b.logt;});
  printf("t list=%zu\n",ts.size()); fflush(stdout);
  vector<double> tlogs; for(auto&t:ts)tlogs.push_back(t.logt);
  Lehmer lehmer;
  // Lehmer self-test
  printf("lehmer pi(1e9)=%lld pi(19035709163)=%lld\n",lehmer.pi(1000000000LL),lehmer.pi(19035709163LL));
  long long checked=0,survivors=0,exact_hits=0;
  vector<tuple<string,string,string>> surv;
  for(auto&lf:leaves){
    double D=lf.As-lf.logs;
    double hi=-1e100; int ommax=0;
    for(int om=0;om<=18;om++){ double rhs=D+lf.As*(Ahat[om]-1)+1.1; if(Slog[om]<=rhs){hi=max(hi,rhs);ommax=max(ommax,om);} }
    if(hi<0)continue;
    double lo=D+1.0-log(Ahat[ommax]);
    auto it1=lower_bound(tlogs.begin(),tlogs.end(),lo-1e-7);
    auto it2=upper_bound(tlogs.begin(),tlogs.end(),hi+1e-7);
    for(auto it=it1;it!=it2;++it){
      const TVal&tv=ts[it-tlogs.begin()];
      double As=lf.As*tv.Ats;
      double logs=lf.logs+tv.logt+tv.logs_t;
      if(!(As>=logs-1.1-1e-7 && As<=logs-1.0+1e-7))continue;
      u128 n=lf.m*(u128)tv.t, phi=lf.phi*(u128)tv.phi, sig=lf.sig*(u128)tv.sig;
      if(sig<60184)continue;
      checked++;
      bool excluded=false;
      if(sig>=1332450001ULL){
        long double sigd=(long double)sig,phid=(long double)phi;
        if(phid<=pi_lower(sigd)*(1.0L-1e-12L)||phid>=pi_upper(sigd)*(1.0L+1e-12L))excluded=true;
      }else{
        long long piv=lehmer.pi((long long)sig);
        if((u128)piv==phi){exact_hits++;printf("HIT n=%s phi=%s sigma=%s\n",toString(n).c_str(),toString(phi).c_str(),toString(sig).c_str());}
        excluded=true;
      }
      if(!excluded){survivors++;surv.emplace_back(toString(n),toString(phi),toString(sig));}
    }
  }
  printf("checked=%lld survivors=%lld exact_hits_small=%lld time=%.1fs\n",checked,survivors,exact_hits,chrono::duration<double>(chrono::steady_clock::now()-T0).count());
  ofstream out("/home/hatch/workspace/proactivity/a067787/survivors2.txt");
  for(auto&s:surv) out<<"SURVIVOR n="<<get<0>(s)<<" phi="<<get<1>(s)<<" sigma="<<get<2>(s)<<"\n";
  int SN=200000;
  vector<int> phi_s(SN+1),sig_s(SN+1),pi_s(1000000,0);
  for(int i=0;i<=SN;i++){phi_s[i]=i;sig_s[i]=0;}
  for(int i=2;i<=SN;i++) if(phi_s[i]==i) for(int j=i;j<=SN;j+=i)phi_s[j]-=phi_s[j]/i;
  phi_s[1]=1;
  for(int d=1;d<=SN;d++) for(int j=d;j<=SN;j+=d)sig_s[j]+=d;
  vector<bool> comp(pi_s.size(),false);
  for(size_t i=2;i*i<pi_s.size();i++) if(!comp[i]) for(size_t j=i*i;j<pi_s.size();j+=i)comp[j]=true;
  for(size_t i=2;i<pi_s.size();i++) pi_s[i]=pi_s[i-1]+(!comp[i]?1:0);
  printf("direct hits n<=%d:",SN);
  for(int n=1;n<=SN;n++){int sg=sig_s[n]; if(sg<(int)pi_s.size()&&pi_s[sg]==phi_s[n])printf(" %d",n);}
  printf("\n");
  return 0;
}
