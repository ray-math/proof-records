// Sharper pi(x) bounds from Axler 2017 theta estimate:
// |theta(t)-t| <= 0.15 t/log^3 t for t>=x0=19035709163 (upper for t>1).
// pi(x)-pi(x0)=theta(x)/logx-theta(x0)/logx0+int_{x0}^x theta(t)/(t log^2 t)dt
#include <bits/stdc++.h>
using namespace std;
// Lehmer pi for x<=~2e10
struct Lehmer{
  int N; vector<int> primes, pi_small;
  Lehmer(int n=5000000):N(n){
    vector<char> is(N+1,1); pi_small.assign(N+1,0);
    for(int i=2;i<=N;i++){ if(is[i]){primes.push_back(i); if((long long)i*i<=N) for(long long j=1LL*i*i;j<=N;j+=i) is[j]=0;} pi_small[i]=pi_small[i-1]+(is[i]?1:0);}    
  }
  long long phi(long long x,int s){
    if(s==0) return x;
    if(primes[s-1]>=x) return 1;
    if(x<=N && s>=pi_small[(int)sqrtl((long double)x)]) return pi_small[x]-s+1;
    return phi(x,s-1)-phi(x/primes[s-1],s-1);
  }
  long long pi(long long x){
    if(x<N) return pi_small[x];
    long long a=pi(pow((long double)x,0.25L));
    long long b=pi(sqrtl((long double)x));
    long long c=pi(cbrtl((long double)x));
    long long sum=phi(x,a)+(b+a-2)*(b-a+1)/2;
    for(long long i=a;i<b;i++){ long long w=x/primes[i]; sum-=pi(w); if(i<c){ long long lim=pi(sqrtl((long double)w)); for(long long j=i;j<lim;j++) sum-=pi(w/primes[j])-j; } }
    return sum;
  }
};
int main(){
  const long double x0=19035709163.0L;
  const long double L0=logl(x0);
  Lehmer leh;
  long long pi_x0=leh.pi(19035709163LL);
  printf("pi(x0)=%lld logx0=%.10Lf\n",pi_x0,L0);
  long double delta=0.15L*x0/(L0*L0*L0);
  long double C_low=pi_x0-(x0+delta)/L0;
  long double C_high=pi_x0-(x0-delta)/L0;
  ifstream in("/home/hatch/workspace/proactivity/a067787/survivors2.txt");
  string line; long long total=0, excluded=0, exact=0, hits=0;
  vector<string> remain;
  while(getline(in,line)){
    // SURVIVOR n=.. phi=.. sigma=..
    string ns,ps,ss;
    stringstream ss2(line); string tok;
    while(ss2>>tok){ if(tok.rfind("n=",0)==0) ns=tok.substr(2); else if(tok.rfind("phi=",0)==0) ps=tok.substr(4); else if(tok.rfind("sigma=",0)==0) ss=tok.substr(6); }
    total++;
    long double x=strtold(ss.c_str(),nullptr);
    long double phi=strtold(ps.c_str(),nullptr);
    if(x<=x0){
      long long piv=leh.pi(stoll(ss));
      exact++;
      if(to_string(piv)==ps){ hits++; printf("HIT %s\n",line.c_str()); }
      excluded++;
      continue;
    }
    long double L=logl(x);
    auto eps=[&](long double u)->long double{
      if(u<24) return 9.52229e-6L; if(u<25) return 5.77556e-6L; if(u<30) return 3.50306e-6L;
      if(u<35) return 2.87549e-7L; if(u<40) return 2.36034e-8L; if(u<45) return 1.93378e-8L;
      if(u<50) return 1.09073e-8L; return 1.11990e-9L; };
    // Simpson on subintervals split at eps discontinuities
    vector<long double> pts={L0,24.0L,25.0L,30.0L,35.0L,40.0L,45.0L,50.0L,L};
    long double I_main=0,I_err=0,I_eps=0,I_sqrt=0;
    for(size_t seg=0;seg+1<pts.size();seg++){
      long double a=max(pts[seg],L0), b=min(pts[seg+1],L);
      if(b<=a) continue;
      int N=4000; long double h=(b-a)/N;
      long double sm=0,se=0,sep=0,ssq=0;
      for(int i=0;i<=N;i++){
        long double u=a+h*i;
        long double w=(i==0||i==N)?1:(i%2?4:2);
        long double e=expl(u);
        sm+=w*e/(u*u);
        se+=w*e*0.15L/powl(u,5);
        sep+=w*eps((a+b)/2)*e/(u*u);
        ssq+=w*expl(u/2)/(u*u);
      }
      I_main+=sm*h/3; I_err+=se*h/3; I_eps+=sep*h/3; I_sqrt+=ssq*h/3;
    }
    // theta(t)-t in [-eps*t-(1+1.47e-7)sqrt(t)-1.78 t^(1/3), eps*t-0.9999 sqrt(t)]
    // integral of sqrt/cbrt terms: coeff 1.04 covers (1+1.47e-7)+1.78*exp(-u/6), u>=23.67
    long double lo=C_low + x/L - (eps(L)*x+(1.0L+1.47e-7L)*sqrtl(x)+1.78L*cbrtl(x))/L + I_main - I_eps - 1.04L*I_sqrt;
    long double hi=C_high + x/L + (eps(L)*x-0.9999L*sqrtl(x))/L + I_main + I_eps - 0.9999L*I_sqrt;
    long double lo2=C_low + x/L - 0.15L*x/powl(L,4) + I_main - I_err;
    long double hi2=C_high + x/L + 0.15L*x/powl(L,4) + I_main + I_err;
    lo=max(lo,lo2); hi=min(hi,hi2);
    lo-=10000+lo*1e-11L; hi+=10000+hi*1e-11L;
    if(phi<=lo || phi>=hi) excluded++;
    else remain.push_back(line+" lo="+to_string((double)lo)+" hi="+to_string((double)hi));
  }
  printf("total=%lld excluded=%lld exact_small=%lld hits=%lld remain=%zu\n",total,excluded,exact,hits,remain.size());
  ofstream rout("/home/hatch/workspace/proactivity/a067787/remain.txt");
  for(auto&r:remain){ printf("REMAIN %s\n",r.c_str()); rout<<r.substr(0,r.find(" lo="))<<"\n"; }
  return 0;
}
