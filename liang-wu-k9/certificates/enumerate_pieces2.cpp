#include <bits/stdc++.h>
using namespace std; using u64=uint64_t;
struct Graph{int n=0,m=0;vector<vector<int>>adj;vector<u64>closed,p9;};
Graph build(const string&core,int q,const vector<int>&leaf){
 Graph g;g.adj.assign(q,{});
 auto add=[&](int a,int b){g.adj[a].push_back(b);g.adj[b].push_back(a);g.m++;};
 if(core=="cycle")for(int i=0;i<q;i++)add(i,(i+1)%q); else for(int i=0;i+1<q;i++)add(i,i+1);
 int n=q;for(int i=0;i<q;i++)for(int t=0;t<leaf[i];t++){g.adj.push_back({i});g.adj[i].push_back(n);g.m++;n++;}
 g.n=n;g.closed.assign(n,0);for(int v=0;v<n;v++){g.closed[v]|=1ULL<<v;for(int u:g.adj[v])g.closed[v]|=1ULL<<u;}
 unordered_set<u64>seen;vector<int>path;u64 mask=0;
 function<void(int)>dfs=[&](int v){if((int)path.size()==9){if(seen.insert(mask).second)g.p9.push_back(mask);return;}for(int u:g.adj[v])if(!(mask>>u&1ULL)){path.push_back(u);mask|=1ULL<<u;dfs(u);path.pop_back();mask&=~(1ULL<<u);}};
 for(int v=0;v<n;v++){path={v};mask=1ULL<<v;dfs(v);}
 return g;
}
bool valid_piece(const Graph&g){for(int v=0;v<g.n;v++){if(g.adj[v].size()>3)return false;if(g.adj[v].size()==3){int eint=0;auto&nb=g.adj[v];for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(int u:g.adj[nb[i]])if(u==nb[j])eint++;int sum=0;for(int u:nb)sum+=g.adj[u].size();if(sum-eint>=6)return false;}}return true;}
bool isolating(const Graph&g,u64 cov){for(u64 p:g.p9)if(!(p&cov))return false;return true;}
// covs for exact k, empty if none
vector<u64> covs_k(const Graph&g,int k){vector<u64>res;function<void(int,int,u64)>rec=[&](int pos,int start,u64 cov){if(pos==k){if(isolating(g,cov))res.push_back(cov);return;}for(int v=start;v<g.n;v++)rec(pos+1,v+1,cov|g.closed[v]);};rec(0,0,0);return res;}
int main(){
 struct Rec{int s,m,i,q,leaves,dcap;string core;vector<int>leaf;bool pf,sf;};
 vector<Rec>recs;
 auto process=[&](const string&core,int q,const vector<int>&leaf){
  int leaves=accumulate(leaf.begin(),leaf.end(),0);
  int m=(core=="cycle"?q:q-1)+leaves; if(m>27)return;
  Graph g=build(core,q,leaf); if(!valid_piece(g))return;
  int kmin=max(0,(2*m-12+12)/13); // ceil((2m-12)/13) approx; check k from max(0,kmin-1)
  int i=-1;vector<u64>covs;
  for(int k=max(0,kmin-1);k<=5;k++){covs=covs_k(g,k);if(!covs.empty()){i=k;break;}}
  if(i<0)return;
  int s=2*m-13*i+((core=="cycle"&&q==12&&leaves==0)?2:0);
  if(s>12)return;
  bool pf=false,sf=false;vector<int>pts;for(int v=0;v<g.n;v++)if(g.adj[v].size()<=2)pts.push_back(v);
  for(int x:pts){bool ok=0;for(u64 c:covs)ok|=c>>x&1ULL;if(!ok)sf=true;}
  for(int x:pts)for(int y:pts)if(x<y){bool ok=0;for(u64 c:covs)ok|=(c>>x&1ULL)&&(c>>y&1ULL);if(!ok)pf=true;}
  int dcap=0;for(int v=0;v<g.n;v++)dcap+=max(0,3-(int)g.adj[v].size());
  recs.push_back({s,m,i,q,leaves,dcap,core,leaf,pf,sf});
 };
 // cycle canonical dihedral
 for(int q=3;q<=28;q++){
  vector<int>leaf(q,0);
  function<void(int)>rec=[&](int pos){
   if(pos==q){if(leaf[0]&&leaf[q-1])return;
     // canonical: leaf string minimal among rotations/reflections
     string str;for(int c:leaf)str.push_back('0'+c);
     string best=str;
     for(int rev=0;rev<2;rev++){string t=str;if(rev)reverse(t.begin(),t.end());for(int r=0;r<q;r++){string rot=t.substr(r)+t.substr(0,r);best=min(best,rot);}}
     if(str!=best)return;
     process("cycle",q,leaf);return;}
   leaf[pos]=0;rec(pos+1);
   if(pos==0||!leaf[pos-1]){leaf[pos]=1;rec(pos+1);leaf[pos]=0;}
  };rec(0);cerr<<"cycle "<<q<<" "<<recs.size()<<"\n";
 }
 // path: internal leaves independent; endpoint counts 0..2 (q=1:0..3); canonical reflection
 for(int q=1;q<=28;q++){
  vector<int>leaf(q,0);
  function<void(int)>rec=[&](int pos){
   if(pos==q){
     vector<int>rev=leaf;reverse(rev.begin(),rev.end());if(leaf>rev)return;
     process("path",q,leaf);return;}
   if(q==1){for(int c=0;c<=3;c++){leaf[pos]=c;rec(pos+1);}leaf[pos]=0;return;}
   if(pos==0||pos==q-1){for(int c=0;c<=2;c++){leaf[pos]=c;rec(pos+1);}leaf[pos]=0;return;}
   leaf[pos]=0;rec(pos+1);
   if(!leaf[pos-1]){leaf[pos]=1;rec(pos+1);leaf[pos]=0;}
  };rec(0);cerr<<"path "<<q<<" "<<recs.size()<<"\n";
 }
 map<int,vector<Rec>>by;for(auto&r:recs)by[r.s].push_back(r);
 for(auto&[s,lst]:by){
  set<pair<int,int>>mi;int maxm=0,maxd=0,pf=0,sf=0;
  for(auto&r:lst){mi.insert({r.m,r.i});maxm=max(maxm,r.m);maxd=max(maxd,r.dcap);pf+=r.pf;sf+=r.sf;}
  cout<<"s'="<<s<<" configs(canonical)="<<lst.size()<<" (m,i)=";for(auto&p:mi)cout<<"("<<p.first<<","<<p.second<<")";
  cout<<" max_m="<<maxm<<" max_dcap="<<maxd<<" pairfail="<<pf<<" singlefail="<<sf<<"\n";
  set<tuple<int,int,string,int,int>>seen;
  sort(lst.begin(),lst.end(),[](auto&a,auto&b){return tie(a.m,a.core,a.q,a.leaves)<tie(b.m,b.core,b.q,b.leaves);});
  for(auto&r:lst){auto key=make_tuple(r.m,r.i,r.core,r.q,r.leaves);if(seen.insert(key).second){cout<<"  ex m="<<r.m<<" i="<<r.i<<" "<<r.core<<" q="<<r.q<<" leaves="<<r.leaves<<" pos=";for(int c:r.leaf)cout<<c;cout<<" pairfail="<<r.pf<<" singlefail="<<r.sf<<" dcap="<<r.dcap<<"\n";}}
 }
}
