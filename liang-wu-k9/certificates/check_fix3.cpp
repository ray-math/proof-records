// Finite certificates for 019 k=9 fix3 (audit2 A-list / interface gaps).
// Exact iota<=k decision: branch on N[P9] (any isolating set meets it),
// split components and distribute budget. No packing lower bound used.
#include <bits/stdc++.h>
using namespace std;
using u64 = unsigned long long;

struct Solver {
    int n;
    vector<u64> adj, closed;
    unordered_map<u64,char> memo;
    Solver(int n_, vector<pair<int,int>> edges): n(n_), adj(n_,0), closed(n_,0) {
        for (auto [a,b]: edges) { adj[a] |= 1ULL<<b; adj[b] |= 1ULL<<a; }
        for (int i=0;i<n;i++) closed[i] = adj[i] | (1ULL<<i);
    }
    vector<u64> components(u64 mask) {
        vector<u64> comps;
        while (mask) {
            int s = __builtin_ctzll(mask);
            u64 comp = 0, stack = 1ULL<<s, seen = 1ULL<<s;
            while (stack) {
                int v = __builtin_ctzll(stack); stack &= stack-1;
                comp |= 1ULL<<v;
                u64 nb = adj[v] & mask & ~seen;
                seen |= nb; stack |= nb;
            }
            comps.push_back(comp); mask &= ~comp;
        }
        return comps;
    }
    bool find_p9(u64 mask, vector<int>& path) {
        path.clear();
        function<bool(int,u64)> dfs = [&](int v, u64 used)->bool{
            path.push_back(v);
            if ((int)path.size()==9) return true;
            u64 nb = adj[v] & mask & ~used;
            while (nb) { int w=__builtin_ctzll(nb); nb&=nb-1;
                if (dfs(w, used|(1ULL<<w))) return true; }
            path.pop_back(); return false;
        };
        u64 m = mask;
        while (m) { int s=__builtin_ctzll(m); m&=m-1;
            if (dfs(s,1ULL<<s)) return true; }
        return false;
    }
    bool dist(const vector<u64>& comps, size_t i, int k) {
        if (i==comps.size()) return true;
        for (int b=0;b<=k;b++) if (le(comps[i],b) && dist(comps,i+1,k-b)) return true;
        return false;
    }
    bool le(u64 mask, int k) {
        if (k<0) return false;
        if (!mask) return true;
        u64 key = mask*8 + (u64)(k+1);
        auto it = memo.find(key); if (it!=memo.end()) return it->second;
        bool res;
        auto comps = components(mask);
        if (comps.size()>1) {
            sort(comps.begin(), comps.end(),
                 [](u64 a,u64 b){return __builtin_popcountll(a)>__builtin_popcountll(b);});
            res = dist(comps,0,k);
        } else {
            vector<int> p;
            if (!find_p9(mask,p)) res = true;
            else if (k==0) res = false;
            else {
                u64 cand = 0;
                for (int v:p) cand |= closed[v];
                cand &= mask;
                // middle of path first (heuristic only)
                vector<int> order = {p[4],p[3],p[5],p[2],p[6],p[1],p[7],p[0],p[8]};
                vector<char> seen(n,0); res = false;
                for (int v:order) if ((cand>>v&1ULL) && !seen[v]) {
                    seen[v]=1;
                    if (le(mask & ~closed[v], k-1)) { res=true; break; }
                }
                if (!res) { u64 c=cand; while(c){int v=__builtin_ctzll(c);c&=c-1;
                    if(!seen[v] && le(mask & ~closed[v], k-1)){res=true;break;}} }
            }
        }
        memo[key]=res; return res;
    }
    bool le_full(int k){ return le(n==64?~0ULL:((1ULL<<n)-1), k); }
};

static long long total_cases=0, total_fail=0;
void report(const string& name, long long cases, long long fails){
    cout<<name<<" cases="<<cases<<" fails="<<fails<<"\n"<<flush;
    total_cases+=cases; total_fail+=fails;
}
bool check(int n, vector<pair<int,int>> e, int k){
    Solver s(n,e); return s.le_full(k);
}

// ---------- exceptional H ----------
vector<pair<int,int>> exceptional_H(){
    vector<pair<int,int>> e;
    for(int i=0;i<8;i++) e.emplace_back(i,i+1);              // P9 0..8
    for(int i=0;i<12;i++) e.emplace_back(9+i,9+(i+1)%12);   // C12 9..20
    e.emplace_back(9,21);                                    // leaf 21
    e.emplace_back(22,23); e.emplace_back(22,24); e.emplace_back(22,25); // w=22
    e.emplace_back(23,0); e.emplace_back(24,8); e.emplace_back(25,21);
    return e; // 26 vertices, 27 edges
}

int main(){
    // selftest: C12 iota=2, P20 iota=2, C23 iota=3
    {
        vector<pair<int,int>> c12,c23,p20;
        for(int i=0;i<12;i++)c12.emplace_back(i,(i+1)%12);
        for(int i=0;i<23;i++)c23.emplace_back(i,(i+1)%23);
        for(int i=0;i<19;i++)p20.emplace_back(i,i+1);
        bool ok = check(12,c12,2)&&!check(12,c12,1)&&check(20,p20,2)&&!check(20,p20,1)
               && check(23,c23,3)&&!check(23,c23,2);
        cout<<"selftest "<<(ok?"OK":"FAIL")<<"\n";
        if(!ok) return 1;
    }
    auto H = exceptional_H();
    vector<int> degH(26,0);
    for(auto [a,b]:H){degH[a]++;degH[b]++;}
    vector<int> elig;
    for(int i=0;i<26;i++) if(degH[i]<=2) elig.push_back(i);
    cout<<"exceptional H vertices=26 edges="<<H.size()<<" eligible="<<elig.size()
        <<" iota_le4="<<check(26,H,4)<<" iota_le3="<<check(26,H,3)<<"\n";

    // --- audit-model exceptional zero-stub: distinct zero leaves ---
    // B: H-attachment subsets size k=1..3 (distinct, capacity1), rest zero leaves
    {
        long long cases=0,fails=0;
        for(int k=1;k<=3;k++){
            vector<int> idx(k); iota(idx.begin(),idx.end(),0);
            function<void(int,int)> gen=[&](int pos,int start){
                if(pos==k){
                    auto e=H; int nv=26;
                    e.emplace_back(nv,nv+1);e.emplace_back(nv,nv+2);e.emplace_back(nv,nv+3);
                    for(int i=0;i<3;i++){
                        if(i<k) e.emplace_back(nv+1+i, elig[idx[i]]);
                        else { e.emplace_back(nv+1+i, nv+4+(i-k)); }
                    }
                    int n=nv+4+(3-k);
                    cases++; if(!check(n,e,4)) fails++;
                    return;
                }
                for(int s=start;s<(int)elig.size();s++){idx[pos]=s;gen(pos+1,s+1);}
            };
            gen(0,0);
        }
        report("exceptional B audit-model (distinct zero leaves)",cases,fails);
    }
    // T1-T3 audit-model: ordered distinct H pairs + one-H-one-zero ordered
    for(int typ=1;typ<=3;typ++){
        long long cases=0,fails=0;
        auto build=[&](int x,int y){ // x,y: H vertex or -1 = zero leaf
            auto e=H; int nv=26; // v26 a27 b28 c29, zero leaves 30..
            e.emplace_back(26,27);e.emplace_back(26,28);e.emplace_back(26,29);
            e.emplace_back(27,28);
            int p1,p2;
            if(typ==1){p1=27;p2=28;} else if(typ==2){p1=27;p2=29;} else {p1=29;p2=29;}
            int n=30;
            e.emplace_back(p1, x>=0?x:n++);
            e.emplace_back(p2, y>=0?y:n++);
            return pair<int,vector<pair<int,int>>>(n,e);
        };
        for(int x:elig)for(int y:elig)if(x!=y){
            auto [n,e]=build(x,y); cases++; if(!check(n,e,4))fails++;
        }
        for(int x:elig){
            auto [n1,e1]=build(x,-1); cases++; if(!check(n1,e1,4))fails++;
            auto [n2,e2]=build(-1,x); cases++; if(!check(n2,e2,4))fails++;
        }
        report("exceptional T"+to_string(typ)+" audit-model",cases,fails);
    }
    // T4 audit-model: single H attachment (zero would disconnect)
    {
        long long cases=0,fails=0;
        for(int x:elig){
            auto e=H;
            e.insert(e.end(),{{26,27},{26,28},{26,29},{27,28},{28,29},{27,x}});
            cases++; if(!check(30,e,4))fails++;
        }
        report("exceptional T4 audit-model",cases,fails);
    }
    // --- superset: shared zero vertices, labeled ports, capacity respected ---
    // port = gadget neighbor vertex; assignment: H vertex or zero-group id.
    struct Gadget{ string name; vector<pair<int,int>> base; int nbase; vector<int> ports;
                   vector<int> port_maxdegH; }; // max degH of H attachment (-1: any<=2)
    vector<Gadget> gadgets;
    gadgets.push_back({"B",{{26,27},{26,28},{26,29}},30,{27,28,29},{2,2,2}});
    gadgets.push_back({"C",{{26,27},{26,28},{26,29},{29,30}},31,{28,29},{2,1}});
    gadgets.push_back({"T1",{{26,27},{26,28},{26,29},{27,28}},30,{27,28},{2,2}});
    gadgets.push_back({"T2",{{26,27},{26,28},{26,29},{27,28}},30,{27,29},{2,2}});
    gadgets.push_back({"T3",{{26,27},{26,28},{26,29},{27,28}},30,{29,29},{2,2}});
    gadgets.push_back({"T4",{{26,27},{26,28},{26,29},{27,28},{28,29}},30,{27},{2}});
    for(auto &g: gadgets){
        long long cases=0,fails=0;
        int P=g.ports.size();
        vector<int> assign(P,-2); // >=0 H vertex; <0 zero group -(id+1)
        function<void(int,int)> rec=[&](int i,int ngroups){
            if(i==P){
                int hcount=0; vector<int> cap=degH;
                for(int j=0;j<P;j++) if(assign[j]>=0){hcount++;cap[assign[j]]++;}
                if(hcount==0) return; // disconnected from H
                for(int v=0;v<26;v++) if(cap[v]>3) return;
                auto e=H; e.insert(e.end(),g.base.begin(),g.base.end());
                int n=g.nbase;
                vector<int> zvert(ngroups,-1);
                for(int j=0;j<P;j++){
                    if(assign[j]>=0) e.emplace_back(g.ports[j],assign[j]);
                    else { int id=-assign[j]-1;
                           if(zvert[id]<0) zvert[id]=n++;
                           e.emplace_back(g.ports[j],zvert[id]); }
                }
                cases++; if(!check(n,e,4)) fails++;
                return;
            }
            for(int x=0;x<26;x++) if(degH[x]<=g.port_maxdegH[i]){
                assign[i]=x; rec(i+1,ngroups);
            }
            for(int id=0;id<ngroups;id++){ assign[i]=-(id+1); rec(i+1,ngroups); }
            assign[i]=-(ngroups+1); rec(i+1,ngroups+1);
        };
        rec(0,0);
        report("exceptional "+g.name+" superset shared-zero",cases,fails);
    }

    // ---------- m=6 mod13, Delta=4 form: C12 + v + leaf + 3 neighbors ----------
    // attachment multisets size3 from C12 (superset: repeats allowed), iota<=2
    {
        long long cases=0,fails=0;
        for(int x=0;x<12;x++)for(int y=x;y<12;y++)for(int z=y;z<12;z++){
            vector<pair<int,int>> e;
            for(int i=0;i<12;i++)e.emplace_back(i,(i+1)%12);
            // v12 leaf13 a14 b15 c16
            e.insert(e.end(),{{12,13},{12,14},{12,15},{12,16},{14,x},{15,y},{16,z}});
            cases++; if(!check(17,e,2))fails++;
        }
        report("m6 Delta4 attachment multisets",cases,fails);
    }

    // ---------- m=6, s=1 standard + zero distributions (superset attachments) ----------
    auto tight_edges=[&](int kind,int off){ // kind0 C13, kind1 C12+ ; 13 vertices off..off+12
        vector<pair<int,int>> e;
        if(kind==0){ for(int i=0;i<13;i++)e.emplace_back(off+i,off+(i+1)%13); }
        else { for(int i=0;i<12;i++)e.emplace_back(off+i,off+(i+1)%12);
               e.emplace_back(off,off+12); }
        return e;
    };
    // B s=1: tight3 / tight2+zero / tight1+zero2, attachments any of 13 (superset)
    {
        long long cases=0,fails=0;
        for(int kind=0;kind<2;kind++){
            auto base=tight_edges(kind,0);
            // gadget v13 a14 b15 c16
            for(int x=0;x<13;x++)for(int y=0;y<13;y++)for(int z=0;z<13;z++){
                auto e=base; e.insert(e.end(),{{13,14},{13,15},{13,16},{14,x},{15,y},{16,z}});
                cases++; if(!check(17,e,2))fails++;
            }
            for(int x=0;x<13;x++)for(int y=0;y<13;y++){ // tight2+zero leaf17
                auto e=base; e.insert(e.end(),{{13,14},{13,15},{13,16},{14,x},{15,y},{16,17}});
                cases++; if(!check(18,e,2))fails++;
            }
            for(int x=0;x<13;x++){ // tight1+zero2 leaves17,18
                auto e=base; e.insert(e.end(),{{13,14},{13,15},{13,16},{14,x},{15,17},{16,18}});
                cases++; if(!check(19,e,2))fails++;
            }
        }
        report("m6 B s=1 standard+zero superset",cases,fails);
    }
    // C s=1: standard a-x,d-y any x,y (superset); zero: a-zero, d-y any y
    {
        long long cases=0,fails=0;
        for(int kind=0;kind<2;kind++){
            auto base=tight_edges(kind,0);
            for(int x=0;x<13;x++)for(int y=0;y<13;y++){
                auto e=base; // v13 l14 a15 d16 l'17
                e.insert(e.end(),{{13,14},{13,15},{13,16},{16,17},{15,x},{16,y}});
                cases++; if(!check(18,e,2))fails++;
            }
            for(int y=0;y<13;y++){ // a-zero leaf18
                auto e=base;
                e.insert(e.end(),{{13,14},{13,15},{13,16},{16,17},{15,18},{16,y}});
                cases++; if(!check(19,e,2))fails++;
            }
        }
        report("m6 C s=1 standard+zero superset",cases,fails);
    }
    // T s=1: standard + tight1+zero1
    {
        long long cases=0,fails=0;
        for(int typ=1;typ<=4;typ++)for(int kind=0;kind<2;kind++){
            auto base=tight_edges(kind,0);
            int p1,p2;
            if(typ==1){p1=14;p2=15;}else if(typ==2){p1=14;p2=16;}
            else if(typ==3){p1=16;p2=16;}else{p1=14;p2=-1;}
            auto mk=[&](int x,int y){ // y=-1 zero leaf (typ<4), x attachment
                auto e=base; // v13 a14 b15 c16
                e.insert(e.end(),{{13,14},{13,15},{13,16},{14,15}});
                if(typ==4)e.emplace_back(15,16);
                e.emplace_back(p1,x);
                int n=17;
                if(typ<4){ e.emplace_back(p2, y>=0?y:17); if(y<0)n=18; }
                return pair<int,vector<pair<int,int>>>(n,e);
            };
            for(int x=0;x<13;x++)for(int y=0;y<13;y++){
                auto [n,e]=mk(x,y); cases++; if(!check(n,e,2))fails++;
            }
            if(typ<4) for(int x=0;x<13;x++){
                auto [n,e]=mk(x,-1); cases++; if(!check(n,e,2))fails++;
                // swapped: first port zero, second tight (build manually)
                auto e2=base; e2.insert(e2.end(),{{13,14},{13,15},{13,16},{14,15}});
                e2.emplace_back(p1,17); e2.emplace_back(p2,x);
                cases++; if(!check(18,e2,2))fails++;
            }
        }
        report("m6 T s=1 standard+zero superset",cases,fails);
    }
    // B s=2 zero: tight1+tight1+zero1, iota<=4
    {
        long long cases=0,fails=0;
        for(int k1=0;k1<2;k1++)for(int k2=0;k2<2;k2++){
            auto e0=tight_edges(k1,0); auto e1=tight_edges(k2,13);
            for(int x=0;x<13;x++)for(int y=0;y<13;y++){
                auto e=e0; e.insert(e.end(),e1.begin(),e1.end());
                // gadget v26 a27 b28 c29 zero30
                e.insert(e.end(),{{26,27},{26,28},{26,29},{27,x},{28,13+y},{29,30}});
                cases++; if(!check(31,e,4))fails++;
            }
        }
        report("m6 B s=2 zero",cases,fails);
    }

    // ---------- m=6, h=1, s=1: deg3 center, C12 component (+zero) ----------
    // e=0: B=4 stubs to distinct C12 points, neighbor stub count<=2;
    //      or B=3 to C12 + 1 stub to zero vertex.
    // e=1: neighbor edge a-b, B=3 to distinct C12 points, caps a,b<=1 c<=2.
    {
        long long cases=0,fails=0;
        vector<pair<int,int>> pairs;
        for(int nb=0;nb<3;nb++)for(int x=0;x<12;x++)pairs.emplace_back(nb,x);
        int P=pairs.size();
        auto run_case=[&](int eint,int B,int zero_nb){
            vector<int> idx(B);
            function<void(int,int)> gen=[&](int pos,int start){
                if(pos==B){
                    int cnt[3]={0,0,0}; bool used[12]={0};
                    for(int i:idx){cnt[pairs[i].first]++;
                        if(used[pairs[i].second])return; used[pairs[i].second]=true;}
                    int cap[3]={2,2,2};
                    if(eint==1){cap[0]=1;cap[1]=1;}
                    for(int j=0;j<3;j++) if(cnt[j]>cap[j]) return;
                    vector<pair<int,int>> e;
                    for(int i=0;i<12;i++)e.emplace_back(i,(i+1)%12);
                    // v12 a13 b14 c15 zero16
                    e.insert(e.end(),{{12,13},{12,14},{12,15}});
                    if(eint==1)e.emplace_back(13,14);
                    for(int i:idx)e.emplace_back(13+pairs[i].first,pairs[i].second);
                    int n=16;
                    if(zero_nb>=0){e.emplace_back(13+zero_nb,16);n=17;}
                    cases++; if(!check(n,e,2))fails++;
                    return;
                }
                for(int s=start;s<P;s++){idx[pos]=s;gen(pos+1,s+1);}
            };
            gen(0,0);
        };
        run_case(0,4,-1);
        for(int zn=0;zn<3;zn++) run_case(0,3,zn);
        run_case(1,3,-1);
        report("m6 h=1 s=1 deg3 center",cases,fails);
    }

    // ---------- m=6, h=1, s=2: C12 (boundary3) + tight13 (boundary1) ----------
    // deg3 center e=0, neighbor stub count<=2, C12 points distinct.
    // Tight attachment fixed to orbit representatives (C13: {0};
    // C12+: cycle distance 0..6 from leaf vertex, or leaf itself).
    {
        long long cases=0,fails=0;
        vector<pair<int,int>> pairs;
        for(int nb=0;nb<3;nb++)for(int x=0;x<12;x++)pairs.emplace_back(nb,x);
        int P=pairs.size();
        vector<int> idx(3);
        function<void(int,int)> gen=[&](int pos,int start){
            if(pos==3){
                int cnt[3]={0,0,0}; bool used[12]={0};
                for(int i:idx){cnt[pairs[i].first]++;
                    if(used[pairs[i].second])return; used[pairs[i].second]=true;}
                for(int j=0;j<3;j++) if(cnt[j]>2) return;
                for(int kind=0;kind<2;kind++){
                    vector<int> reps = kind==0? vector<int>{0}
                                              : vector<int>{0,1,2,3,4,5,6,12};
                    for(int tnb=0;tnb<3;tnb++) if(cnt[tnb]<2)
                    for(int tx:reps){
                        vector<pair<int,int>> e;
                        for(int i=0;i<12;i++)e.emplace_back(i,(i+1)%12); // C12 0..11
                        auto te=tight_edges(kind,12); // tight 12..24
                        e.insert(e.end(),te.begin(),te.end());
                        // v25 a26 b27 c28
                        e.insert(e.end(),{{25,26},{25,27},{25,28}});
                        for(int i:idx)e.emplace_back(26+pairs[i].first,pairs[i].second);
                        e.emplace_back(26+tnb,12+tx);
                        cases++; if(!check(29,e,4))fails++;
                    }
                }
                return;
            }
            for(int s=start;s<P;s++){idx[pos]=s;gen(pos+1,s+1);}
        };
        gen(0,0);
        report("m6 h=1 s=2 C12+tight",cases,fails);
    }

    // ---------- a=2 all-A K superset: m=21 cycle/path core + leaves ----------
    // cycle core q, leaves l=21-q subset of q vertices; path core s, l=22-s.
    {
        long long cases=0,fails=0,ccases=0,pcases=0;
        for(int q=11;q<=21;q++){
            int l=21-q;
            vector<int> idx(l); 
            function<void(int,int)> gen=[&](int pos,int start){
                if(pos==l){
                    vector<pair<int,int>> e;
                    for(int i=0;i<q;i++)e.emplace_back(i,(i+1)%q);
                    for(int i=0;i<l;i++)e.emplace_back(idx[i],q+i);
                    cases++;ccases++; if(!check(q+l,e,2))fails++;
                    return;
                }
                for(int s=start;s<q;s++){idx[pos]=s;gen(pos+1,s+1);}
            };
            if(l==0){ vector<pair<int,int>> e;
                for(int i=0;i<q;i++)e.emplace_back(i,(i+1)%q);
                cases++;ccases++; if(!check(q,e,2))fails++;
            } else gen(0,0);
        }
        cout<<"  cycle-core cases="<<ccases<<"\n";
        for(int s=11;s<=22;s++){
            int l=22-s;
            vector<int> idx(l);
            function<void(int,int)> gen=[&](int pos,int start){
                if(pos==l){
                    vector<pair<int,int>> e;
                    for(int i=0;i+1<s;i++)e.emplace_back(i,i+1);
                    for(int i=0;i<l;i++)e.emplace_back(idx[i],s+i);
                    cases++;pcases++; if(!check(s+l,e,2))fails++;
                    return;
                }
                for(int t=start;t<s;t++){idx[pos]=t;gen(pos+1,t+1);}
            };
            if(l==0){ vector<pair<int,int>> e;
                for(int i=0;i+1<s;i++)e.emplace_back(i,i+1);
                cases++;pcases++; if(!check(s,e,2))fails++;
            } else gen(0,0);
        }
        cout<<"  path-core cases="<<pcases<<"\n";
        report("a=2 K m=21 core+leaves superset iota<=2",cases,fails);
    }

    // collision counting inequality h(g-1)<=d given h<=g, g+h<=d<=6
    {
        long long bad=0;
        for(int h=0;h<=6;h++)for(int g=0;g<=6;g++)for(int d=0;d<=6;d++)
            if(h<=g && g+h<=d && h*(g-1)>d) bad++;
        cout<<"collision inequality violations="<<bad<<"\n";
        total_fail+=bad;
    }
    cout<<"TOTAL cases="<<total_cases<<" fails="<<total_fail<<"\n";
    return total_fail?1:0;
}
