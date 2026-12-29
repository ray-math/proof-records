#include <bits/stdc++.h>
using namespace std;
using ll = long long;
ll llgcd(ll a, ll b){ return std::gcd(a,b); }
// distance to nearest integer of num/den (den>0), returned as numerator over den: min(r, den-r)
ll distNum(ll num, ll den){
    ll r = ((num % den) + den) % den;
    return min(r, den - r);
}
// admissibility: for all r in [0,q), x in [1, floor((p-1)/a5)]:
// sum_{i=1..3} ||a_i x/p - c_i r/q|| + ||a_4 x/p - r/q|| + a5 x/p > 1
// common denominator p*q: terms: distNum(a_i x q - c_i r p, p q) etc; last term a5 x q; compare > p q
bool admissible(int q, const array<int,3>& c, int p, const array<int,4>& a, int a5){
    ll pq = 1LL*p*q;
    for(int r=0;r<q;r++){
        for(int x=0;x<p;x++){
            if(r==0 && x==0) continue;
            ll s = 0;
            for(int i=0;i<3;i++) s += distNum(1LL*a[i]*x*q - 1LL*c[i]*r*p, pq);
            s += distNum(1LL*a[3]*x*q - 1LL*r*p, pq);
            s += distNum(1LL*a5*x*q, pq);
            if(s <= pq) return false;
        }
    }
    return true;
}
// subgroup H = <g1, g2> in (Z/N)^5, g1=(0,c1,c2,c3,0)*N/q, g2=(a1..a4,a5)*N/p, N=lcm(p,q)
// canonical form under signed permutations: lexicographically least sorted element list
string canonical(int q, const array<int,3>& c, int p, const array<int,4>& a, int a5){
    int N = lcm(p,q);
    array<int,5> g1 = {c[0]*N/q, c[1]*N/q, c[2]*N/q, N/q, 0};
    array<int,5> g2 = {a[0]*N/p, a[1]*N/p, a[2]*N/p, a[3]*N/p, a5*N/p};
    set<array<int,5>> H;
    for(int i=0;i<q;i++) for(int j=0;j<p;j++){
        array<int,5> e;
        for(int k=0;k<5;k++) e[k] = (i*g1[k] + j*g2[k]) % N;
        H.insert(e);
    }
    int g = N;
    for(auto& e : H) for(int k=0;k<5;k++) g = gcd(g, e[k]);
    if(g > 1){
        set<array<int,5>> H2;
        for(auto e : H){ for(int k=0;k<5;k++) e[k] /= g; H2.insert(e); }
        H = H2; N /= g;
    }
    vector<array<int,5>> elems(H.begin(), H.end());
    string best;
    array<int,5> perm = {0,1,2,3,4};
    do{
        for(int mask=0; mask<32; mask++){
            vector<array<int,5>> img;
            img.reserve(elems.size());
            for(auto& e: elems){
                array<int,5> f;
                for(int k=0;k<5;k++){
                    int v = e[perm[k]];
                    if(mask>>k & 1) v = (N - v) % N;
                    f[k] = v;
                }
                img.push_back(f);
            }
            sort(img.begin(), img.end());
            string s = to_string(N) + ":";
            for(auto& f: img){ for(int k=0;k<5;k++){ s += to_string(f[k]); s += ','; } s += ';'; }
            if(best.empty() || s < best) best = s;
        }
    }while(next_permutation(perm.begin(), perm.end()));
    return best;
}
int main(int argc, char** argv){
    int idxMin = argc>1?atoi(argv[1]):1;
    int idxMax = argc>2?atoi(argv[2]):41;
    vector<pair<int,array<int,3>>> sections = {
        {2,{0,1,1}},{2,{1,1,1}},{3,{1,1,1}},{4,{2,1,1}},{5,{2,2,1}}
    };
    long long candidates=0, survivors=0;
    map<string, string> classes; // canonical -> example
    for(auto [q,c] : sections){
        for(int p=1; p<99; p++){
            for(int a5=1; a5<=5; a5++){
                if(p % a5 || q % a5) continue;
                int idx = p*q/a5;
                if(idx < idxMin || idx > idxMax) continue;
                // a4 in [0,p), a_i = c_i a4 mod a5, a_i in [0,p)
                for(int a4=0;a4<p;a4++){
                    array<int,3> rem;
                    for(int i=0;i<3;i++) rem[i] = ((c[i]*a4)%a5 + a5)%a5;
                    for(int a1=rem[0]; a1<p; a1+=a5)
                    for(int a2=rem[1]; a2<p; a2+=a5)
                    for(int a3=rem[2]; a3<p; a3+=a5){
                        int g = gcd(gcd(p,a1),gcd(gcd(a2,a3),gcd(a4,a5)));
                        if(g != 1) continue;
                        candidates++;
                        array<int,4> a = {a1,a2,a3,a4};
                        if(!admissible(q,c,p,a,a5)) continue;
                        survivors++;
                        string can = canonical(q,c,p,a,a5);
                        if(!classes.count(can)){
                            char buf[256];
                            snprintf(buf,sizeof buf,"q=%d c=(%d,%d,%d) p=%d a=(%d,%d,%d,%d) a5=%d idx=%d",
                                q,c[0],c[1],c[2],p,a1,a2,a3,a4,a5,idx);
                            classes[can] = buf;
                        }
                    }
                }
            }
        }
        fprintf(stderr,"section q=%d done, candidates=%lld survivors=%lld classes=%zu\n", q, candidates, survivors, classes.size());
    }
    printf("index range [%d,%d]: candidates=%lld survivors=%lld classes=%zu\n", idxMin, idxMax, candidates, survivors, classes.size());
    for(auto& [can, ex] : classes) printf("%s\n", ex.c_str());
    // dump canonical forms to file for comparison
    string fn = "classes_" + to_string(idxMin) + "_" + to_string(idxMax) + ".txt";
    FILE* f = fopen(fn.c_str(),"w");
    for(auto& [can, ex] : classes) fprintf(f,"%s\t%s\n", can.c_str(), ex.c_str());
    fclose(f);
    return 0;
}
