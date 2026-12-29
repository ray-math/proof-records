// A158993 completeness certificate.
// Enumerates, for each of the 25 possible radicals r (see proof.md),
// all m < 10^34 whose prime factors lie in r, and tests the defining
// equation directly. Exact integer arithmetic (boost::multiprecision).
#include <bits/stdc++.h>
using namespace std;
using cpp_int = unsigned __int128;

vector<vector<long long>> RADICALS = {
 {2},{2,3},{2,7},{2,17},{2,3,7},{2,3,13},{2,3,19},{2,3,37},{2,7,29},
 {2,3,73},{2,3,7,13},{2,3,109},{2,3,7,19},{2,3,7,29},{2,3,13,19},
 {2,3,7,37},{2,3,7,43},{2,7,197},{2,3,7,127},{2,3,13,79},{2,3,7,197},
 {2,7,29,59},{2,3,19,229},{2,3,7,883},{2,3,37,223}};

cpp_int LIMIT;
set<string> found;
long long tested = 0;

string toString(cpp_int x){ if(x==0) return "0"; string s; while(x>0){ s.push_back(char('0'+int(x%10))); x/=10;} reverse(s.begin(),s.end()); return s; }
cpp_int fromString(const string& s){ cpp_int x=0; for(char c:s) x=x*10+(c-'0'); return x; }
cpp_int ipow(long long p, int e){ cpp_int r=1; while(e--) r*=p; return r; }

// phi(m/d) from exponents of m over primes ps
cpp_int phi_div(const vector<long long>& ps, const vector<int>& ex, int d){
    cpp_int res = 1;
    for(size_t i=0;i<ps.size();i++){
        int e = ex[i]; int dd = d;
        while(dd % ps[i] == 0){ dd /= (int)ps[i]; e--; }
        if(e > 0) res *= ipow(ps[i], e-1) * (ps[i]-1);
        else if(e < 0) return cpp_int(-1); // d does not divide m
    }
    return res;
}

void test_m(const vector<long long>& ps, const vector<int>& ex, const cpp_int& m){
    tested++;
    string s = toString(m);
    if(s.find('0') != string::npos) return;
    cpp_int sum = 0;
    for(char c : s){
        int d = c - '0';
        if(m % d != 0) return;
        sum += phi_div(ps, ex, d);
        if(sum > m) return;
    }
    if(sum == m) found.insert(s);
}

void rec(const vector<long long>& ps, size_t i, vector<int>& ex, cpp_int cur){
    if(i == ps.size()){ test_m(ps, ex, cur); return; }
    cpp_int val = cur;
    for(int e = 0; val < LIMIT; e++){
        ex[i] = e;
        rec(ps, i+1, ex, val);
        val *= ps[i];
    }
}

int main(){
    LIMIT = ipow(10, 34);
    for(auto& ps : RADICALS){
        vector<int> ex(ps.size(), 0);
        long long before = tested;
        rec(ps, 0, ex, cpp_int(1));
        cerr << "radical";
        for(auto p : ps) cerr << ' ' << p;
        cerr << " tested " << (tested - before) << "\n";
    }
    cout << "tested_total " << tested << "\n";
    vector<cpp_int> vals;
    for(auto& s : found) vals.push_back(fromString(s));
    sort(vals.begin(), vals.end());
    cout << "found " << vals.size() << "\n";
    for(auto& v : vals) cout << toString(v) << "\n";
    return 0;
}
