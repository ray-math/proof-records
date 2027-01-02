// verify.cpp -- independent verifier for the a=1 tcnt=0 certificate.
// Reads extremal14.txt and witnesses.txt (paths as argv[1], argv[2]).
//  * checks each extremal H: connected, 14 edges, iota(H)=2 exactly
//    (every singleton fails to isolate; some pair isolates);
//  * regenerates the full gadget configuration list from scratch
//    (emask over edges among {a,b,c}; boundary edge subsets of size
//    s=3-e_int from {a,b,c} x (V(H) + {p0,p1})) and checks that the
//    certificate contains exactly one witness per configuration and
//    that each witness D (|D|<=2) really isolates G (G-N[D] P9-free).
// It does NOT re-derive completeness of the extremal list; that is
// the geng+filter step in run.sh (compare extremal14.txt / hash).
#include <bits/stdc++.h>
using namespace std;

int N;
bool adjm[32][32];

bool path9_dfs(int u, unsigned seen, int cnt, unsigned allowed) {
    if (cnt == 9) return true;
    for (int w = 0; w < N; w++)
        if (adjm[u][w] && (allowed >> w & 1u) && !(seen >> w & 1u))
            if (path9_dfs(w, seen | (1u << w), cnt + 1, allowed)) return true;
    return false;
}
bool contains_P9(unsigned allowed) {
    for (int s = 0; s < N; s++)
        if ((allowed >> s & 1u) && path9_dfs(s, 1u << s, 1, allowed)) return true;
    return false;
}
unsigned closed_mask(int v) {
    unsigned m = 1u << v;
    for (int w = 0; w < N; w++) if (adjm[v][w]) m |= 1u << w;
    return m;
}
void load(int n, const vector<pair<int,int>>& edges) {
    N = n;
    memset(adjm, 0, sizeof(adjm));
    for (auto [a,b] : edges) adjm[a][b] = adjm[b][a] = true;
}
pair<int, vector<pair<int,int>>> decode_g6(const string& s) {
    int n = s[0] - 63;
    vector<pair<int,int>> e;
    int idx = 1, bit = 5;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit < 0) { idx++; bit = 5; }
            if (((s[idx] - 63) >> bit) & 1) e.push_back({i,j});
            bit--;
        }
    return {n, e};
}

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: verify extremal14.txt witnesses.txt\n"; return 2; }
    vector<string> g6s;
    vector<int> ns;
    vector<vector<pair<int,int>>> Hedges;
    {
        ifstream in(argv[1]); string g6, rest;
        while (in >> g6) { getline(in, rest); g6s.push_back(g6); }
    }
    for (auto& g6 : g6s) {
        auto [n, e] = decode_g6(g6);
        ns.push_back(n); Hedges.push_back(e);
        if ((int)e.size() != 14) { cerr << "H m!=14 " << g6 << "\n"; return 1; }
        load(n, e);
        unsigned all = (1u << n) - 1;
        // connected
        unsigned seen = 1u; bool changed = true;
        while (changed) { changed = false;
            for (int u = 0; u < n; u++) if (seen >> u & 1u)
                for (int w = 0; w < n; w++) if (adjm[u][w] && !(seen >> w & 1u)) { seen |= 1u << w; changed = true; } }
        if (seen != all) { cerr << "H disconnected " << g6 << "\n"; return 1; }
        for (int v = 0; v < n; v++)
            if (!contains_P9(all & ~closed_mask(v))) { cerr << "H iota<2 " << g6 << "\n"; return 1; }
        bool pair_ok = false;
        for (int i = 0; i < n && !pair_ok; i++)
            for (int j = i; j < n; j++)
                if (!contains_P9(all & ~closed_mask(i) & ~closed_mask(j))) pair_ok = true;
        if (!pair_ok) { cerr << "H iota>2 " << g6 << "\n"; return 1; }
    }
    cout << "extremal H checked: " << g6s.size() << " (connected, m=14, iota=2)\n";

    // load witnesses into map key -> (i,j); key = hi,emask,boundary ids
    map<vector<int>, pair<int,int>> wit;
    {
        ifstream in(argv[2]); string line;
        while (getline(in, line)) {
            if (line.empty()) continue;
            stringstream ss(line);
            vector<int> key; int x; char bar;
            // format: hi emask b1 [b2 [b3]] | i j   (boundary count = 3-popcount(emask))
            int hi, emask; ss >> hi >> emask; key = {hi, emask};
            int s = 3 - __builtin_popcount(emask);
            for (int k = 0; k < s; k++) { ss >> x; key.push_back(x); }
            ss >> bar;
            int i, j; ss >> i >> j;
            if (wit.count(key)) { cerr << "duplicate witness key\n"; return 1; }
            wit[key] = {i, j};
        }
    }
    cout << "witnesses loaded: " << wit.size() << "\n";

    long long configs = 0, bad = 0;
    const int ep[3][2] = {{0,1},{0,2},{1,2}};
    for (size_t hi = 0; hi < g6s.size(); hi++) {
        int n = ns[hi];
        int v = n, nbr[3] = {n+1, n+2, n+3};
        vector<pair<int,int>> pool;
        for (int i = 0; i < 3; i++)
            for (int t = 0; t < n + 2; t++)
                pool.push_back({nbr[i], t < n ? t : n + 4 + (t - n)});
        for (int emask = 0; emask < 8; emask++) {
            int eint = __builtin_popcount(emask);
            if (eint == 3) continue;
            int s = 3 - eint;
            vector<pair<int,int>> base = Hedges[hi];
            for (int i = 0; i < 3; i++) base.push_back({v, nbr[i]});
            for (int k = 0; k < 3; k++)
                if (emask >> k & 1) base.push_back({nbr[ep[k][0]], nbr[ep[k][1]]});
            // combinations of pool indices of size s, via bitmask string
            string sel(pool.size(), 0);
            fill(sel.begin(), sel.begin() + s, 1);
            sort(sel.begin(), sel.end(), greater<char>());
            do {
                vector<int> key = {(int)hi, emask};
                auto e = base;
                for (size_t t = 0; t < pool.size(); t++)
                    if (sel[t]) { key.push_back((int)t); e.push_back(pool[t]); }
                configs++;
                auto it = wit.find(key);
                if (it == wit.end()) { cerr << "missing witness for config\n"; return 1; }
                load(n + 6, e);
                unsigned all = (1u << (n + 6)) - 1;
                unsigned resid = all & ~closed_mask(it->second.first) & ~closed_mask(it->second.second);
                if (contains_P9(resid)) { bad++; cerr << "witness fails\n"; }
                wit.erase(it);
            } while (prev_permutation(sel.begin(), sel.end()));
        }
    }
    cout << "configs regenerated=" << configs << " bad=" << bad
         << " leftover witnesses=" << wit.size() << "\n";
    if (bad || !wit.empty()) return 1;
    cout << "VERIFY OK\n";
    return 0;
}
