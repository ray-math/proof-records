// check_a1.cpp -- a=1, tcnt=0 case of Liang-Wu P9-isolation k=9.
//
// Input (stdin): graph6 lines, all connected graphs H with 14 edges
//   (produced by nauty geng -cq n 14:14 for n=6..15).
// Step 1: filter H with iota(H) >= 2 by brute force
//   (iota>=2 iff H-N[v] contains P9 for every vertex v).
//   For iota(H)<=1, any G built as below has iota(G)<=1+iota(H)<=2
//   by choosing the branch vertex v.
// Step 2: for each extremal H, enumerate ALL gadgets:
//   branch vertex v (deg 3) with neighbours a,b,c, r(v)=6, i.e.
//   3 + e_int + s = 6 where e_int = #edges among {a,b,c} (0..2;
//   e_int=3 gives s=0, disconnecting H) and s = #boundary edges
//   from {a,b,c} to outside N[v]. Outside = H plus up to two extra
//   vertices p0,p1 representing isolated components of G-N[v]
//   (s<=3 and >=1 boundary edge must reach H in a real example,
//   so at most 2 such vertices are needed; we allow all boundary
//   edge sets, including ones not reaching H, as over-approximation).
//   For each resulting G (20 edges) find an isolating set D, |D|<=2,
//   by trying all pairs and testing P9-freeness of G-N[D] by DFS.
// Output: summary on stdout; extremal H graph6 list and witness
//   certificate written to files given as argv[1], argv[2].
#include <bits/stdc++.h>
using namespace std;

struct Graph {
    int n = 0;
    vector<pair<int,int>> edges;
    vector<unsigned> adj;    // adjacency bitmask (n<=32)
    vector<unsigned> closed; // closed neighbourhood bitmask
    Graph() {}
    Graph(int n_, vector<pair<int,int>> e) : n(n_), edges(e) { build(); }
    void build() {
        adj.assign(n, 0);
        for (auto [a,b] : edges) { adj[a] |= 1u<<b; adj[b] |= 1u<<a; }
        closed.assign(n, 0);
        for (int i = 0; i < n; i++) closed[i] = adj[i] | (1u<<i);
    }
};

// graph6 decode, n < 63
Graph decode_g6(const string& s) {
    int n = s[0] - 63;
    vector<pair<int,int>> e;
    int idx = 1, bit = 5;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bit < 0) { idx++; bit = 5; }
            int v = ((s[idx] - 63) >> bit) & 1; bit--;
            if (v) e.push_back({i,j});
        }
    return Graph(n, e);
}

// Does the induced subgraph on `allowed` contain a path on 9 vertices?
bool hasP9(const Graph& g, unsigned allowed) {
    // DFS extending a simple path; prune by remaining allowed count.
    function<bool(int,unsigned,int)> dfs = [&](int u, unsigned seen, int cnt) -> bool {
        if (cnt == 9) return true;
        unsigned nb = g.adj[u] & allowed & ~seen;
        while (nb) {
            int w = __builtin_ctz(nb); nb &= nb - 1;
            if (dfs(w, seen | (1u<<w), cnt + 1)) return true;
        }
        return false;
    };
    unsigned a = allowed;
    while (a) {
        int s = __builtin_ctz(a); a &= a - 1;
        if (dfs(s, 1u<<s, 1)) return true;
    }
    return false;
}

unsigned allmask(const Graph& g) { return g.n == 32 ? ~0u : ((1u<<g.n) - 1); }

// iota(g) >= 2  iff  no single vertex isolates
bool iota_ge_2(const Graph& g) {
    unsigned all = allmask(g);
    for (int v = 0; v < g.n; v++)
        if (!hasP9(g, all & ~g.closed[v])) return false;
    return true;
}

// find isolating D with |D|<=2; return {-1,-1} if none. i==j means |D|=1.
pair<int,int> find_witness(const Graph& g) {
    unsigned all = allmask(g);
    if (!hasP9(g, all)) return {0,0};
    for (int i = 0; i < g.n; i++)
        for (int j = i; j < g.n; j++)
            if (!hasP9(g, all & ~g.closed[i] & ~g.closed[j])) return {i,j};
    return {-1,-1};
}

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: check_a1 extremal.txt witnesses.txt < graph6stream\n"; return 2; }
    // sanity checks of the P9 / iota routines on known graphs
    {
        vector<pair<int,int>> c14, p15, c12;
        for (int i = 0; i < 14; i++) c14.push_back({i,(i+1)%14});
        for (int i = 0; i < 14; i++) p15.push_back({i,i+1});
        for (int i = 0; i < 12; i++) c12.push_back({i,(i+1)%12});
        Graph C14(14,c14), P15(15,p15), C12(12,c12);
        if (!iota_ge_2(C14) || find_witness(C14).first < 0) { cerr << "sanity C14 failed\n"; return 1; }
        if (iota_ge_2(P15)) { cerr << "sanity P15 failed\n"; return 1; }
        // C12 iota is exactly 2: no single vertex isolates, some pair does
        if (!iota_ge_2(C12) || find_witness(C12).first < 0) { cerr << "sanity C12 (iota=2) failed\n"; return 1; }
    }

    vector<string> extremal_g6;
    vector<Graph> extremal;
    long long total = 0;
    map<int,long long> by_n, ext_by_n;
    string line;
    while (cin >> line) {
        Graph g = decode_g6(line);
        total++; by_n[g.n]++;
        if ((int)g.edges.size() != 14) { cerr << "input graph with m!=14: " << line << "\n"; return 1; }
        // connectivity check (geng -c should guarantee; verify anyway)
        {
            unsigned seen = 1u, frontier = 1u;
            while (frontier) {
                unsigned nxt = 0, f = frontier;
                while (f) { int u = __builtin_ctz(f); f &= f-1; nxt |= g.adj[u]; }
                frontier = nxt & ~seen; seen |= frontier;
            }
            if (seen != allmask(g)) { cerr << "disconnected input: " << line << "\n"; return 1; }
        }
        if (iota_ge_2(g)) {
            extremal_g6.push_back(line);
            extremal.push_back(g);
            ext_by_n[g.n]++;
        }
    }
    cout << "H total=" << total << " extremal(iota>=2)=" << extremal.size() << "\n";
    for (auto& [n,c] : by_n) cout << "  n=" << n << " count=" << c << " extremal=" << ext_by_n[n] << "\n";

    ofstream ext_out(argv[1]), wit_out(argv[2]);
    for (size_t i = 0; i < extremal.size(); i++) {
        auto w = find_witness(extremal[i]);
        ext_out << extremal_g6[i] << " n=" << extremal[i].n
                << " iota_exactly_2=" << (w.first >= 0 ? 1 : 0) << "\n";
        if (w.first < 0) { cerr << "extremal H with iota>2: " << extremal_g6[i] << "\n"; return 1; }
    }

    // Step 2: gadget enumeration
    long long configs = 0, bad = 0;
    map<int,long long> cfg_by_eint;
    unsigned long long hash = 1469598103934665603ULL; // FNV-1a
    auto mix = [&](unsigned long long x) {
        for (int k = 0; k < 8; k++) { hash ^= (x >> (8*k)) & 255; hash *= 1099511628211ULL; }
    };
    const int eint_pairs[3][2] = {{0,1},{0,2},{1,2}}; // among a,b,c (offsets)
    for (size_t hi = 0; hi < extremal.size(); hi++) {
        const Graph& H = extremal[hi];
        int n = H.n;
        int v = n, a = n+1, b = n+2, c = n+3, p0 = n+4, p1 = n+5;
        int N = n + 6;
        int nbr[3] = {a,b,c};
        // boundary edge pool: {a,b,c} x (H vertices + p0,p1)
        vector<pair<int,int>> pool;
        for (int i = 0; i < 3; i++)
            for (int t = 0; t < n + 2; t++) pool.push_back({nbr[i], t < n ? t : (t == n ? p0 : p1)});
        for (int emask = 0; emask < 8; emask++) {
            int eint = __builtin_popcount(emask);
            if (eint == 3) continue; // s=0: H disconnected from gadget
            int s = 3 - eint;
            vector<pair<int,int>> base = H.edges;
            base.push_back({v,a}); base.push_back({v,b}); base.push_back({v,c});
            for (int k = 0; k < 3; k++)
                if (emask >> k & 1) base.push_back({nbr[eint_pairs[k][0]], nbr[eint_pairs[k][1]]});
            // choose s boundary edges from pool
            vector<int> idx(s);
            function<void(int,int)> choose = [&](int pos, int start) {
                if (pos == s) {
                    auto e = base;
                    for (int id : idx) e.push_back(pool[id]);
                    Graph G(N, e);
                    if ((int)G.edges.size() != 20) { cerr << "m(G)!=20\n"; exit(1); }
                    auto w = find_witness(G);
                    configs++; cfg_by_eint[eint]++;
                    mix(hi); mix(emask);
                    for (int id : idx) mix(id + 1);
                    mix(w.first + 2); mix(w.second + 2);
                    wit_out << hi << ' ' << emask;
                    for (int id : idx) wit_out << ' ' << id;
                    wit_out << " | " << w.first << ' ' << w.second << "\n";
                    if (w.first < 0) {
                        bad++;
                        cout << "BAD (iota(G)>2): H=" << extremal_g6[hi]
                             << " emask=" << emask << " boundary:";
                        for (int id : idx) cout << " " << pool[id].first << "-" << pool[id].second;
                        cout << "\n";
                    }
                    return;
                }
                for (int i = start; i <= (int)pool.size() - (s - pos); i++) {
                    idx[pos] = i; choose(pos + 1, i + 1);
                }
            };
            choose(0, 0);
        }
    }
    cout << "gadget configs=" << configs << " bad(iota(G)>2)=" << bad << "\n";
    for (auto& [e,c] : cfg_by_eint) cout << "  e_int=" << e << " configs=" << c << "\n";
    cout << "witness FNV-1a hash=" << hex << hash << dec << "\n";
    return bad ? 1 : 0;
}
