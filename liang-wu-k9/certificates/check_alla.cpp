// Certificate checker for the all-A exclusion (hole 3 fix).
//
// Enumerates a class BROADER than all-A graphs:
//   * path T on s vertices, at most one pendant leaf per T-vertex,
//     ell = m-(s-1) leaves, every leaf subset;
//   * cycle T on q vertices, at most one pendant leaf per T-vertex,
//     ell = m-q leaves, every leaf subset.
// (No non-adjacency restriction, endpoint leaves allowed, pure
// path/cycle included as ell=0 / endpoint-leaf cases.)
//
// For each graph it builds the isolating set D from the proof
// (path: offset a depending on s; cycle: gaps r,9,9,...; m=20,
// q=19,20 special) and verifies directly that |D| <= floor(2m/13)-1
// and G - N[D] contains no P_9 (exhaustive simple-path DFS).
//
// It also runs a clean exact decision solver iota <= k (branch on
// N[P] for a found P_9; no packing lower bound) on m=20 exhaustively
// and on named small graphs (audit example, m=13,14,23 extremal
// examples).
#include <bits/stdc++.h>
using namespace std;
using u64 = unsigned long long;

struct Graph {
    int n = 0;
    vector<u64> adj;     // adjacency masks
    vector<u64> closed;  // closed neighbourhood masks
    Graph() {}
    Graph(int n_, const vector<pair<int,int>>& edges) : n(n_), adj(n_,0), closed(n_,0) {
        for (auto [a,b] : edges) { adj[a] |= 1ULL<<b; adj[b] |= 1ULL<<a; }
        for (int i = 0; i < n; i++) closed[i] = adj[i] | (1ULL<<i);
    }
};

// Is there a simple path on 9 vertices inside `allowed`?  If path_out
// is non-null, store one such path.
bool findP9(const Graph& g, u64 allowed, vector<int>* path_out = nullptr) {
    vector<int> path;
    function<bool(int,u64)> dfs = [&](int u, u64 seen) -> bool {
        if ((int)path.size() >= 9) return true;
        u64 nb = g.adj[u] & allowed & ~seen;
        while (nb) {
            int w = __builtin_ctzll(nb); nb &= nb-1;
            path.push_back(w);
            if (dfs(w, seen | (1ULL<<w))) return true;
            path.pop_back();
        }
        return false;
    };
    u64 a = allowed;
    while (a) {
        int s = __builtin_ctzll(a); a &= a-1;
        path = {s};
        if (dfs(s, 1ULL<<s)) { if (path_out) *path_out = path; return true; }
    }
    return false;
}

// Exact decision: iota(g) <= k ?
// If P is a P_9 in the residual graph, every isolating set meets
// N[P]; branch over those candidates.  Memoise failures.
bool iota_le_rec(const Graph& g, u64 allowed, int k,
                 unordered_set<u64>& fail) {
    vector<int> P;
    if (!findP9(g, allowed, &P)) return true;
    if (k <= 0) return false;
    u64 key = (allowed << 4) | (u64)k;
    if (fail.count(key)) return false;
    u64 cand = 0;
    for (int v : P) cand |= g.closed[v];
    cand &= allowed;
    // Order candidates by decreasing |N[c] cap allowed| (heuristic only).
    vector<int> cs;
    for (u64 t = cand; t; t &= t-1) cs.push_back(__builtin_ctzll(t));
    sort(cs.begin(), cs.end(), [&](int x, int y){
        return __builtin_popcountll(g.closed[x]&allowed) >
               __builtin_popcountll(g.closed[y]&allowed);
    });
    unordered_set<u64> seen;
    for (int c : cs) {
        u64 rest = allowed & ~g.closed[c];
        if (!seen.insert(rest).second) continue;
        if (iota_le_rec(g, rest, k-1, fail)) return true;
    }
    fail.insert(key);
    return false;
}
bool iota_le(const Graph& g, int k) {
    unordered_set<u64> fail;
    u64 all = g.n == 64 ? ~0ULL : ((1ULL<<g.n)-1);
    return iota_le_rec(g, all, k, fail);
}
int iota_exact(const Graph& g) {
    for (int k = 0; ; k++) if (iota_le(g, k)) return k;
}

// D from the proof.  T-vertices are 0..s-1 (path) or 0..q-1 (cycle).
vector<int> proof_D_path(int s) {
    if (s <= 6) return {};
    int t = (s - 6 + 8) / 9;              // ceil((s-6)/9)
    int a = min(8, s - 9*t + 9);          // offset: 1-indexed first position, 7 or 8
    vector<int> D;
    for (int i = 0; i < t; i++) D.push_back(a + 9*i - 1);  // 0-indexed
    return D;
}
vector<int> proof_D_cycle(int q, int m) {
    if (m == 20 && q == 19) return {0, 9};
    if (m == 20 && q == 20) return {0, 10};
    int t = (q + 8) / 9;                  // ceil(q/9)
    int r = q - 9*(t-1);                  // 1..9, first gap
    vector<int> D = {0};
    int pos = 0;
    for (int i = 1; i < t; i++) { pos += (i == 1 ? r : 9); D.push_back(pos % q); }
    return D;
}

// Iterate over all subsets of {0..s-1} of size ell (Gosper's hack).
template <typename F>
void for_each_subset(int s, int ell, F&& f) {
    if (ell < 0 || ell > s) return;
    if (ell == 0) { f(0ULL); return; }
    u64 comb = (1ULL<<ell) - 1;
    u64 limit = 1ULL<<s;
    while (comb < limit) {
        f(comb);
        u64 c = comb & (~comb + 1ULL);
        u64 r = comb + c;
        if (r == 0) break;
        comb = (((r ^ comb) >> 2) / c) | r;
    }
}

Graph build(bool cycle, int tverts, u64 leafmask) {
    vector<pair<int,int>> e;
    if (cycle) { for (int i = 0; i < tverts; i++) e.push_back({i,(i+1)%tverts}); }
    else       { for (int i = 0; i+1 < tverts; i++) e.push_back({i,i+1}); }
    int id = tverts;
    for (int i = 0; i < tverts; i++)
        if (leafmask >> i & 1ULL) e.push_back({i, id++});
    return Graph(id, e);
}

bool check_D(const Graph& g, const vector<int>& D, int target) {
    if ((int)D.size() > target) return false;
    u64 del = 0;
    for (int d : D) {
        if (d < 0 || d >= g.n) return false;
        del |= g.closed[d];
    }
    u64 allowed = ((1ULL<<g.n)-1) & ~del;
    return !findP9(g, allowed);
}

int main() {
    ios::sync_with_stdio(false);
    long long total_fail = 0;

    // ---- Exhaustive construction check at the base cases ----
    // path bases m=20,26,27; cycle bases m=20,26,27,33.
    struct Job { int m; bool cycle; };
    vector<Job> jobs = {{20,false},{26,false},{27,false},
                        {20,true},{26,true},{27,true},{33,true}};
    for (auto job : jobs) {
        int m = job.m;
        int target = 2*m/13 - 1;
        long long tested = 0, bad = 0;
        int maxD = 0;
        if (!job.cycle) {
            for (int s = 1; s <= m+1; s++) {
                int ell = m - s + 1;
                if (ell < 0 || ell > s) continue;
                vector<int> D = proof_D_path(s);
                maxD = max(maxD, (int)D.size());
                for_each_subset(s, ell, [&](u64 mask){
                    tested++;
                    Graph g = build(false, s, mask);
                    if (!check_D(g, D, target)) bad++;
                });
            }
        } else {
            for (int q = 3; q <= m; q++) {
                int ell = m - q;
                if (ell < 0 || ell > q) continue;
                vector<int> D = proof_D_cycle(q, m);
                maxD = max(maxD, (int)D.size());
                for_each_subset(q, ell, [&](u64 mask){
                    tested++;
                    Graph g = build(true, q, mask);
                    if (!check_D(g, D, target)) bad++;
                });
            }
        }
        cout << (job.cycle ? "cycle" : "path ") << "+leaves m=" << m
             << " target=" << target << " tested=" << tested
             << " max|D|=" << maxD << " failures=" << bad << "\n";
        total_fail += bad;
    }

    // ---- Exact solver, exhaustive at m=20 (broader class) ----
    {
        int m = 20, target = 2*m/13 - 1;
        long long tested = 0, bad = 0;
        for (int s = 1; s <= m+1; s++) {
            int ell = m - s + 1;
            if (ell < 0 || ell > s) continue;
            for_each_subset(s, ell, [&](u64 mask){
                tested++;
                if (!iota_le(build(false, s, mask), target)) bad++;
            });
        }
        for (int q = 3; q <= m; q++) {
            int ell = m - q;
            if (ell < 0 || ell > q) continue;
            for_each_subset(q, ell, [&](u64 mask){
                tested++;
                if (!iota_le(build(true, q, mask), target)) bad++;
            });
        }
        cout << "exact iota<=" << target << " exhaustive m=20 (path+cycle, all leaf subsets)"
             << " tested=" << tested << " failures=" << bad << "\n";
        total_fail += bad;
    }

    // ---- Named graphs ----
    auto report = [&](const string& name, const Graph& g, int expect) {
        int v = iota_exact(g);
        int mm = 0; for (u64 a : g.adj) mm += __builtin_popcountll(a);
        cout << "named " << name << " n=" << g.n << " m=" << mm/2
             << " iota=" << v << " expected=" << expect
             << (v == expect ? " OK" : " MISMATCH") << "\n";
        if (v != expect) total_fail++;
    };
    // Audit counterexample to the old spacing: T=P16, leaves at
    // 1,7,10,13,16 (1-indexed).  Old D={9} leaves leaf-1-..-7-leaf.
    {
        u64 mask = 0;
        for (int p : {1,7,10,13,16}) mask |= 1ULL<<(p-1);
        Graph g = build(false, 16, mask);
        vector<int> D = proof_D_path(16);   // {7,16} 1-indexed
        cout << "audit example s=16 leaves{1,7,10,13,16} proof D (1-indexed)={";
        for (size_t i = 0; i < D.size(); i++) cout << (i?",":"") << D[i]+1;
        cout << "} check=" << (check_D(g, D, 2) ? "OK" : "FAIL")
             << " old D={9} check=" << (check_D(g, {8}, 2) ? "OK" : "FAIL(expected)") << "\n";
        if (!check_D(g, D, 2)) total_fail++;
        report("audit-example", g, 2);
    }
    report("C13",            build(true, 13, 0), 2);
    report("C12+leaf",       build(true, 12, 1ULL<<0), 2);
    report("C14",            build(true, 14, 0), 2);
    report("C13+leaf",       build(true, 13, 1ULL<<0), 2);
    report("C19+leaf",       build(true, 19, 1ULL<<0), 2);
    report("C20",            build(true, 20, 0), 2);
    report("C23",            build(true, 23, 0), 3);
    report("C24",            build(true, 24, 0), 3);
    report("C25",            build(true, 25, 0), 3);

    cout << "TOTAL failures=" << total_fail << "\n";
    return total_fail ? 1 : 0;
}
