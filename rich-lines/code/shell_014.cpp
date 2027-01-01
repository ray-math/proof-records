// 014 유한 구간 검산. 정수 산술만 쓴다. 뜻은 ../proof.md §6.
//   shell_014 lo R n0 n1 [show]        n0부터 하나 건너 확인한다(짝수만)
// L = {±v : v는 Z^3의 원시벡터, lo<|v|^2<=R}. n=n0, n0+2, ..., n1마다 |L|>=3n+4이고 필요한 점이 n^2개 이하임을 확인한다.
// 좌표의 부호와 순서를 바꾸는 군이 L을 보존하므로 궤도 대표만 센다. show면 n0에서 고른 궤도쌍도 적는다.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef array<int, 3> V;
static ll g3(ll a, ll b, ll c) { return __gcd(__gcd(llabs(a), llabs(b)), llabs(c)); }
#define NEED(x) do { if (!(x)) { fprintf(stderr, "실패: %s\n", #x); exit(1); } } while (0)

int main(int c, char** v) {
  NEED(c >= 5);
  const int lo = atoi(v[1]), R = atoi(v[2]), n0 = atoi(v[3]), n1 = atoi(v[4]); const bool show = c > 5;
  NEED(0 < lo && lo < R && R < 1000000);
  vector<V> L, rep; map<V, int> id; vector<int> orb; vector<ll> sz; int B = (int)sqrt((double)R) + 2;
  for (int a = 0; a <= B; a++) for (int b = -B; b <= B; b++) for (int d = -B; d <= B; d++) {
    int q = a * a + b * b + d * d;
    if (q <= lo || q > R || !(a > 0 || b > 0 || (b == 0 && d > 0)) || g3(a, b, d) != 1) continue;
    if (a == 0 && b < 0) continue;
    V k = {abs(a), abs(b), abs(d)}; sort(k.rbegin(), k.rend());
    auto [it, fresh] = id.try_emplace(k, (int)rep.size());
    if (fresh) { rep.push_back(k); sz.push_back(0); }
    L.push_back({a, b, d}); orb.push_back(it->second); sz[it->second]++;
  }
  const int K = L.size(), M = rep.size();
  vector<ll> cov(M); vector<map<int, ll>> rich(M); vector<vector<pair<int, ll>>> T(M);
  // 대표 p를 지나는 평면을 법벡터 p×q/gcd로 묶는다. 묶음 크기+1이 r이다.
#pragma omp parallel for schedule(dynamic)
  for (int o = 0; o < M; o++) {
    const V p = rep[o]; vector<pair<ll, int>> key; key.reserve(K); const ll W = 1 << 21;
    for (int i = 0; i < K; i++) {
      const V& q = L[i];
      ll x = (ll)p[1] * q[2] - (ll)p[2] * q[1], y = (ll)p[2] * q[0] - (ll)p[0] * q[2], z = (ll)p[0] * q[1] - (ll)p[1] * q[0];
      ll g = g3(x, y, z); if (!g) continue;
      if (x < 0 || (x == 0 && (y < 0 || (y == 0 && z < 0)))) g = -g;
      x /= g; y /= g; z /= g; NEED(max({llabs(x), llabs(y), llabs(z)}) < W / 2);
      key.push_back({(x * W + y) * W + z, orb[i]});
    }
    NEED((int)key.size() == K - 1); sort(key.begin(), key.end()); vector<ll> cnt(M);
    for (size_t i = 0, j; i < key.size(); i = j) {
      for (j = i; j < key.size() && key[j].first == key[i].first;) j++;
      int r = j - i + 1; if (r >= 3) { cov[o]++; rich[o][r]++; } else cnt[key[i].second]++;
    }
    for (int q = 0; q < M; q++) if (cnt[q]) T[o].push_back({q, cnt[q]});
  }
  map<int, ll> Nr; for (int o = 0; o < M; o++) for (auto& q : rich[o]) Nr[q.first] += q.second * sz[o];
  ll S3 = 0; for (auto& q : Nr) { NEED(q.second % q.first == 0); S3 += q.second / q.first; }
  vector<ll> avail(M); for (int o = 0; o < M; o++) for (auto& q : T[o]) avail[o] += q.second;
  double worst = 0;
  // 큰 n일수록 한 번이 오래 걸려 n마다 따로 돌린다
#pragma omp parallel for schedule(dynamic) reduction(max : worst)
  for (int n = n0; n <= n1; n += 2) {
    NEED(K >= 3 * n + 4);
    vector<ll> d(M); for (int o = 0; o < M; o++) d[o] = max(0LL, n - cov[o]);
    const vector<ll> d0 = d; vector<int> ord(M), rk(M); iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) { ll x = (avail[a] + 1) * (d[b] + 1), y = (avail[b] + 1) * (d[a] + 1); return x != y ? x < y : a < b; });
    for (int i = 0; i < M; i++) rk[ord[i]] = i;
    ll S = S3;
    for (int o : ord) {  // 궤도쌍 (o,q)의 r=2 평면을 모두 넣거나 하나도 넣지 않는다
      auto t = T[o]; const vector<ll> dd = d;
      sort(t.begin(), t.end(), [&](auto& a, auto& b) { ll x = dd[a.first] * (d0[b.first] + 1), y = dd[b.first] * (d0[a.first] + 1); return x != y ? x > y : a.first < b.first; });
      for (auto& [q, m] : t) {
        if (rk[q] < rk[o]) continue;
        if (q == o) { if (m <= d[o]) { NEED(sz[o] * m % 2 == 0); d[o] -= m; S += sz[o] * m / 2; if (show && n == n0) printf("pair %d,%d,%d %d,%d,%d\n", rep[o][0], rep[o][1], rep[o][2], rep[q][0], rep[q][1], rep[q][2]); } continue; }
        NEED(m * sz[o] % sz[q] == 0); ll back = m * sz[o] / sz[q];
        if (m <= d[o] && back <= d[q]) { d[o] -= m; d[q] -= back; S += sz[o] * m; if (show && n == n0) printf("pair %d,%d,%d %d,%d,%d\n", rep[o][0], rep[o][1], rep[o][2], rep[q][0], rep[q][1], rep[q][2]); }
      }
    }
    for (int o = 0; o < M; o++) S += d[o] * sz[o];  // 남은 만큼 그 직선에만 있는 점
    NEED(S <= (ll)n * n); worst = max(worst, S / (double)n / n);
    if (show && n == n0) printf("total %lld\n", S);
  }
  printf("%d %d K %d n %d..%d max S/n^2 %.4f\n", lo, R, K, n0, n1, worst);
}
