// 014 증명의 적분 상·하한. 정수 비교만 쓴다. 뜻과 부등식은 ../proof.md §5.
//   mean_014 NR LG LV < theta(10x10, 단위 1/100)
// rho in [1/2+a/(2NR), 1/2+(a+1)/(2NR)], u=b/N, s=e/(2N), N=2^LG. 격자는 (rho,0), (s rho,u)로 생성된다.
// 한 줄에 a, M, C, V 분자(정수). 분모는 M:200N^3, C:504000N^3, V:20000N^4.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef __int128 LL;
const int NB = 10;
int NR, LG, LV, th[NB][NB];
ll N, DX; LL ONE, edge2[NB + 1];
struct Box { int ylo, yhi; ll cost; bool sharp; };  // y는 1/100, y/r의 상한은 1/252000 단위

// 상자 [b0,b1]x[e0,e1]에서 껍질 1/2<|v|<=1에 든 원시벡터(±를 하나로)를 확실한 것과 가능한 것으로 센다.
static Box cell(int a, ll b0, ll b1, ll e0, ll e1) {
  const ll r0 = NR + a, r1 = NR + a + 1, S2 = 2 * N;
  const int ka = a / (NR / NB);
  int sure = 1, maybe = 1;  // 바탕 벡터 (1,0)
  LL q0 = 0, q1 = 0;
  for (ll j = 1; j * b0 < N; j++) {
    LL h0 = (LL)(j * b0) * (j * b0) * DX * DX, h1 = (LL)(j * b1) * (j * b1) * DX * DX;
    ll sl = e0 * j, sh = e1 * j, lim = 2 * S2;  // rho>=1/2이므로 |i+sj|<=2만 보면 된다
    for (ll i = (-lim - sh) / S2 - 1; i <= (lim - sl) / S2 + 1; i++) {
      if (__gcd(llabs(i), j) != 1) continue;
      ll A = i * S2 + sl, B = i * S2 + sh;
      ll m0 = A > 0 ? A : B < 0 ? -B : 0, m1 = max(llabs(A), llabs(B));
      LL x0 = (LL)m0 * r0, x1 = (LL)m1 * r1;
      LL lo = x0 * x0 * N * N + h0, hi = x1 * x1 * N * N + h1;
      if (lo > ONE || 4 * hi <= ONE) continue;
      maybe++; q0 = lo; q1 = hi;
      if (hi <= ONE && 4 * lo > ONE) sure++;
    }
  }
  if (sure >= 3) return {100, 100, 252000 / min(sure, 10), sure == maybe || sure >= 6};
  if (maybe == 1) return {0, 0, 0, true};
  int mn = 100, mx = 0;
  if (maybe == 2) {
    for (int k = 0; k < NB; k++)
      if (q1 >= edge2[k] && q0 <= edge2[k + 1]) { mn = min(mn, th[ka][k]); mx = max(mx, th[ka][k]); }
    return {sure == 2 ? mn : 0, mx, (ll)mx * 1260, sure == 2 && mn == mx};
  }
  for (int k = 0; k < NB; k++) { mn = min(mn, th[ka][k]); mx = max(mx, th[ka][k]); }
  return {sure == 2 ? mn : 0, 100, max((ll)mx * 1260, 84000LL), false};
}

static string str(LL x) { if (!x) return "0"; string s; while (x) { s += char('0' + (int)(x % 10)); x /= 10; } reverse(s.begin(), s.end()); return s; }

int main(int c, char** v) {
  if (c < 4) return 2;
  NR = atoi(v[1]); LG = atoi(v[2]); LV = atoi(v[3]); N = 1LL << LG;
  for (auto& r : th) for (int& x : r) if (!(cin >> x) || x < 0 || x > 100) return 2;
  for (int i = 0; i < NB; i++) for (int j = 0; j < NB; j++) if (th[i][j] != th[j][i]) return 2;
  if (NR % NB || LG < 7 || LG > 13 || NR > 4000) return 2;
  DX = 4 * N * NR; ONE = (LL)DX * DX * N * N;
  if (ONE % 400) return 2;
  for (int k = 0; k <= NB; k++) edge2[k] = ONE / 400 * (NB + k) * (NB + k);
  vector<array<LL, 3>> out(NR);
#pragma omp parallel for schedule(dynamic)
  for (int a = 0; a < NR; a++) {
    LL M = 0, C = 0, V = 0; const ll st = N / 64, su = N >> LV;
    function<void(ll, ll, ll, ll)> rec = [&](ll b0, ll b1, ll e0, ll e1) {
      Box r = cell(a, b0, b1, e0, e1);
      if (r.sharp || b1 - b0 == 1) { LL w = (LL)(b1 * b1 - b0 * b0) * (e1 - e0); M += w * r.ylo; C += w * r.cost; return; }
      ll bm = (b0 + b1) / 2, em = (e0 + e1) / 2;
      rec(b0, bm, e0, em); rec(bm, b1, e0, em); rec(b0, bm, em, e1); rec(bm, b1, em, e1);
    };
    C += (LL)(st * st) * N * 126000;           // u<1/64: 0<=y<=1, y/r<=1/2, h+h^2<=2
    V += (LL)(st * st) * 2 * (100 * N) * (100 * N);
    for (ll b = st; b < N; b += st) for (ll e = 0; e < N; e += st) rec(b, b + st, e, e + st);
    for (ll b = st; b < N; b += su) {          // 높이 구간마다 h의 상한
      LL H = 0;
      function<void(ll, ll)> rs = [&](ll e0, ll e1) {
        Box r = cell(a, b, b + su, e0, e1);
        if (r.sharp || e1 - e0 <= max(1LL, su / 2)) { H += (LL)r.yhi * (e1 - e0); return; }
        ll em = (e0 + e1) / 2; rs(e0, em); rs(em, e1);
      };
      for (ll e = 0; e < N; e += st) rs(e, e + st);
      V += (LL)(2 * b * su + su * su) * (H * 100 * N + H * H);
    }
    out[a] = {M, C, V};
  }
  for (int a = 0; a < NR; a++) cout << a << ' ' << str(out[a][0]) << ' ' << str(out[a][1]) << ' ' << str(out[a][2]) << '\n';
}
