#!/usr/bin/env python3
"""014 모든 짝수: ../proof.md의 계산 부분을 다시 확인한다. 표준 라이브러리와 g++만 쓴다.

  python3 code/check_014_all.py small    # 짝수 14..80, 132..136: 점과 직선을 실제로 놓고 센다
  python3 code/check_014_all.py shell    # 짝수 82..20000: 궤도별 정수 계산
  python3 code/check_014_all.py mean     # n>=20000에 쓰는 부등식
  python3 code/check_014_all.py all
"""
import json, pathlib, subprocess, sys, tempfile
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "all-even.json"
N1 = 20000


def cross(a, b):
    c = (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    g = gcd(gcd(c[0], c[1]), c[2])
    g = -g if c < (0, 0, 0) else g
    return c[0] // g, c[1] // g, c[2] // g


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def build(form, lo, hi, n):
    """lo < q(v) <= hi인 원시벡터를 직선으로, 이들이 만나는 점을 점으로 쓰는 배치. 정확히 n^2개의 점을 돌려준다."""
    a, b, c, d, e, f = form
    box = range(-9, 10)
    q = lambda x, y, z: a * x * x + b * y * y + c * z * z + d * x * y + e * y * z + f * x * z
    L = [v for v in product(box, repeat=3) if v > (0, 0, 0) and lo < q(*v) <= hi and gcd(gcd(v[0], v[1]), v[2]) == 1]
    K, meet = len(L), defaultdict(set)
    for i in range(K):
        for j in range(i):
            meet[cross(L[i], L[j])] |= {i, j}
    need = [n] * K
    rich = sorted((p for p in meet if len(meet[p]) >= 3), key=lambda p: (len(meet[p]), p))
    for p in rich:
        for i in meet[p]:
            need[i] -= 1
    pts = []
    for p in rich:                       # 이미 넘치는 직선만 지나는 점은 뺀다
        if sum(need[i] >= 0 for i in meet[p]) <= 1:
            for i in meet[p]:
                need[i] += 1
        else:
            pts.append(p)
    need = [max(0, t) for t in need]
    two, adj = {}, [[] for _ in L]
    for p, s in meet.items():
        if len(s) == 2:
            i, j = s
            adj[i].append(j), adj[j].append(i)
            two[i, j] = two[j, i] = p
    left, open_ = [sum(need[j] > 0 for j in adj[i]) for i in range(K)], set(range(K))
    while open_:                         # 짝이 모자란 직선부터 두 직선의 교점으로 채운다
        i = min(open_, key=lambda i: (Q(left[i] + 1, need[i] + 1), i))
        open_.remove(i)
        near = sorted((j for j in adj[i] if j in open_ and need[j] > 0), key=lambda j: (Q(left[j] + 1, need[j] + 1), j))
        for j in near[:need[i]]:
            pts.append(two[i, j])
            need[i] -= 1
            need[j] -= 1
        for j in adj[i]:
            left[j] -= 1
    used = set(pts)

    def fresh(cands, only):
        for p in cands:
            g = gcd(gcd(p[0], p[1]), p[2])
            p = tuple(x // (-g if p < (0, 0, 0) else g) for x in p)
            if p not in used and all(dot(p, L[j]) for j in range(K) if j != only):
                used.add(p)
                pts.append(p)
                return
    for i in range(K):                   # 남은 만큼은 그 직선에만 있는 점
        v = L[i]
        u = next(w for w in ((v[1], -v[0], 0), (v[2], 0, -v[0]), (0, v[2], -v[1])) if any(w))
        w = cross(v, u)
        for _ in range(need[i]):
            fresh((tuple(u[k] * t + w[k] for k in range(3)) for t in range(1, 10 ** 6)), i)
    while len(pts) < n * n:
        fresh(((1, 1000 + t, t * t + 7) for t in range(1, 10 ** 6)), None)
    return L, pts


def verify(n, lines, points):
    """문제의 진술만으로 확인한다. 사영좌표의 서로 다른 점 n^2개, 서로 다른 직선 3n+4개 이상, 직선마다 점 n개 이상."""
    norm = lambda v: tuple(Q(x, next(y for y in v if y)) for x in v)
    assert len(points) == n * n and len({norm(p) for p in points}) == n * n
    assert len({norm(l) for l in lines}) == len(lines) >= 3 * n + 4
    counts = [sum(1 for p in points if l[0] * p[0] + l[1] * p[1] + l[2] * p[2] == 0) for l in lines]
    assert min(counts) >= n
    # 모든 점을 피하고 위 직선이 아닌 직선을 무한원으로 보내면 유한한 점과 직선이 된다
    inf = next(w for w in ((1, t, t * t * t + 1) for t in range(2, 10 ** 6)) if all(dot(w, p) for p in points) and norm(w) not in {norm(l) for l in lines})
    return len(lines), max(counts), inf


def small(data):
    todo = {r[0]: r[1:] for r in data["small"]}
    want = [n for n in range(14, 137, 2) if n <= 80 or n >= 132]
    assert sorted(todo) == want
    for n in want:
        form, lo, hi = todo[n]
        L, P = build(form, lo, hi, n)
        k, m, _ = verify(n, L, P)
        print(f"n={n} 점 {len(P)} 직선 {k} (목표 {3*n+4}) 직선마다 점 {n}..{m}개", flush=True)


def compiled(name, tmp):
    exe = pathlib.Path(tmp) / name
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp", "-o", str(exe), str(HERE / (name + ".cpp"))], check=True)
    return str(exe)


def shell(data):
    covered = set()
    with tempfile.TemporaryDirectory() as tmp:
        exe = compiled("shell_014", tmp)
        for lo, hi, a, b in data["shells"]:
            print(subprocess.run([exe, *map(str, (lo, hi, a, b))], check=True, capture_output=True, text=True).stdout.strip(), flush=True)
            covered |= set(range(a, b + 1, 2))
    assert set(range(82, N1 + 1, 2)) - {132, 134, 136} <= covered
    print("짝수 82..%d 확인 (132, 134, 136은 small에서)" % N1)


def root_up(x, scale=10 ** 15):
    """유리수 x>=0의 제곱근 상한."""
    return Q(isqrt(x.numerator * scale * scale // x.denominator) + 1, scale)


def mean(data):
    m = data["mean"]
    NR, LG, LV, kappa = m["NR"], m["LG"], m["LV"], Q(m["kappa"])
    with tempfile.TemporaryDirectory() as tmp:
        out = subprocess.run([compiled("mean_014", tmp), str(NR), str(LG), str(LV)], input="\n".join(" ".join(map(str, r)) for r in m["theta"]),
                             check=True, capture_output=True, text=True).stdout.split("\n")
    rows = [tuple(map(int, l.split())) for l in out if l]
    assert [r[0] for r in rows] == list(range(NR))
    N = 1 << LG
    pi_lo, pi_hi, z_lo, z_hi = Q("3.14159265358979"), Q("3.14159265358980"), Q("1.20205690"), Q("1.20205691")
    q_lo, q_hi = 72 * z_lo / (7 * pi_hi ** 2), 72 * z_hi / (7 * pi_lo ** 2)
    half = lambda var, gap: (root_up(var + gap * gap) - gap) / 2     # E(X)+ 상한: 평균 -gap, 분산 var
    total = lack = limit = Q(0)
    big = Q("3.05")                      # 따름정리: n이 끝없이 커질 때의 비용
    for a, M, C, V in rows:
        r0, r1 = Q(NR + a, 2 * NR), Q(NR + a + 1, 2 * NR)
        mass = (r1 ** 3 - r0 ** 3) * Q(8, 7)
        gap = q_lo * kappa * r0 * Q(M, 200 * N ** 3) - 1
        total += mass * kappa ** 2 * q_hi * r1 * Q(C, 504000 * N ** 3)
        limit += mass * (big ** 2 * q_hi * r1 * Q(C, 504000 * N ** 3) + big * max(Q(0), 1 - q_lo * big * r0 * Q(M, 200 * N ** 3)))
        lack += mass * kappa * half(q_hi * kappa * r1 * Q(V, 20000 * N ** 4) / N1, gap)
    few = half(kappa / N1, kappa - 3 - Q(4, N1))
    print("n=%d kappa=%s: 고른 점 %.5f + 채운 점 %.5f + 더한 직선의 점 %.5f = %.5f n^2" % (N1, kappa, total, lack, few, total + lack + few))
    print("kappa=%s, n -> 무한대: %.5f n^2" % (big, limit))
    assert kappa > 3 and total + lack + few < 1 and limit < 1


if __name__ == "__main__":
    data, what = json.loads(DATA.read_text()), sys.argv[1] if len(sys.argv) > 1 else "all"
    assert what in ("small", "shell", "mean", "all")
    for f in (small, shell, mean):
        if what in (f.__name__, "all"):
            f(data)
    print("통과:", what)
