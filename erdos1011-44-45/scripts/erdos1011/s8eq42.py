#!/usr/bin/env python3
"""n=42/43 s=8 실패 5타입: 등호 구조(structured) 확장 시스템 시험.

배경 (notes/erdos1011.md 's=8 실패 5타입' 절): 정정 LP 인코딩
(lp43_42.build_lp)으로는 s8 비-full 3타입 (127,101)t2, (253,101)t2,
(247,149)t2와 full 2타입 (255,101)t1, (255,149)t1이 안 닫힌다.
2026-12-21 시험에서 A/B 족 변수 + DC/coverage/rainbow 양쪽 + cap을
추가하면 비-full이 MILP infeasible이라고 기록됐으나, 그 rainbow 행은
채색이 실제 잔여 그래프에서 proper가 아닐 경우를 빼는 x 항이 없어
무효하다 (행 수 988~1614가 기록과 일치하고, x 항을 넣으면 비-full
3타입 전부 MILP feasible로 재현됨). 이 스크립트는 x 항을 넣은 유효한
rainbow 행 위에서, 5타입 전부에 등호 구조를 인코딩한다:

변수 순서: a_I (A), b_I (B), p_I (P⊆A), x_e (후보 간선), k_I
(killed), f_I (rainbow cover 족, t>=2), exc_J (B 원소 초과분
hits_P(J)-|J|), q_J (non-tight 지시). I,J는 alpha-cap cycle
universe U를 돈다.

행:
- base: lp43_42.build_lp 행 전부 (삼각형/alpha/emax/k 정의/가격
  실패/닫는 간선/rainbow 존재/cover). 가격 행 allowance는
  40+delta (아래 split 참조).
- ak: a_I+k_I<=1, b_I+k_I<=1 (지지집합은 실제 독립집합).
- dc: DegreeCompatible 양쪽.
- cap: |A|<=capA, |B|<=capB. split a+b=34 (n=42,s=8),
  capA=a-1, capB=33-a, delta=max(0,289-a(34-a))만큼
  e+surplus>=41+delta가 강제된다. a 범위는
  e+surplus<=emax+W_R-m (W_R=floor(value(U,R,J)/2), m=t-1)에서
  a(34-a)>=330-(emax+W_R-m)인 a만 남는다:
  (127,101)은 a=15..19, 나머지는 a=16..18.
- cov: coverage 양쪽 (union(A)=union(B)=전체).
- rainAB: proper-on-cycle 채색마다 rainbow A/B 원소 존재.
  채색이 실제 그래프에서 improper면 단색 후보 간선이 있어 행이
  자명해지도록 x 항을 넣는다: sum_{rainbow} a_I + sum_{단색 e} x_e>=1.
- Psub/Pdom: p_I<=a_I, hits_P(J)>=|J| (J in B; P가 B를 지배).
- APeq: I in A\\P이면 cross_B(I)<=|I| (DC 등호, big-M).
- Pmin: P 원소는 R 안 B 원소와 교차 (P 극소성).
- BcovR: R 안 B 원소들이 R을 덮음 (tight 합집합=R).
- exc/q: exc_J=hits_P(J)-|J| (J in B), 0 (아니면); q_J=1 iff
  exc_J>=1; J가 R 밖이면 q_J=b_J (R 밖 B 원소는 non-tight).
  full이면 sum exc=0 (slack=0). 비-full이면 q 족이 R 밖 정점을
  덮고 critical 채색(R 안 rainbow 없는 채색)을 rainbow로 덮는다
  (x 항 포함).
- surplus 행: surplus=weight(P)-slack (APeq+항등식)이고
  e+surplus>=41+delta, e=ell+sum x이므로
  weight(P)-sum exc+sum x>=41+delta-ell.
- weightB: surplus<=weight(B) (DC에서).
- bJ: 대표 행의 J가 tight B 원소 (b_J=1). 대표형 수송에서
  J를 실제 tight 원소로 잡는 경우에 해당한다.
- Wcap: weight(P)<=W_R (가격 보조정리, value 단조성).

cap 행은 split 열거를 강제하는데, cap만 뺀 단일 시스템(delta=0)도
5타입 전부 MILP infeasible이고 잎 합 173개로 split 합 251개보다
적다. APeq/weightB까지 빼면 잎 합 160개 (2026-12-21).
Lean 접합은 nocap 형태가 본命이다. 단 bJ/Wcap/singcap/priceW와
exc 상한은 대표 J가 최대 크기 tight 원소라는 수송을 전제한다
(전부 빼면 l5_127이 120초 무결론으로 어려워진다).

사용법: python3 s8eq42.py [milp|ablate|leaves|nocap] [타입이름...]
"""
import itertools
import os
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lp43_42 as L
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, vstack

# (이름, ell, alpha, R, J, t, W_R)
TYPES = [
    ("l5_127", 5, 5, 127, 101, 2, 34),
    ("l5_253", 5, 5, 253, 101, 2, 31),
    ("l7_247", 7, 4, 247, 149, 2, 30),
    ("l5_255", 5, 5, 255, 101, 1, 30),
    ("l7_255", 7, 4, 255, 149, 1, 29),
]
S, EMAX = 8, 13


def splits(W, t):
    """(a, capA, capB, delta) 목록. e+surplus<=EMAX+W-(t-1)."""
    out = []
    for a in range(1, 34):
        if a * (34 - a) + EMAX + W - (t - 1) >= 330:
            out.append((a, a - 1, 33 - a, max(0, 289 - a * (34 - a))))
    return out


def build(ell, alpha, R, J, t, W, capA, capB, delta,
          groups=None, rainbow_x=True):
    """확장 시스템 행 [(dict, lo, hi, tag)], ub, 메타 반환.
    groups가 주어지면 base 외에는 그 태그 그룹만 넣는다.
    그룹 이름: ak dc cap cov rainAB Psub Pdom APeq Pmin BcovR
    exc surplus weightB bJ Wcap singcap priceW (exc는 q/cover 행 포함)."""
    cand, Is, Fs, A, rhs, bounds0 = L.build_lp(
        S, ell, alpha, 40 + delta, EMAX, None, R, J, t)
    m, nc, nf = len(Is), len(cand), len(Fs)
    OA, OB, OP = 0, m, 2 * m
    OX, OK, OF = 3 * m, 3 * m + nc, 3 * m + nc + m
    OE, OQ = OF + nf, OF + nf + m
    N = OQ + m
    sz = [L.w(I) for I in Is]
    idx = {I: i for i, I in enumerate(Is)}
    rows = []

    def add(d, lo, hi, tag):
        rows.append((d, lo, hi, tag))

    for r in range(A.shape[0]):
        d = {}
        for j in np.nonzero(A[r])[0]:
            jj = OX + j if j < nc else OK + (j - nc) if j < nc + m \
                else OF + (j - nc - m)
            d[jj] = float(A[r, j])
        add(d, -np.inf, float(rhs[r]), 'base')
    ub = np.ones(N)
    for j, (lo, hi) in enumerate(bounds0):
        if hi == 0 and j < nc:
            ub[OX + j] = 0
    smax = max(0, W - (41 - EMAX))  # slack 상한 (delta=0 기준)
    ub[OE:OE + m] = smax
    inter = [[j for j in range(m) if Is[i] & Is[j]] for i in range(m)]

    def on(g):
        return groups is None or g in groups

    if on('ak'):
        for i in range(m):
            add({OA + i: 1, OK + i: 1}, -np.inf, 1, 'ak')
            add({OB + i: 1, OK + i: 1}, -np.inf, 1, 'ak')
    if on('dc'):
        for i in range(m):
            d = {OA + i: sz[i]}
            d.update({OB + j: -1 for j in inter[i]})
            add(d, -np.inf, 0, 'dc')
            d = {OB + i: sz[i]}
            d.update({OA + j: -1 for j in inter[i]})
            add(d, -np.inf, 0, 'dc')
    if on('cap'):
        add({OA + i: 1 for i in range(m)}, -np.inf, capA, 'cap')
        add({OB + i: 1 for i in range(m)}, -np.inf, capB, 'cap')
    if on('cov'):
        for v in range(S):
            add({OA + i: 1 for i in range(m) if Is[i] >> v & 1},
                1, np.inf, 'cov')
            add({OB + i: 1 for i in range(m) if Is[i] >> v & 1},
                1, np.inf, 'cov')
    cols = L.colourings(S, ell)
    rain_of = {}
    for col in cols:
        rain_of[col] = [i for i, I in enumerate(Is)
                        if len({col[v] for v in range(S)
                                if I >> v & 1}) == 3]
    if on('rainAB'):
        for col in cols:
            rain = rain_of[col]
            if not rain:
                continue
            xd = {OX + j: 1 for j, e in enumerate(cand)
                  if col[e[0]] == col[e[1]]} if rainbow_x else {}
            d = dict(xd)
            d.update({OA + i: 1 for i in rain})
            add(d, 1, np.inf, 'rainAB')
            d = dict(xd)
            d.update({OB + i: 1 for i in rain})
            add(d, 1, np.inf, 'rainAB')
    M = m
    if on('Psub'):
        for i in range(m):
            add({OP + i: 1, OA + i: -1}, -np.inf, 0, 'Psub')
    if on('Pdom'):
        for j in range(m):
            d = {OP + i: 1 for i in inter[j]}
            d[OB + j] = -sz[j]
            add(d, 0, np.inf, 'Pdom')
    if on('APeq'):
        for i in range(m):
            d = {OB + j: 1 for j in inter[i]}
            d[OA + i] = M - sz[i]
            d[OP + i] = -M
            add(d, -np.inf, M, 'APeq')
    if on('Pmin'):
        for i in range(m):
            d = {OB + j: 1 for j in inter[i] if Is[j] & ~R == 0}
            d[OP + i] = -1
            add(d, 0, np.inf, 'Pmin')
    if on('BcovR'):
        for v in range(S):
            if R >> v & 1:
                add({OB + j: 1 for j in range(m)
                     if Is[j] & ~R == 0 and Is[j] >> v & 1},
                    1, np.inf, 'BcovR')
    if on('exc'):
        for j in range(m):
            hits = {OP + i: -1 for i in inter[j]}
            d = dict(hits)
            d[OE + j] = 1
            d[OB + j] = -M
            add(d, -sz[j] - M, np.inf, 'exc')
            d = dict(hits)
            d[OE + j] = 1
            d[OB + j] = sz[j] + M
            add(d, -np.inf, M, 'exc')
            add({OE + j: 1, OQ + j: -max(smax, 1)}, -np.inf, 0, 'exc')
            add({OQ + j: 1, OE + j: -1}, -np.inf, 0, 'exc')
            add({OQ + j: 1, OB + j: -1}, -np.inf, 0, 'exc')
            if Is[j] & ~R:
                add({OQ + j: 1, OB + j: -1}, 0, np.inf, 'exc')
        if R == (1 << S) - 1:
            add({OE + j: 1 for j in range(m)}, 0, 0, 'exc')
        else:
            for v in range(S):
                if not R >> v & 1:
                    add({OQ + j: 1 for j in range(m)
                         if Is[j] >> v & 1}, 1, np.inf, 'exc')
            for col in cols:
                rain = rain_of[col]
                if any(Is[i] & ~R == 0 for i in rain):
                    continue  # critical 아님
                d = {OX + j: 1 for j, e in enumerate(cand)
                     if col[e[0]] == col[e[1]]}
                d.update({OQ + i: 1 for i in rain})
                add(d, 1, np.inf, 'exc')
    if on('surplus'):
        d = {OP + i: sz[i] for i in range(m)}
        d.update({OE + j: -1 for j in range(m)})
        d.update({OX + j: 1 for j in range(nc)})
        add(d, 41 + delta - ell, np.inf, 'surplus')
    if on('weightB'):
        d = {OB + i: sz[i] for i in range(m)}
        d.update({OP + i: -sz[i] for i in range(m)})
        d.update({OE + j: 1 for j in range(m)})
        add(d, 0, np.inf, 'weightB')
    if on('bJ'):
        add({OB + idx[J]: 1}, 1, 1, 'bJ')
    if on('Wcap'):
        add({OP + i: sz[i] for i in range(m)}, -np.inf, W, 'Wcap')
    if on('singcap'):
        # J가 최대 크기 tight 원소일 때 singleton capacity:
        # v in R\\J이면 v를 담은 P 원소 수 <= |J|
        # (PriceBridge erdos1011_supportSurplus_le_of_values_slack의 hcap)
        for v in range(S):
            if R >> v & 1 and not J >> v & 1:
                add({OP + i: 1 for i in range(m) if Is[i] >> v & 1},
                    -np.inf, L.w(J), 'singcap')
    if on('priceW'):
        # 2*weight(P) <= value(U_actual,R,J,a,b) (모든 가격 a,b;
        # weight_le_of_price + hcap). value_univ가 최솟값+6 이내인
        # 가격만 넣는다.
        O = R & ~J
        vals = []
        for a in range(11):
            for b in range(21):
                base = L.w(J) * (b + a * L.w(O))
                exs = []
                for I in Is:
                    ex = max(0, 2 * L.w(I) - a * L.w(I & O)
                             - b * (1 if I & J else 0)) if I & R else 0
                    exs.append(ex)
                vals.append((base + sum(exs), a, b, base, exs))
        best = min(v[0] for v in vals)
        for val, a, b, base, exs in vals:
            if val > best + 6:
                continue
            d = {OP + i: 2 * sz[i] for i in range(m)}
            for i, ex in enumerate(exs):
                if ex:
                    d[OK + i] = ex
            add(d, -np.inf, base + sum(exs), 'priceW')
    meta = dict(m=m, sz=sz, cand=cand, Is=Is, Fs=Fs, smax=smax)
    return rows, ub, meta


def solve(rows, ub, integer=True, tl=180):
    N = len(ub)
    A = lil_matrix((len(rows), N), dtype=float)
    lo, hi = [], []
    for r, (d, l, h, _tag) in enumerate(rows):
        for k, v in d.items():
            A[r, k] = v
        lo.append(l)
        hi.append(h)
    if integer:
        res = milp(np.zeros(N), integrality=np.ones(N),
                   bounds=Bounds(np.zeros(N), ub),
                   constraints=LinearConstraint(A.tocsr(), lo, hi),
                   options={'time_limit': tl, 'mip_rel_gap': 0})
        return res.status, getattr(res, 'x', None)
    Aub, bub = [], []
    for r, (d, l, h, _tag) in enumerate(rows):
        if h < np.inf:
            Aub.append(A[r])
            bub.append(h)
        if l > -np.inf:
            Aub.append(-A[r])
            bub.append(-l)
    res = linprog(np.zeros(N), A_ub=vstack(Aub).tocsr(),
                  b_ub=np.array(bub), bounds=[(0, u) for u in ub],
                  method='highs')
    return res.status, res.x


AB_GROUPS = {'ak', 'dc', 'cap', 'cov', 'rainAB'}


def run_milp(names):
    for name, ell, alpha, R, J, t, W in TYPES:
        if names and name not in names:
            continue
        for a, capA, capB, delta in splits(W, t):
            rows, ub, meta = build(ell, alpha, R, J, t, W,
                                   capA, capB, delta)
            t0 = time.time()
            st_lp, _ = solve(rows, ub, integer=False)
            t1 = time.time()
            st, x = solve(rows, ub, integer=True)
            print(f"{name} a{a} caps{capA},{capB} delta{delta} "
                  f"vars{len(ub)} rows{len(rows)} LPst{st_lp} "
                  f"MILPst{st} lp{t1-t0:.1f}s milp{time.time()-t1:.1f}s",
                  flush=True)


def run_ablate(names):
    """a=17 split에서 그룹 drop-one / 부분집합 시험 (tl=60)."""
    allg = AB_GROUPS | {'Psub', 'Pdom', 'APeq', 'Pmin', 'BcovR',
                        'exc', 'surplus', 'weightB', 'bJ', 'Wcap'}
    for name, ell, alpha, R, J, t, W in TYPES:
        if names and name not in names:
            continue
        rows, ub, meta = build(ell, alpha, R, J, t, W, 16, 16, 0)
        print(name, dict(Counter(tag for *_x, tag in rows)), flush=True)

        def test(label, keep):
            rr = [r for r in rows if r[3] == 'base' or r[3] in keep]
            t0 = time.time()
            st, _ = solve(rr, ub, integer=True, tl=60)
            print(f"  {label}: rows{len(rr)} MILPst{st} "
                  f"{time.time()-t0:.1f}s", flush=True)

        test('AB만(가, x항 있음)', AB_GROUPS)
        test('AB+Pcore', AB_GROUPS | {'Psub', 'Pdom', 'APeq', 'exc',
                                      'surplus'})
        test('전부', allg)
        for drop in sorted(allg):
            test(f'drop-{drop}', allg - {drop})


def _branch_paths_eq(system, ub, meta, obj, max_nodes):
    """x->B->P->A->q 순 의미 변수 우선 분기 (x 우선이 잎 수를
    자릿수로 줄인다: l7_255 80->25, l7_247 134->12, 2026-12-21). k/f/exc는 다른 변수로
    결정되므로 분기하지 않는다 (정수 배정 완전성은 B/P/A/q/x가
    정수면 k/f/exc 행이 나머지를 강제하는 데서 온다: k는 x로,
    exc는 p/b로 결정되고 f는 cover 행만으로 존재가 갈린다.
    단 f가 분수인 잎에서는 Farkas 인증서가 그 잎 LP 자체의
    infeasibility를 주므로 완전성에 문제 없다)."""
    import math
    A_ub, b_ub, A_eq, b_eq = system
    m, nc = meta['m'], len(meta['cand'])
    OX = 3 * m
    OQ = OX + nc + m + len(meta['Fs']) + m

    def rank(j):
        if OX <= j < OX + nc:
            return 0
        if m <= j < 2 * m:
            return 1
        if 2 * m <= j < 3 * m:
            return 2
        if j < m:
            return 3
        if OQ <= j < OQ + m:
            return 4
        return 9

    leaves, stack, nodes = [], [([(0, u) for u in ub], [])], 0
    while stack:
        bnds, path = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            return None
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq,
                      b_eq=b_eq, bounds=bnds, method='highs')
        if res.status == 2:
            leaves.append(path)
            continue
        assert res.status == 0, res.message
        x = res.x
        frac = [j for j in range(len(ub)) if rank(j) < 9
                and abs(x[j] - round(x[j])) > 1e-6]
        if not frac:
            frac = [j for j in range(len(ub))
                    if abs(x[j] - round(x[j])) > 1e-6]
        if not frac:
            raise RuntimeError('integral LP point: MILP feasible')

        def fractionality(j):
            f = x[j] - math.floor(x[j])
            return min(f, 1 - f)

        j = max(frac, key=lambda jj: (-rank(jj), fractionality(jj)))
        lo_b, hi_b = math.floor(x[j]), math.ceil(x[j])
        for nb, step in [((bnds[j][0], lo_b), [j, None, lo_b]),
                         ((hi_b, bnds[j][1]), [j, hi_b, None])]:
            bnds2 = list(bnds)
            bnds2[j] = nb
            stack.append((bnds2, path + [step]))
    return leaves


def leaf_count(rows, ub, meta, seed, caps=(161, 641)):
    """목적함수 포트폴리오로 잎 수 측정.
    (잎 수, 목적함수 번호, 최대 깊이, 시간) 또는 None."""
    import farkas40 as f40
    rows2 = [([(k, int(v)) for k, v in d.items()],
              None if lo == -np.inf else int(lo),
              None if hi == np.inf else int(hi))
             for d, lo, hi, _tag in rows]
    ubi = [int(u) for u in ub]
    system = f40._lp_system(rows2, ubi)
    objs = f40._objective_portfolio(len(ub), meta['m'], meta['sz'],
                                    seed=seed)[:9]
    _ox = np.zeros(len(ub))
    _ox[3 * meta['m']:3 * meta['m'] + len(meta['cand'])] = -1
    objs = [_ox] + objs
    m, nc = meta['m'], len(meta['cand'])
    OX = 3 * m
    OE = OX + nc + m + len(meta['Fs'])
    for blk, sgn in [(range(OX, OX + nc), -1), (range(OX, OX + nc), 1),
                     (range(OE, OE + m), 1),
                     (range(OE + m, OE + 2 * m), 1),
                     (range(OE + m, OE + 2 * m), -1)]:
        o = np.zeros(len(ub))
        for j in blk:
            o[j] = sgn
        objs.append(o)
    for cap in caps:
        for oi, obj in enumerate(objs):
            t0 = time.time()
            paths = _branch_paths_eq(system, ubi, meta, obj, cap)
            if paths is not None:
                return (len(paths), oi,
                        max(len(p) for p in paths), time.time() - t0)
    return None


def run_leaves(names):
    for name, ell, alpha, R, J, t, W in TYPES:
        if names and name not in names:
            continue
        for a, capA, capB, delta in splits(W, t):
            rows, ub, meta = build(ell, alpha, R, J, t, W,
                                   capA, capB, delta)
            t0 = time.time()
            out = leaf_count(rows, ub, meta, seed=R * 10 + a)
            print(f"{name} a{a} caps{capA},{capB} delta{delta} "
                  f"vars{len(ub)} rows{len(rows)} leaves={out} "
                  f"total{time.time()-t0:.1f}s", flush=True)


# 주의: APeq(A\\P DC 등호)와 weightB(weight(B)>=weight(P)-slack)는
# surplus=weight(P)-slack 등식이 고정된 structured 열거에서만
# 유효하다. 이 인코딩은 surplus<=weight(P)-slack 부등식만 쓰므로
# 두 그룹을 넣으면 무효하다 (빼도 infeasible, 잎은 오히려 준다).
NOCAP_GROUPS = {'ak', 'dc', 'cov', 'rainAB', 'Psub', 'Pdom',
                'Pmin', 'BcovR', 'exc', 'surplus', 'bJ',
                'Wcap', 'singcap', 'priceW'}


def run_nocap(names):
    """cap 없는 단일 시스템: MILP/LP + 잎 수."""
    for name, ell, alpha, R, J, t, W in TYPES:
        if names and name not in names:
            continue
        rows, ub, meta = build(ell, alpha, R, J, t, W, 16, 16, 0,
                               groups=NOCAP_GROUPS)
        t0 = time.time()
        st_lp, _ = solve(rows, ub, integer=False)
        st, _ = solve(rows, ub, integer=True)
        out = leaf_count(rows, ub, meta, seed=R)
        print(f"{name} nocap vars{len(ub)} rows{len(rows)} "
              f"LPst{st_lp} MILPst{st} leaves={out} "
              f"total{time.time()-t0:.1f}s", flush=True)


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'milp'
    names = sys.argv[2:]
    {'milp': run_milp, 'ablate': run_ablate,
     'leaves': run_leaves, 'nocap': run_nocap}[mode](names)
