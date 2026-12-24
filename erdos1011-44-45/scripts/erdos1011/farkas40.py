#!/usr/bin/env python3
"""n=40 structured 케이스 전수 Farkas 인증서 추출 + Lean 검사 파일 생성.

배경 (notes/erdos1011.md): n=42~45는 가격+rainbow만으로 닫혀
structured MILP 케이스가 없고, n=41은 farkas41.py가 344케이스를
처리한다. n=40은 pricing40.py 기준 실패 orbit 모델 795개,
structured 케이스 9,538개 (enum 인코딩 + F' 열거가 많은 희소
모델용 general 인코딩). 이 스크립트는:

1. pricing40과 같은 방식으로 실패 모델·케이스를 재현한다
   (orbit 대표원, stabiliser 축소, general 전환 규칙 포함).
   결과는 farkas40_models.json에 체크포인트로 저장한다.
2. 케이스마다 Farkas 인증서를 추출한다 (farkas41의 추출기 재사용).
   LP 완화가 feasible인 케이스는 변수 분기 트리를 만들고 잎마다
   Farkas 인증서를 붙인다 (잎 = 분기 경로 + 인증서). 분기 행은
   행 목록 뒤에 붙인 리터럴 행으로 Lean에서 검사한다.
3. Lean 검사 파일을 생성한다: 모델별 파트 파일에 간선·rainbow 족
   리터럴, 족 witness 검사, (general 케이스용) critical 족
   witness 검사, 케이스/잎별 Farkas 검사 (decide +kernel).
   행 목록은 Lean 생성 정의(erdos1011StructuredRowsWithFams /
   erdos1011StructuredGeneralRowsWithFams)를 그대로 검사한다.
   파이썬 행 생성은 그 정의를 순서까지 거울처럼 옮긴 것이다.

사용법:
  python3 farkas40.py enumerate [--jobs N]
  python3 farkas40.py extract   [--jobs N] [--limit-models N]
  python3 farkas40.py emit      [--cases-per-file N]
인증서 원본: farkas40_cases.json. Lean 파일은 ProofLab.lean에
수동 등록해야 한다 (스크립트는 안 건드림).
"""
import argparse
import json
import os
import sys
import time
from collections import Counter, defaultdict
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pricing41 as p41
import pricing40 as p40
import pricing45 as p
import farkas41 as f41
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
MODELS_JSON = os.path.join(HERE, "farkas40_models.json")
CASES_JSON = os.path.join(HERE, "farkas40_cases.json")
CASES_JSONL = os.path.join(HERE, "farkas40_cases.jsonl")


# ------------------------------------------------------------ 열거
_UNIV = {}
_ELL = {}


def _init(univ, ell):
    global _UNIV, _ELL
    _UNIV, _ELL = univ, ell


def _price_work(task):
    name, s, e, E, allow = task
    bound, outcome, details = p40.bound_check(s, E, allow - e,
                                              _UNIV[name][e])
    return name, s, e, E, bound, details, allow


def _cases_work(task):
    name, s, e, E, bound, details, allow = task
    cases, unhandled = p40.structured_cases(
        name, s, _ELL[name], e, E, bound, details, allow)
    return name, s, e, E, bound, cases, unhandled


def enumerate_models(jobs):
    t0 = time.time()
    univ, ellmap, tasks, cache = {}, {}, [], {}
    for name, s, ell, es, alpha, edgeless, star, allow in \
            p40.PRICING_CASES:
        reps, cnt = p41.orbit_reps(s, ell, es, alpha, edgeless, star)
        U_univ = p41.UNIVERSES[name]()
        univ[name] = {}
        for e in es:
            key = (tuple(U_univ), allow - e)
            if key not in cache:
                cache[key] = p40.univ_arrays(
                    p41.bad_rows(s, U_univ, allow - e)[0])
            univ[name][e] = cache[key]
        ellmap[name] = ell
        tasks += [(name, s, e, E, allow) for (e, _), E in reps.items()]
        print(f"{name}: orbits {len(reps)} [{time.time()-t0:.0f}s]",
              flush=True)
    print(f"total orbit models: {len(tasks)}", flush=True)
    fails = []
    with Pool(jobs, initializer=_init, initargs=(univ, ellmap)) as pool:
        for k, r in enumerate(pool.imap_unordered(_price_work, tasks,
                                                  chunksize=8)):
            name, s, e, E, bound, details, allow = r
            if bound > allow - e:
                fails.append(r)
            if (k + 1) % 10000 == 0:
                print(f"  pricing {k+1}/{len(tasks)} fails={len(fails)} "
                      f"[{time.time()-t0:.0f}s]", flush=True)
    print(f"pricing done: {len(fails)} failing models "
          f"[{time.time()-t0:.0f}s]", flush=True)
    fails.sort(key=lambda r: (r[0], r[2], r[3]))
    with Pool(jobs, initializer=_init, initargs=(univ, ellmap)) as pool:
        models = pool.map(_cases_work, fails, chunksize=4)
    out = []
    total = Counter()
    for name, s, e, E, bound, cases, unhandled in models:
        assert not unhandled, (name, e, unhandled)
        cs = [{"kind": kind, "t": t, "S": S, "Wprime": Wp,
               "Fprime": list(F), "exc": list(exc),
               "capA": capA, "capB": capB}
              for kind, t, S, Wp, F, exc, capA, capB in cases]
        total.update(c["kind"] for c in cs)
        out.append({"name": name, "s": s, "e": e,
                    "edges": [list(x) for x in E], "bound": bound,
                    "cases": cs})
    print(f"models {len(out)}, cases {sum(total.values())} "
          f"{dict(total)} [{time.time()-t0:.0f}s]", flush=True)
    dist = defaultdict(lambda: [0, 0])
    for m in out:
        dist[(m["name"], m["e"])][0] += 1
        dist[(m["name"], m["e"])][1] += len(m["cases"])
    for k in sorted(dist):
        print(f"  {k}: {dist[k][0]} models, {dist[k][1]} cases",
              flush=True)
    with open(MODELS_JSON, "w") as f:
        json.dump({"models": out}, f)
    print(f"wrote {MODELS_JSON}", flush=True)
    return out


# ------------------------------------------------- general 행 생성 (Lean 거울)
def general_rows(s, E, fams, crit_fams, t, S, Wprime, capA, capB):
    """Lean erdos1011StructuredGeneralRowsWithFams +
    erdos1011StructuredGeneralUb의 파이썬 거울."""
    U = p.indep(s, E)
    m = len(U)
    slack = Wprime - t
    subS = [j for j in range(m) if U[j] & ~S == 0]
    inter = [[j for j in range(m) if U[i] & U[j]] for i in range(m)]
    sz = [p.w(I) for I in U]
    M = max(m, capA, capB)
    rows = []
    for i in range(m):  # dcRows
        rows.append(([(i, sz[i])] + [(m + j, -1) for j in inter[i]],
                     None, 0))
        rows.append(([(j, -1) for j in inter[i]] + [(m + i, sz[i])],
                     None, 0))
        rows.append(([(m + j, 1) for j in inter[i]], None, capB))
        rows.append(([(j, 1) for j in inter[i]], None, capA))
    rows.append(([(i, 1) for i in range(m)], None, capA))
    rows.append(([(m + i, 1) for i in range(m)], None, capB))
    rows.append(([(i, sz[i]) for i in range(m)], t, None))
    rows.append(([(m + i, sz[i]) for i in range(m)], t, None))
    for v in range(s):  # coverageRows
        rows.append(([(i, 1) for i in range(m) if U[i] >> v & 1],
                     1, None))
        rows.append(([(m + i, 1) for i in range(m) if U[i] >> v & 1],
                     1, None))
    for fam in fams:  # rainbowRows
        idxs = [i for i in range(m) if fam >> i & 1]
        rows.append(([(i, 1) for i in idxs], 1, None))
        rows.append(([(m + i, 1) for i in idxs], 1, None))
    for i in range(m):  # pRows
        rows.append(([(i, -1), (2 * m + i, 1)], None, 0))
    rows.append(([(2 * m + i, sz[i]) for i in range(m)],
                 Wprime, Wprime))
    for j in range(m):  # tightRows (general)
        hits = [(2 * m + i, 1) for i in inter[j]]
        neg = [(2 * m + i, -1) for i in inter[j]]
        rows.append(([(m + j, -sz[j])] + hits, 0, None))
        rows.append(([(4 * m + j, 1)] + neg + [(m + j, -M)],
                     -sz[j] - M, None))
        rows.append(([(4 * m + j, 1)] + neg + [(m + j, sz[j] + M)],
                     None, M))
        rows.append(([(4 * m + j, 1), (3 * m + j, -max(slack, 1))],
                     None, 0))
        rows.append(([(3 * m + j, 1), (4 * m + j, -1)], None, 0))
        rows.append(([(3 * m + j, 1), (m + j, -1)], None, 0))
        if U[j] & ~S:
            rows.append(([(3 * m + j, 1), (m + j, -1)], 0, 0))
    rows.append(([(4 * m + j, 1) for j in range(m)], slack, slack))
    T = ((1 << s) - 1) & ~S
    for v in range(s):  # coverRows
        if S >> v & 1:
            rows.append(([(m + j, 1) for j in subS if U[j] >> v & 1],
                         1, None))
        if T >> v & 1:
            rows.append(([(3 * m + j, 1) for j in range(m)
                          if U[j] >> v & 1], 1, None))
    for fam in crit_fams:  # critRows
        idxs = [i for i in range(m) if fam >> i & 1]
        rows.append(([(3 * m + i, 1) for i in idxs], 1, None))
    for i in range(m):  # equalityRows
        rows.append(([(i, M - sz[i])]
                     + [(m + j, 1) for j in inter[i]]
                     + [(2 * m + i, -M)], None, M))
    for i in range(m):  # minimalRows
        cand = [j for j in inter[i] if U[j] & ~S == 0]
        rows.append(([(m + j, 1) for j in cand] + [(2 * m + i, -1)],
                     0, None))
    ub = [1] * (4 * m) + [slack] * m
    return rows, ub, U


def crit_families_with_witness(s, E, U, S):
    """critical 채색들의 포함-극소 rainbow 족 + witness 채색.
    pricing40.crit_families와 같은 집합이어야 한다."""
    witness = {}
    for col in p41.proper_colourings(s, E):
        rain = [I for I in U
                if len({col[v] for v in range(s) if I >> v & 1}) == 3]
        if any(I & ~S == 0 for I in rain):
            continue  # S 안 rainbow 독립집합이 있으면 critical 아님
        mask = 0
        for i, I in enumerate(U):
            if I in rain:
                mask |= 1 << i
        witness.setdefault(mask, list(col))
    fams = sorted(witness, key=lambda mm: (bin(mm).count("1"), mm))
    kept = [mm for mm in fams
            if not any(k != mm and (mm | k) == mm for k in fams)]
    return kept, [witness[mm] for mm in kept]


# ------------------------------------------------- 분기 트리 Farkas
def _lp_point(rows, ub):
    """LP 완화의 feasible 점. infeasible이면 None."""
    n = len(ub)
    A_ub, b_ub, A_eq, b_eq = [], [], [], []
    for coeffs, lo, hi in rows:
        row = lil_matrix((1, n), dtype=float)
        for j, c in coeffs:
            row[0, j] += c
        if lo is not None and lo == hi:
            A_eq.append(row)
            b_eq.append(lo)
        else:
            if hi is not None:
                A_ub.append(row)
                b_ub.append(hi)
            if lo is not None:
                A_ub.append(-row)
                b_ub.append(-lo)
    from scipy.sparse import vstack
    res = linprog(np.zeros(n),
                  A_ub=vstack(A_ub).tocsr() if A_ub else None,
                  b_ub=np.array(b_ub, dtype=float) if b_ub else None,
                  A_eq=vstack(A_eq).tocsr() if A_eq else None,
                  b_eq=np.array(b_eq, dtype=float) if b_eq else None,
                  bounds=[(0, u) for u in ub], method="highs")
    if res.status == 2:
        return None
    assert res.status == 0, res.message
    return res.x


# ------------------------------------------- 빠른 Farkas 추출 (Dixon p-adic)
# farkas41.farkas_certificate의 정확 유리수 Gauss-Jordan은 지지집합이
# 큰 s=9,10 케이스에서 케이스당 수 초가 든다. Farkas LP 자체는
# 0.05초 수준이라, 지지집합 부분계의 정확 해를 Dixon p-adic
# lifting + 유리수 복원으로 구하면 케이스당 0.05~0.5초로 준다.
# 복원 결과는 전체 방정식으로 정확 검증하고, 실패하면 원래
# 추출기로 fallback한다.
import math as _math
from fractions import Fraction as _Fraction


def _pivot_select(Af):
    """열 순서대로 피벗 열 선택 (float 소거). (피벗 행, 피벗 열) 반환."""
    M = Af.copy()
    n1, k = M.shape
    perm = list(range(n1))
    piv_c = []
    r0 = 0
    for cc in range(k):
        if r0 >= n1:
            break
        pr = max(range(r0, n1), key=lambda i: abs(M[i, cc]))
        if abs(M[pr, cc]) < 1e-9:
            continue
        M[[r0, pr]] = M[[pr, r0]]
        perm[r0], perm[pr] = perm[pr], perm[r0]
        piv_c.append(cc)
        factors = M[r0 + 1:, cc] / M[r0, cc]
        M[r0 + 1:] -= factors[:, None] * M[r0]
        r0 += 1
    return perm[:len(piv_c)], piv_c


def _rat_recon(u, P):
    """a/d = u (mod P), |a|, d <= sqrt(P/2)인 유리수 복원."""
    if u == 0:
        return _Fraction(0)
    bound = int(_math.isqrt(P // 2))
    r0, r1 = P, u
    s0, s1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    a, d = r1, s1
    if d < 0:
        a, d = -a, -d
    if d == 0 or d > bound or abs(a) > bound:
        return None
    if (a - d * u) % P != 0:
        return None
    return _Fraction(a, d)


def _solve_dixon(M, b):
    """정사각 정수계 M z = b의 정확 유리수 해 (Dixon lifting).
    실패하면 None."""
    r = len(b)
    for p in (2147483647, 2147483629, 2147483587, 2147483579):
        LU = np.array([[v % p for v in row] for row in M],
                      dtype=np.int64)
        perm = list(range(r))
        ok = True
        for cc in range(r):
            pr = next((i for i in range(cc, r) if LU[i, cc] != 0),
                      None)
            if pr is None:
                ok = False
                break
            if pr != cc:
                LU[[cc, pr]] = LU[[pr, cc]]
                perm[cc], perm[pr] = perm[pr], perm[cc]
            inv = pow(int(LU[cc, cc]), -1, p)
            factors = (LU[cc + 1:, cc] * inv) % p
            LU[cc + 1:, cc] = factors
            if cc + 1 < r:
                LU[cc + 1:, cc + 1:] = (
                    LU[cc + 1:, cc + 1:]
                    - np.outer(factors, LU[cc, cc + 1:])) % p
        if not ok:
            continue
        LUl = LU.tolist()

        def solve_mod(rhs):
            y = [rhs[perm[i]] % p for i in range(r)]
            for i in range(r):
                y[i] = (y[i] - sum(LUl[i][j] * y[j]
                                   for j in range(i))) % p
            x = [0] * r
            for i in reversed(range(r)):
                s = y[i] - sum(LUl[i][j] * x[j]
                               for j in range(i + 1, r))
                x[i] = (s * pow(LUl[i][i], -1, p)) % p
            return x

        Mobj = np.array(M, dtype=object)
        bobj = np.array(b, dtype=object)
        z = np.zeros(r, dtype=object)
        pk = 1
        for K in range(1, 65):
            e = (bobj - Mobj @ z) // pk
            dz = solve_mod([int(v) for v in e])
            z = z + pk * np.array(dz, dtype=object)
            pk *= p
            if K in (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64):
                sol = [_rat_recon(int(v) % pk, pk) for v in z]
                if all(v is not None for v in sol):
                    acc = [sum(_Fraction(M[i][j]) * sol[j]
                               for j in range(r) if M[i][j])
                           for i in range(r)]
                    if all(acc[i] == b[i] for i in range(r)):
                        return sol
        return None
    return None


def _solve_fraction_subsystem(M, b):
    """정사각 정수계 M z = b를 유리수 소거로 정확히 푼다 (Dixon 실패 시)."""
    r = len(b)
    aug = np.empty((r, r + 1), dtype=object)
    for i in range(r):
        for j in range(r):
            aug[i, j] = _Fraction(M[i][j])
        aug[i, r] = _Fraction(b[i])
    for cc in range(r):
        pr = next((i for i in range(cc, r) if aug[i, cc] != 0), None)
        if pr is None:
            return None
        if pr != cc:
            aug[[cc, pr]] = aug[[pr, cc]]
        for i in range(cc + 1, r):
            if aug[i, cc] != 0:
                aug[i] = aug[i] - (aug[i, cc] / aug[cc, cc]) * aug[cc]
    z = [_Fraction(0)] * r
    for i in reversed(range(r)):
        s = aug[i, r] - sum(aug[i, j] * z[j]
                            for j in range(i + 1, r) if aug[i, j] != 0)
        z[i] = s / aug[i, i]
    return z



def farkas_certificate_fast(rows, ub, seed=0):
    """farkas41.farkas_certificate와 같은 반환값. LP feasible이면
    None. Dixon 정확 해법 + 지지집합 축소 목적함수 선택."""
    from scipy.sparse import coo_matrix
    n = len(ub)
    mults = []
    for i, (_c, lo, hi) in enumerate(rows):
        if hi is not None:
            mults.append((0, i, True))
        if lo is not None:
            mults.append((0, i, False))
    for j in range(n):
        mults.append((1, j, True))
        mults.append((1, j, False))
    K = len(mults)
    b = [0] * n + [-1]
    # 열별 희소 항목 (행, 값). 큰 object 행렬을 만들지 않는다.
    col_entries = []
    coo_r, coo_c, coo_v = [], [], []
    for k, (kind, idx, side) in enumerate(mults):
        sgn = 1 if side else -1
        ent = {}
        if kind == 0:
            coeffs, lo, hi = rows[idx]
            for j, c in coeffs:
                ent[j] = ent.get(j, 0) + sgn * c
            ent[n] = ent.get(n, 0) + sgn * (hi if side else lo)
        else:
            ent[idx] = ent.get(idx, 0) + sgn
            ent[n] = ent.get(n, 0) + (ub[idx] if side else 0)
        ent = [(r, v) for r, v in ent.items() if v]
        col_entries.append(ent)
        for r, v in ent:
            coo_r.append(r)
            coo_c.append(k)
            coo_v.append(float(v))
    A = coo_matrix((coo_v, (coo_r, coo_c)),
                   shape=(n + 1, K)).tocsr()
    rng = np.random.default_rng(seed)
    bound_w = np.where(np.array([mk[0] == 1 for mk in mults]),
                       10.0, 1.0)
    for attempt in range(12):
        # 지지집합이 크면 경계 승수를 벌점 주는 목적함수가 훨씬
        # 희소한 인증서를 주는 경우가 있다 (s10 a7: 612 -> 175).
        # 반대로 나빠지는 경우도 있어, 큰 시스템은 bound 목적함수
        # 먼저 풀고 지지집합이 여전히 크면 ones도 풀어 비교한다.
        if attempt == 0:
            objs = [bound_w, np.ones(K)] if n > 300 else \
                [np.ones(K), bound_w]
        else:
            objs = [bound_w * rng.uniform(0.5, 1.5, K),
                    rng.uniform(0.5, 1.5, K)]
        best = None
        for obj in objs:
            res = linprog(obj, A_eq=A,
                          b_eq=np.array(b, dtype=float),
                          bounds=(0, None), method="highs")
            if res.status == 2:
                return None
            assert res.status == 0, res.message
            cols_try = [k for k in range(K) if res.x[k] > 1e-9]
            if best is None or len(cols_try) < len(best):
                best = cols_try
            if len(best) <= 250:
                break
        cols = best
        Af = np.zeros((n + 1, len(cols)))
        for ci, kk in enumerate(cols):
            for r, v in col_entries[kk]:
                Af[r, ci] = float(v)
        piv_r, piv_c = _pivot_select(Af)
        col_dicts = [dict(col_entries[cols[cc]]) for cc in piv_c]
        M = [[col_dicts[j].get(rr, 0) for j in range(len(piv_c))]
             for rr in piv_r]
        bb = [b[rr] for rr in piv_r]
        sol = _solve_dixon(M, bb) if M else None
        if sol is None and M:
            sol = _solve_fraction_subsystem(M, bb)
        if sol is None:
            continue
        z = [_Fraction(0)] * len(cols)
        for j, cc in enumerate(piv_c):
            z[cc] = sol[j]
        if any(v < 0 for v in z):
            continue
        acc = [_Fraction(0)] * (n + 1)
        for zz, kk in zip(z, cols):
            if zz:
                for r, v in col_entries[kk]:
                    acc[r] += zz * v
        if not all(acc[i] == b[i] for i in range(n + 1)):
            continue
        from math import gcd
        den = 1
        for v in z:
            den = den * v.denominator // gcd(den, v.denominator)
        cert, bcert = [], []
        for c, k in enumerate(cols):
            mult = int(z[c] * den)
            if mult == 0:
                continue
            kind, idx, side = mults[k]
            (cert if kind == 0 else bcert).append([idx, side, mult])
        return cert, bcert, den
    raise RuntimeError('Farkas extraction failed (fast path)')


def _lp_system(rows, ub):
    """행 목록을 희소 LP (A_ub, b_ub, A_eq, b_eq)로 한 번만 변환.
    분기는 변수 경계(bounds)로 표현하므로 노드마다 재사용한다."""
    n = len(ub)
    A_ub, b_ub, A_eq, b_eq = [], [], [], []
    for coeffs, lo, hi in rows:
        row = lil_matrix((1, n), dtype=float)
        for j, c in coeffs:
            row[0, j] += c
        if lo is not None and lo == hi:
            A_eq.append(row)
            b_eq.append(lo)
        else:
            if hi is not None:
                A_ub.append(row)
                b_ub.append(hi)
            if lo is not None:
                A_ub.append(-row)
                b_ub.append(-lo)
    from scipy.sparse import vstack
    return (vstack(A_ub).tocsr() if A_ub else None,
            np.array(b_ub, dtype=float) if b_ub else None,
            vstack(A_eq).tocsr() if A_eq else None,
            np.array(b_eq, dtype=float) if b_eq else None)


def _branch_paths(system, ub, m, obj, max_nodes):
    """목적함수 obj로 LP 꼭짓점을 고르며 B→P→A 블록 순으로
    가장 분수인 변수부터 분기한다. 잎 경로 목록
    [[[j, lo|None, hi|None], ...], ...] 반환, 노드 상한을
    넘으면 None.

    2026-12-21 확인: s8 희소 모델(723/730)은 단순 변수 분기가
    폭발하지만(730 노드 4,000 초과), B 블록 우선 분기만으로
    730이 잎 17개, 여기에 목적함수 선택(A 무게 최대화 등)으로
    꼭짓점을 잘 고르면 723 전 케이스 잎 11개 이하, 730 잎
    8개로 닫힌다. 절단면(CG)은 필요 없었다. 목적함수는
    꼭짓점 선택용일 뿐 잎의 LP infeasibility와 무관하다."""
    import math
    A_ub, b_ub, A_eq, b_eq = system
    n = len(ub)
    # 블록 우선순위: B(m..2m), P(2m..3m), A(0..m), 나머지
    def block_rank(j):
        if m <= j < 2 * m:
            return 0
        if 2 * m <= j < 3 * m:
            return 1
        if j < m:
            return 2
        return 3
    leaves = []
    stack = [([(0, u) for u in ub], [])]
    nodes = 0
    while stack:
        bnds, path = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            return None
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq,
                      b_eq=b_eq, bounds=bnds, method="highs")
        if res.status == 2:
            leaves.append(path)
            continue
        assert res.status == 0, res.message
        x = res.x
        frac = [j for j in range(n)
                if abs(x[j] - round(x[j])) > 1e-6]
        if not frac:
            raise RuntimeError(
                f"integral LP point: case is MILP-feasible {x}")
        def fractionality(j):
            f = x[j] - math.floor(x[j])
            return min(f, 1 - f)
        j = max(frac, key=lambda jj: (-block_rank(jj),
                                      fractionality(jj)))
        v = x[j]
        lo_b, hi_b = math.floor(v), math.ceil(v)
        for nb, step in [((bnds[j][0], lo_b), [j, None, lo_b]),
                         ((hi_b, bnds[j][1]), [j, hi_b, None])]:
            bnds2 = list(bnds)
            bnds2[j] = nb
            stack.append((bnds2, path + [step]))
    return leaves


def _objective_portfolio(n, m, sz, seed):
    """꼭짓점 선택용 목적함수 목록 (성공률 높은 순, 2026-12-21
    모델 723/730 실험 기준). sz는 독립집합 크기 목록."""
    sz = np.array(sz, dtype=float)
    objs = []
    o = np.zeros(n); o[:m] = -sz; objs.append(o)          # A 무게 최대
    o = np.zeros(n); o[2 * m:3 * m] = -1; objs.append(o)  # |P| 최대
    objs.append(np.ones(n))                               # 합 최소
    o = np.zeros(n); o[:m] = sz; o[m:2 * m] = sz
    objs.append(o)                                        # A+B 무게 최소
    objs.append(np.zeros(n))                              # 무목적
    o = np.zeros(n); o[m:2 * m] = 1; objs.append(o)       # |B| 최소
    objs.append(-np.ones(n))                              # 합 최대
    o = np.zeros(n); o[m:2 * m] = -1; objs.append(o)      # |B| 최대
    o = np.zeros(n); o[:m] = -sz; o[m:2 * m] = -sz
    objs.append(o)                                        # A+B 무게 최대
    rng = np.random.default_rng(seed)
    for _ in range(6):
        objs.append(rng.uniform(-1, 1, n))
    return objs


def farkas_leaves(rows, ub, seed=0, max_nodes=4000, m=None, sz=None):
    """잎 목록 [{path: [[j, lo|None, hi|None], ...], cert, bcert}].
    LP infeasible이면 잎 하나(path=[]). feasible이면 목적함수
    포트폴리오 × B→P→A 블록 우선 분기로 작은 트리를 찾고
    잎마다 Farkas 인증서를 붙인다. 정수점이 나오면 MILP
    feasible이므로 예외."""
    n = len(ub)
    if m is None:
        m = n // 3
    if sz is None:
        sz = [1] * m
    system = _lp_system(rows, ub)
    objs = _objective_portfolio(n, m, sz, seed)
    paths = None
    # 작은 트리부터: 노드 상한을 단계적으로 올려 포트폴리오 재시도
    for cap in (41, 121, 401, max_nodes):
        for obj in objs:
            paths = _branch_paths(system, ub, m, obj, cap)
            if paths is not None:
                break
        if paths is not None:
            break
    assert paths is not None, "branch tree too big for all objectives"
    leaves = []
    for li, path in enumerate(paths):
        rows2 = rows + [([(j, 1)], lo, hi) for j, lo, hi in path]
        out = None
        for attempt in range(4):
            try:
                out = farkas_certificate_fast(
                    rows2, ub, seed=seed + 7919 * li + 104729 * attempt)
                break
            except RuntimeError:
                continue
        if out is None:
            # fast path가 정확 복원에 실패한 잎: 원래 추출기로 fallback
            out = f41.farkas_certificate(rows2, ub, seed=seed + li)
        assert out is not None, "leaf LP feasible but tree said infeasible"
        cert, bcert, den = out
        assert f41.check_certificate(rows2, ub, cert, bcert)
        leaves.append({"path": path, "cert": cert, "bcert": bcert,
                       "den": den})
    return leaves


# ------------------------------------------------------------ 추출
_CACHE = {}


def _model_data(model):
    key = (model["s"], tuple(tuple(x) for x in model["edges"]))
    if key not in _CACHE:
        s, E = model["s"], [tuple(x) for x in model["edges"]]
        U = p.indep(s, E)
        fams, witnesses = f41.rainbow_families_with_witness(s, E, U)
        _CACHE[key] = {"U": U, "fams": fams, "witnesses": witnesses,
                       "crit": {}}
    return _CACHE[key]


def _extract_work(task):
    mi, ci, model, case = task
    s, E = model["s"], [tuple(x) for x in model["edges"]]
    data = _model_data(model)
    crit_fams = crit_wit = None
    if case["kind"] == "gen":
        S = case["S"]
        if S not in data["crit"]:
            data["crit"][S] = crit_families_with_witness(
                s, E, data["U"], S)
        crit_fams, crit_wit = data["crit"][S]
        rows, ub, _ = general_rows(
            s, E, data["fams"], crit_fams, case["t"], S,
            case["Wprime"], case["capA"], case["capB"])
    else:
        rows, ub, _ = f41.structured_rows(
            s, E, data["fams"], case["t"], case["S"], case["Wprime"],
            case["Fprime"], case["exc"], case["capA"], case["capB"])
    try:
        leaves = farkas_leaves(
            rows, ub, seed=100003 * mi + ci, m=len(data["U"]),
            sz=[p.w(I) for I in data["U"]])
    except Exception as ex:
        raise RuntimeError(
            f"model {mi} ({model['name']} e={model['e']}) case {ci} "
            f"{case}: {ex}") from ex
    return mi, ci, {"fams": data["fams"], "witnesses": data["witnesses"],
                    "crit_fams": crit_fams, "crit_witnesses": crit_wit,
                    "leaves": leaves, "nrows": len(rows),
                    "nvars": len(ub), "m": len(data["U"])}


def _expand_gen_cases(model):
    """gen 케이스를 enum F' 케이스들로 펼친다. gen 인코딩은 LP
    완화가 feasible이라 분기가 폭발하지만, 펼친 enum 케이스는
    대부분 잎 하나로 닫힌다 (모델 434에서 확인)."""
    if not any(c["kind"] == "gen" for c in model["cases"]):
        return
    s, E = model["s"], [tuple(x) for x in model["edges"]]
    ell = int(model["name"].split()[1][1:])
    U = p.indep(s, E)
    rd = p40.FastRainbow(s, E, U)
    cases = []
    for c in model["cases"]:
        if c["kind"] != "gen":
            cases.append(c)
            continue
        fc = p40.fprime_cases(s, U, rd, c["S"], c["Wprime"] - c["t"])
        assert fc is not None, f"gen case with slack>2: {c}"
        for F, exc in p40.stabiliser_orbits(ell, s, E, c["S"], fc):
            cases.append({"kind": "enum", "t": c["t"], "S": c["S"],
                          "Wprime": c["Wprime"], "Fprime": list(F),
                          "exc": list(exc), "capA": c["capA"],
                          "capB": c["capB"], "expanded_from_gen": True})
    model["cases"] = cases


def _extract_model_work(task):
    mi, model = task
    _expand_gen_cases(model)
    for ci, case in enumerate(model["cases"]):
        _mi, _ci, out = _extract_work((mi, ci, model, case))
        case["leaves"] = out["leaves"]
        case["nrows"] = out["nrows"]
        case["nvars"] = out["nvars"]
        if out["crit_fams"] is not None:
            case["crit_fams"] = out["crit_fams"]
            case["crit_witnesses"] = out["crit_witnesses"]
        model["fams"] = out["fams"]
        model["witnesses"] = out["witnesses"]
        model["m"] = out["m"]
    return mi, model


def extract(models, jobs, limit_models=None, defer=()):
    """모델 단위로 추출해 farkas40_cases.jsonl에 append한다.
    재실행하면 이미 끝난 모델은 건너뛴다 (체크포인트). 어려운
    모델 하나가 다른 모델의 체크포인트를 막지 않도록 모델이
    끝나는 대로 기록한다."""
    t0 = time.time()
    if limit_models:
        models = models[:limit_models]
    done = {}
    if os.path.exists(CASES_JSONL):
        with open(CASES_JSONL) as f:
            for line in f:
                rec = json.loads(line)
                done[rec["index"]] = rec["model"]
    todo = [mi for mi in range(len(models)) if mi not in done]
    # 어려운 모델(defer)은 뒤로 미뤄 체크포인트가 먼저 쌓이게 한다.
    todo.sort(key=lambda mi: mi in defer)
    print(f"extract: {len(models)} models, {len(done)} already done, "
          f"{len(todo)} to do, "
          f"{sum(len(models[mi]['cases']) for mi in todo)} cases",
          flush=True)
    stats = Counter()
    maxsupp = maxleaves = 0
    with Pool(jobs) as pool:
        tasks = [(mi, models[mi]) for mi in todo]
        for mi, model in pool.imap_unordered(_extract_model_work, tasks):
            with open(CASES_JSONL, "a") as f:
                f.write(json.dumps({"index": mi, "model": model}) + "\n")
            done[mi] = model
            for case in model["cases"]:
                stats["cases"] += 1
                stats["leaves"] += len(case["leaves"])
                if len(case["leaves"]) > 1:
                    stats["branched"] += 1
                maxleaves = max(maxleaves, len(case["leaves"]))
                maxsupp = max(maxsupp, max(
                    len(l["cert"]) + len(l["bcert"])
                    for l in case["leaves"]))
            print(f"  model {mi} done ({model['name']} e={model['e']} "
                  f"cases={len(model['cases'])}); "
                  f"models {len(done)}/{len(models)} {dict(stats)} "
                  f"maxleaves={maxleaves} maxsupport={maxsupp} "
                  f"[{time.time()-t0:.0f}s]", flush=True)
    models = [done[mi] for mi in range(len(models))]
    total_cases = sum(len(m["cases"]) for m in models)
    total_leaves = sum(len(c["leaves"]) for m in models
                       for c in m["cases"])
    branched = sum(1 for m in models for c in m["cases"]
                   if len(c["leaves"]) > 1)
    print(f"extracted all: {len(models)} models, {total_cases} cases, "
          f"{total_leaves} leaves, {branched} branched cases "
          f"[{time.time()-t0:.0f}s]", flush=True)
    with open(CASES_JSON, "w") as f:
        json.dump({"models": models}, f)
    print(f"wrote {CASES_JSON} "
          f"({os.path.getsize(CASES_JSON)//1024} KiB)", flush=True)
    return models


# ------------------------------------------------------------ Lean 생성
def emit_lean(models, out_dir, cases_per_file):
    """잎 단위 배치 파일 생성 (farkas_emit 공용)."""
    import farkas_emit
    return farkas_emit.emit_batches(
        models, out_dir, "Erdos1011Farkas40", "erdos1011F40",
        cases_per_file=cases_per_file, source_script="farkas40.py")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", choices=["enumerate", "extract", "emit",
                                      "all"])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--limit-models", type=int, default=None)
    ap.add_argument("--defer", default="",
                    help="쉼표 구분 모델 인덱스: 추출 순서 뒤로 미룸")
    ap.add_argument("--cases-per-file", type=int, default=48)
    ap.add_argument("--out-dir", default=None)
    args = ap.parse_args()
    models = None
    if args.stage in ("enumerate", "all"):
        models = enumerate_models(args.jobs)
    if args.stage in ("extract", "all"):
        if models is None:
            models = json.load(open(MODELS_JSON))["models"]
        models = extract(models, args.jobs, args.limit_models,
                         defer={int(x) for x in args.defer.split(",") if x})
    if args.stage in ("emit", "all"):
        if models is None:
            if os.path.exists(CASES_JSON):
                models = json.load(open(CASES_JSON))["models"]
            else:
                recs = [json.loads(line)
                        for line in open(CASES_JSONL)]
                # 배치 구성이 재emit 때 바뀌지 않도록 0부터 연속된
                # prefix만 emit한다 (어려운 모델이 중간에 비어 있을
                # 수 있음).
                by_index = {r["index"]: r["model"] for r in recs}
                models = []
                mi = 0
                while mi in by_index:
                    by_index[mi]["_index"] = mi
                    models.append(by_index[mi])
                    mi += 1
                if len(models) < len(by_index):
                    print(f"emit: prefix {len(models)} models "
                          f"({len(by_index)} done, gap at {mi})")
        for model in models:
            for ci, case in enumerate(model["cases"]):
                case["index"] = ci
        out_dir = args.out_dir or os.path.join(HERE, "..", "..",
                                               "ProofLab")
        modules = emit_lean(models, out_dir, args.cases_per_file)
        print(f"emitted {len(modules)} Lean files")
        with open(os.path.join(HERE, "farkas40_modules.txt"), "w") as f:
            f.write("\n".join(modules) + "\n")


if __name__ == "__main__":
    main()
