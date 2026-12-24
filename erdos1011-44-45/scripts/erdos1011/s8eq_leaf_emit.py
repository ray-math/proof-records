#!/usr/bin/env python3
"""Erdos #1011 s=8 등호 구조: Lean 행 목록 기준 잎 인증서 재생성.

배경 (notes/erdos1011.md 후속 절들): s8eq42.py nocap 시스템은
MILP infeasible(잎 합 209개, full Sigma exc=0 행 제거 후)이지만
Lean 행 목록(erdos1011S8EqRows, ProofLab/Erdos1011S8EqRows.lean)과
두 군데 다르다.
  1. base 행: Python build_lp는 J 내부 간선 변수를 ub=0으로
     처리하지만 Lean erdos1011LPRows는 J 독립 행 6개를 명시한다
     (lp43_42.build_rows_code가 Lean 순서 미러).
  2. full 타입 Sigma exc=0 행은 무효라 Lean 행에 없다
     (q critical 행은 full에서도 유지, 이 타입들은 0개).
그래서 잎 인증서는 Lean 행 목록 기준으로 재생성해야 한다.
이 스크립트가 그 재생성 + 공유형 emit을 맡는다.

행 미러: lean_rows()는 erdos1011S8EqRows 정의를 순서까지 옮긴
것이다 (base는 lp43_42.build_rows_code 재사용). 타입별 행 수는
노트 기록 2379/2349/1487/2151/1388과 대조한다 (check 모드).

변수 코드 (Lean과 동일): x=10i+j, k=100+I, f=1124+I,
a=2148+I, b=2404+I, p=2660+I, exc=2916+I, q=3172+I (I는
alpha-cap universe 원소). ub는 코드 <3428, exc 블록만 smax,
나머지 1 (erdos1011S8EqUb). LP에서는 행에 등장하는 코드만
압축해 쓰고 인증서에서 원래 코드로 되돌린다.

분기: x -> B -> P -> A -> q 순 의미 변수 우선
(s8eq42._branch_paths_eq와 같은 우선순위, 코드 블록 기준).
k/f/exc는 분기하지 않는다. 목적함수는 x 합 최대를 먼저 시도하고
포트폴리오로 fallback한다. 잎마다 farkas40.farkas_certificate_fast
로 Farkas 인증서를 추출하고 farkas41.check_certificate로 정확
검증한다. cert는 행 인덱스(행 목록+분기 행) 오름차순,
bcert는 변수 코드 오름차순으로 정렬한다 (Lean
erdos1011FarkasCheckTree 요구사항).

emit 구조 (행 공유/분할, 리터럴 decide OOM 대응):
  Erdos1011S8Eq{Type}RowsChunk{k}.lean
      리터럴 행 청크 (기본 200행/모듈). 행 생성식 평가를
      잎마다 반복하지 않기 위해 행을 리터럴로 공유한다.
  Erdos1011S8Eq{Type}RowsEq.lean
      청크 append 정의 + erdos1011S8EqRows ... 와 같다는
      decide +kernel 등식 1회 (타입당 한 번만 행 생성 평가).
  Erdos1011S8Eq{Type}Leaves{p}.lean
      잎 정리들. 파일당 잎 상한 + cert 리터럴 바이트 상한으로
      적응형 분할 (farkas40 공유형과 같은 방식). 잎 정리는
      hrows/hidx를 rows_eq로 리터럴 행에 옮긴 뒤
      erdos1011_s8eq_leaf_infeasible_rows
      (ProofLab/Erdos1011S8EqLeaf.lean)로 닫는다.
모듈 목록은 out-dir/s8eq_shared_modules.txt에 쓴다.
ProofLab.lean 등록은 하지 않는다 (빌드 검증 후 수동).

주의: emit된 파일은 빌드 검증 전까지 미검증이다. 특히
rows_eq decide(행 생성 평가 1회)와 잎 decide(리터럴 행 1388~2379개
+ ub 3428개 fold)가 메모리 안에 드는지는 경합 없는 환경에서
모듈 하나씩 확인해야 한다.

사용법:
  python3 s8eq_leaf_emit.py check [타입...]
      행 수/그룹 수/Wcap 최소 행 값/궤도 정보만 출력 (LP 없음).
  python3 s8eq_leaf_emit.py leaves [타입...]
      분기 잎 수 + Farkas 추출/검증까지 (파일 안 씀).
  python3 s8eq_leaf_emit.py emit --out-dir DIR [타입...]
      leaves + Lean 파일 생성. 기존 Erdos1011S8Eq*Rows/Leaves
      파일이 있으면 --force 없이는 거부한다.
"""
import argparse
import glob
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lp43_42 as L

# (이름, ell, alpha, R, J, t, W)  allow=40, emax=13 고정 (n=42 기준)
TYPES = [
    ("l5_127", 5, 5, 127, 101, 2, 34),
    ("l5_253", 5, 5, 253, 101, 2, 31),
    ("l7_247", 7, 4, 247, 149, 2, 30),
    ("l5_255", 5, 5, 255, 101, 1, 30),
    ("l7_255", 7, 4, 255, 149, 1, 29),
]
ALLOW, EMAX = 40, 13
EXPECTED_ROWS = {"l5_127": 2379, "l5_253": 2349, "l7_247": 1487,
                 "l5_255": 2151, "l7_255": 1388}
EXPECTED_MINROW = {"l5_127": 68, "l5_253": 62, "l7_247": 60,
                   "l5_255": 60, "l7_255": 58}
ROWS_PER_CHUNK = 200
CERT_BYTES_PER_FILE = 96 * 1024
LEAVES_PER_FILE = 8


def smax_of(W):
    """exc 상한. Semantic erdos1011_s8eq_exc_le의
    W+emax <= allow+1+smax를 등호로 맞춘 값."""
    return W + EMAX - (ALLOW + 1)


def w(m):
    return bin(m).count("1")


def residue(R, J, a, b, I):
    """Lean erdos1011Residue R J a b I."""
    if not I & R:
        return 0
    outside = R ^ (R & J)
    return max(0, 2 * w(I) - (a * w(I & outside)
                              + (b if I & J else 0)))


def row_value(U, R, J, a, b):
    """Lean erdos1011Row U R J a b."""
    outside = R ^ (R & J)
    return (w(J) * (b + a * w(outside))
            + sum(residue(R, J, a, b, I) for I in U))


def lean_eq_rows(ell, alpha, R, J, W, smax):
    """erdos1011S8EqEqRows 미러. (그룹별 행 목록 dict, U, cand)."""
    U = L.univ(8, ell, alpha)
    cand = [(i, j) for i in range(8) for j in range(i + 1, 8)
            if (i, j) not in set(L.cycle_edges(ell))]
    M = len(U)
    sz = {I: w(I) for I in U}
    inter = {I: [K for K in U if I & K] for I in U}
    sub_r = lambda K: K & (~R & 255) == 0
    A = lambda I: 2148 + I
    B = lambda I: 2404 + I
    P = lambda I: 2660 + I
    EXC = lambda I: 2916 + I
    Q = lambda I: 3172 + I
    groups = {}

    groups["ak"] = [r for I in U for r in
                    [([(A(I), 1), (100 + I, 1)], None, 1),
                     ([(B(I), 1), (100 + I, 1)], None, 1)]]
    groups["dc"] = [r for I in U for r in
                    [([(A(I), sz[I])]
                      + [(B(K), -1) for K in inter[I]], None, 0),
                     ([(B(I), sz[I])]
                      + [(A(K), -1) for K in inter[I]], None, 0)]]
    groups["cov"] = [r for v in range(8) for r in
                     [([(A(I), 1) for I in U if I >> v & 1], 1, None),
                      ([(B(I), 1) for I in U if I >> v & 1], 1, None)]]
    cols = L.colourings(8, ell)
    rain_of = {col: [I for I in U
                     if len({col[v] for v in range(8)
                             if I >> v & 1}) == 3] for col in cols}
    mono_of = {col: [(10 * e[0] + e[1], 1) for e in cand
                     if col[e[0]] == col[e[1]]] for col in cols}
    groups["rainAB"] = [r for col in cols if rain_of[col] for r in
                        [(mono_of[col]
                          + [(A(I), 1) for I in rain_of[col]], 1, None),
                         (mono_of[col]
                          + [(B(I), 1) for I in rain_of[col]], 1, None)]]
    groups["Psub"] = [([(P(I), 1), (A(I), -1)], None, 0) for I in U]
    groups["Pdom"] = [([(P(I), 1) for I in inter[K]]
                       + [(B(K), -sz[K])], 0, None) for K in U]
    groups["Pmin"] = [([(B(K), 1) for K in U
                         if I & K and sub_r(K)]
                       + [(P(I), -1)], 0, None) for I in U]
    groups["BcovR"] = [([(B(K), 1) for K in U
                          if sub_r(K) and K >> v & 1], 1, None)
                       for v in range(8) if R >> v & 1]
    exc = []
    for K in U:
        hits = [(P(I), -1) for I in inter[K]]
        exc += [([(EXC(K), 1)] + hits + [(B(K), -M)],
                 -sz[K] - M, None),
                ([(EXC(K), 1)] + hits + [(B(K), sz[K] + M)],
                 None, M),
                ([(EXC(K), 1), (Q(K), -max(smax, 1))], None, 0),
                ([(Q(K), 1), (EXC(K), -1)], None, 0),
                ([(Q(K), 1), (B(K), -1)], None, 0)]
        if not sub_r(K):
            exc.append(([(Q(K), 1), (B(K), -1)], 0, None))
    groups["exc"] = exc
    groups["qcov"] = [([(Q(K), 1) for K in U if K >> v & 1], 1, None)
                      for v in range(8) if not R >> v & 1]
    groups["qcrit"] = [(mono_of[col]
                        + [(Q(I), 1) for I in rain_of[col]], 1, None)
                       for col in cols
                       if not any(sub_r(I) for I in rain_of[col])]
    groups["surplus_bJ_Wcap"] = [
        ([(P(I), sz[I]) for I in U]
         + [(EXC(K), -1) for K in U]
         + [(10 * e[0] + e[1], 1) for e in cand],
         ALLOW + 1 - ell, None),
        ([(B(J), 1)], 1, 1),
        ([(P(I), sz[I]) for I in U], None, W),
    ]
    groups["singcap"] = [([(P(I), 1) for I in U if I >> v & 1],
                           None, sz[J])
                          for v in range(8)
                          if R >> v & 1 and not J >> v & 1]
    vals = {(a, b): row_value(U, R, J, a, b)
            for a in range(11) for b in range(21)}
    best = min(vals.values())
    groups["priceW"] = [
        ([(P(I), 2 * sz[I]) for I in U]
         + [(100 + I, residue(R, J, a, b, I)) for I in U
            if residue(R, J, a, b, I)],
         None, vals[(a, b)])
        for a in range(11) for b in range(21)
        if vals[(a, b)] <= best + 6]
    order = ["ak", "dc", "cov", "rainAB", "Psub", "Pdom", "Pmin",
             "BcovR", "exc", "qcov", "qcrit", "surplus_bJ_Wcap",
             "singcap", "priceW"]
    return [r for g in order for r in groups[g]], groups, U, cand, vals


def lean_rows(ell, alpha, R, J, t, W):
    """erdos1011S8EqRows ell alpha ALLOW EMAX R J t W smax 전체 행.
    (rows, ub_dict, info) 반환. ub_dict는 코드->상한 (등장 코드만)."""
    smax = smax_of(W)
    base, _ub = L.build_rows_code(8, ell, alpha, ALLOW, EMAX, None,
                                 R, J, t)
    eq, groups, U, cand, vals = lean_eq_rows(ell, alpha, R, J, W, smax)
    rows = base + eq
    codes = sorted({j for coeffs, _lo, _hi in rows for j, _c in coeffs})
    ub = {j: (smax if 2916 <= j < 3172 else 1) for j in codes}
    info = dict(smax=smax, base=len(base), groups={
        g: len(rs) for g, rs in groups.items()},
        U=len(U), cand=len(cand), codes=len(codes),
        minrow=min(vals.values()),
        argmin=min(vals, key=lambda ab: vals[ab]),
        priceW_prices=len(groups["priceW"]))
    return rows, ub, info


def check_type(name, ell, alpha, R, J, t, W):
    rows, ub, info = lean_rows(ell, alpha, R, J, t, W)
    perms = L.perms(8, ell)
    orbit = {(L.apply_perm(R, p), L.apply_perm(J, p)) for p in perms}
    ok_rows = len(rows) == EXPECTED_ROWS[name]
    ok_min = info["minrow"] == EXPECTED_MINROW[name]
    ok_wcap = info["minrow"] <= 2 * W + 1
    print(f"{name}: ell{ell} alpha{alpha} R{R} J{J} t{t} W{W} "
          f"smax{info['smax']} |U|{info['U']} cand{info['cand']} "
          f"codes{info['codes']}")
    print(f"  rows {len(rows)} (기대 {EXPECTED_ROWS[name]}, "
          f"{'OK' if ok_rows else '불일치'}) base{info['base']} "
          f"groups{info['groups']}")
    print(f"  Wcap: 최소 행 값 {info['minrow']} at a,b="
          f"{info['argmin']} (기대 {EXPECTED_MINROW[name]}, "
          f"{'OK' if ok_min else '불일치'}), 2W+1={2 * W + 1}, "
          f"존재 {'OK' if ok_wcap else '실패'}, "
          f"priceW 가격 {info['priceW_prices']}개")
    print(f"  궤도 크기 {len(orbit)}, 궤도 최소원 {min(orbit)}, "
          f"J⊆R {J & ~R == 0}, |R|{w(R)} |J|{w(J)}")
    assert ok_rows and ok_min and ok_wcap
    return rows, ub, info


def _rank(code):
    if code < 100:
        return 0          # x
    if 2404 <= code < 2660:
        return 1          # B
    if 2660 <= code < 2916:
        return 2          # P
    if 2148 <= code < 2404:
        return 3          # A
    if 3172 <= code < 3428:
        return 4          # q
    return 9              # k/f/exc: 분기 안 함


def branch_paths(rows_c, ub_c, codes, obj, max_nodes):
    """s8eq42._branch_paths_eq의 코드 블록 버전.
    rows_c/ub_c/obj는 압축 인덱스 기준, codes는 압축->원래 코드."""
    import math

    import farkas40 as f40
    from scipy.optimize import linprog
    system = f40._lp_system(rows_c, ub_c)
    A_ub, b_ub, A_eq, b_eq = system
    leaves, stack, nodes = [], [([(0, u) for u in ub_c], [])], 0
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
        frac = [j for j in range(len(ub_c)) if _rank(codes[j]) < 9
                and abs(x[j] - round(x[j])) > 1e-6]
        if not frac:
            frac = [j for j in range(len(ub_c))
                    if abs(x[j] - round(x[j])) > 1e-6]
        if not frac:
            raise RuntimeError("integral LP point: MILP feasible")

        def fractionality(j):
            f = x[j] - math.floor(x[j])
            return min(f, 1 - f)

        j = max(frac, key=lambda jj: (-_rank(codes[jj]),
                                      fractionality(jj)))
        lo_b, hi_b = math.floor(x[j]), math.ceil(x[j])
        for nb, step in [((bnds[j][0], lo_b), [j, None, lo_b]),
                         ((hi_b, bnds[j][1]), [j, hi_b, None])]:
            bnds2 = list(bnds)
            bnds2[j] = nb
            stack.append((bnds2, path + [step]))
    return leaves


def objectives(codes, seed=0):
    """목적함수 포트폴리오 (x 합 최대 우선, 노트 기록 기준)."""
    import numpy as np
    n = len(codes)
    blocks = {r: [j for j, c in enumerate(codes) if _rank(c) == r]
              for r in range(5)}
    objs = []
    for r, sgn in [(0, -1), (0, 1), (1, -1), (1, 1), (2, -1),
                   (3, -1), (4, -1), (4, 1)]:
        o = np.zeros(n)
        o[blocks[r]] = sgn
        objs.append(o)
    objs.append(np.zeros(n))
    rng = np.random.default_rng(seed)
    for _ in range(4):
        objs.append(rng.uniform(-1, 1, n))
    return objs


def extract_leaves(name, ell, alpha, R, J, t, W, max_nodes=2000):
    """분기 + 잎별 Farkas 추출/정확 검증.
    잎 dict 목록 (path/cert/bcert는 Lean 코드 기준) 반환."""
    import farkas40 as f40
    import farkas41 as f41
    rows, ub, info = lean_rows(ell, alpha, R, J, t, W)
    codes = sorted(ub)
    comp = {c: i for i, c in enumerate(codes)}
    rows_c = [([(comp[j], c) for j, c in coeffs], lo, hi)
              for coeffs, lo, hi in rows]
    ub_c = [ub[c] for c in codes]
    paths = None
    for cap in (161, 641, max_nodes):
        for oi, obj in enumerate(objectives(codes, seed=R * 10 + J)):
            t0 = time.time()
            paths = branch_paths(rows_c, ub_c, codes, obj, cap)
            if paths is not None:
                print(f"{name}: 잎 {len(paths)}개 (목적함수 {oi}, "
                      f"노드 상한 {cap}, 최대 깊이 "
                      f"{max(len(p) for p in paths)}, "
                      f"{time.time() - t0:.1f}s)", flush=True)
                break
        if paths is not None:
            break
    assert paths is not None, f"{name}: 분기 트리 너무 큼"
    leaves = []
    for li, path in enumerate(paths):
        rows2 = rows_c + [([(j, 1)], lo, hi) for j, lo, hi in path]
        out = None
        for attempt in range(4):
            try:
                out = f40.farkas_certificate_fast(
                    rows2, ub_c,
                    seed=R * 1000 + J + 7919 * li + 104729 * attempt)
                break
            except RuntimeError:
                continue
        if out is None:
            out = f41.farkas_certificate(rows2, ub_c, seed=li)
        assert out is not None, f"{name} leaf{li}: LP feasible?"
        cert, bcert, den = out
        assert f41.check_certificate(rows2, ub_c, cert, bcert), \
            f"{name} leaf{li}: 인증서 검증 실패"
        leaves.append({
            "path": [[codes[j], lo, hi] for j, lo, hi in path],
            "cert": sorted([list(e) for e in cert],
                           key=lambda e: (e[0], e[1])),
            "bcert": sorted([[codes[j], side, mult]
                             for j, side, mult in bcert],
                            key=lambda e: (e[0], e[1])),
            "den": den,
        })
        if (li + 1) % 20 == 0:
            print(f"  {name}: 잎 {li + 1}/{len(paths)} 추출", flush=True)
    supp = [len(lf["cert"]) + len(lf["bcert"]) for lf in leaves]
    print(f"{name}: 잎 {len(leaves)}개 전부 인증서 검증 OK, "
          f"지지집합 {min(supp)}..{max(supp)} (평균 "
          f"{sum(supp) / len(supp):.0f})", flush=True)
    return leaves


# ------------------------------------------------------------ emit

def lean_row(row):
    coeffs, lo, hi = row
    cs = "[" + ", ".join(f"({j}, ({c} : Int))" for j, c in coeffs) + "]"
    los = "none" if lo is None else f"some ({lo} : Int)"
    his = "none" if hi is None else f"some ({hi} : Int)"
    return f"⟨{cs}, {los}, {his}⟩"


def lean_cert(xs):
    return "[" + ", ".join(
        f"({i}, {str(side).lower()}, {m})" for i, side, m in xs) + "]"


def lean_branch(path):
    return "[" + ", ".join(
        lean_row(([(j, 1)], lo, hi)) for j, lo, hi in path) + "]"


def type_tag(name):
    return name.replace("_", "").capitalize()  # l5_127 -> L5127


def emit_type(out_dir, name, ell, alpha, R, J, t, W, leaves):
    """타입 하나의 RowsChunk/RowsEq/Leaves 모듈들을 쓰고 목록 반환."""
    tag = type_tag(name)
    pre = f"erdos1011S8Eq{tag}"
    smax = smax_of(W)
    rows, _ub, _info = lean_rows(ell, alpha, R, J, t, W)
    modules = []

    def write(mod, imports, lines):
        with open(os.path.join(out_dir, mod + ".lean"), "w") as f:
            f.write("\n".join(
                [f"import {m}" for m in imports] + [""] + lines) + "\n")
        modules.append(mod)
        return mod

    chunks = [rows[i:i + ROWS_PER_CHUNK]
              for i in range(0, len(rows), ROWS_PER_CHUNK)]
    chunk_mods = []
    for k, chunk in enumerate(chunks):
        lines = [f"/- 자동 생성 (s8eq_leaf_emit.py): {name} 리터럴 행 "
                 f"청크 {k} ({len(chunk)}행, 전체 {len(rows)}행 중 "
                 f"{k * ROWS_PER_CHUNK}.."
                 f"{k * ROWS_PER_CHUNK + len(chunk) - 1}). -/", "",
                 "set_option maxRecDepth 65536 in",
                 f"def {pre}RowsChunk{k} : List Erdos1011Row :=",
                 "  [" + ",\n   ".join(lean_row(r) for r in chunk)
                 + "]"]
        chunk_mods.append(write(
            f"Erdos1011S8Eq{tag}RowsChunk{k}",
            ["ProofLab.Erdos1011S8EqRows"], lines))
    joined = " ++ ".join(f"{pre}RowsChunk{k}"
                          for k in range(len(chunks)))
    rows_expr = (f"erdos1011S8EqRows {ell} {alpha} {ALLOW} {EMAX} "
                 f"{R} {J} {t} {W} {smax}")
    eq_lines = [f"/- 자동 생성 (s8eq_leaf_emit.py): {name} 리터럴 행이 "
                f"Lean 행 생성식과 같음 (타입당 decide 1회). -/", "",
                f"def {pre}Rows : List Erdos1011Row := {joined}", "",
                "set_option maxRecDepth 65536 in",
                f"theorem {pre}Rows_eq :",
                f"    {pre}Rows = {rows_expr} := by",
                "  decide +kernel"]
    eq_mod = write(f"Erdos1011S8Eq{tag}RowsEq",
                   [f"ProofLab.{m}" for m in chunk_mods], eq_lines)

    # 잎 파일 적응형 분할: 잎 수 상한 + cert 리터럴 바이트 상한
    groups, cur, cur_bytes = [], [], 0
    for li, leaf in enumerate(leaves):
        size = len(lean_cert(leaf["cert"])) + len(lean_cert(leaf["bcert"]))
        if cur and (len(cur) >= LEAVES_PER_FILE
                    or cur_bytes + size > CERT_BYTES_PER_FILE):
            groups.append(cur)
            cur, cur_bytes = [], 0
        cur.append((li, leaf))
        cur_bytes += size
    if cur:
        groups.append(cur)
    for p, group in enumerate(groups):
        lines = [f"/- 자동 생성 (s8eq_leaf_emit.py): {name} 잎 "
                 f"{len(group)}개 (파트 {p}). -/", ""]
        for li, leaf in group:
            branch = lean_branch(leaf["path"])
            lines += [
                "set_option maxRecDepth 65536 in",
                f"theorem {pre}_leaf{li} (x : Nat → Int)",
                f"    (hrows : ∀ r ∈ {rows_expr} ++ {branch},",
                "      r.Satisfies x)",
                f"    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ "
                f"(if 2916 ≤ j ∧ j < 3172 then ({smax} : Int) "
                f"else 1))",
                f"    (hidx : ∀ r ∈ {rows_expr} ++ {branch},",
                "      ∀ p ∈ r.coeffs, p.1 < 4096) :",
                "    False := by",
                f"  rw [← {pre}Rows_eq] at hrows hidx",
                f"  exact erdos1011_s8eq_leaf_infeasible_rows "
                f"{pre}Rows {branch}",
                f"    {lean_cert(leaf['cert'])}",
                f"    {lean_cert(leaf['bcert'])} (by decide +kernel) x",
                "    hrows hbounds hidx",
                ""]
        write(f"Erdos1011S8Eq{tag}Leaves{p}",
              [f"ProofLab.{eq_mod}", "ProofLab.Erdos1011S8EqLeaf"],
              lines)
    return modules


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["check", "leaves", "emit"])
    ap.add_argument("names", nargs="*")
    ap.add_argument("--out-dir", default="")
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()
    types = [tp for tp in TYPES
             if not args.names or tp[0] in args.names]
    assert types, "타입 이름 확인"
    if args.mode == "check":
        for tp in types:
            check_type(*tp)
        return
    if args.mode == "emit":
        assert args.out_dir, "--out-dir 필요"
        os.makedirs(args.out_dir, exist_ok=True)
        existing = (glob.glob(os.path.join(
            args.out_dir, "Erdos1011S8EqL*RowsChunk*.lean"))
            + glob.glob(os.path.join(
                args.out_dir, "Erdos1011S8EqL*RowsEq.lean"))
            + glob.glob(os.path.join(
                args.out_dir, "Erdos1011S8EqL*Leaves*.lean")))
        if existing and not args.force:
            sys.exit("거부: out-dir에 기존 s8eq 행/잎 파일이 있다. "
                     "--force로 강제 가능.")
    total_leaves, modules = 0, []
    for tp in types:
        check_type(*tp)
        leaves = extract_leaves(*tp)
        total_leaves += len(leaves)
        if args.mode == "emit":
            modules += emit_type(args.out_dir, *tp, leaves)
    print(f"합계 잎 {total_leaves}개")
    if args.mode == "emit":
        with open(os.path.join(args.out_dir,
                               "s8eq_shared_modules.txt"), "w") as f:
            f.write("\n".join(modules) + "\n")
        total_bytes = sum(os.path.getsize(
            os.path.join(args.out_dir, m + ".lean")) for m in modules)
        biggest = max(modules, key=lambda m: os.path.getsize(
            os.path.join(args.out_dir, m + ".lean")))
        print(f"모듈 {len(modules)}개, {total_bytes / 1e6:.1f}MB, "
              f"최대 {biggest} "
              f"{os.path.getsize(os.path.join(args.out_dir, biggest + '.lean')) // 1024}KB")


if __name__ == "__main__":
    main()
