#!/usr/bin/env python3
"""n=41 structured 케이스 344개 Farkas 인증서 추출 + Lean 검사 파일 생성.

배경 (notes/erdos1011.md): n=41, s=8에서 가격+rainbow가 1 부족한
orbit 모델 14개(e=7 둘, e=11 열둘)는 structured MILP로 닫힌다.
pricing40 인코딩(structured_infeasible2)으로 재인코딩하면 케이스가
344개이고 전부 LP 완화부터 infeasible이다. 이 스크립트는:

1. 실패 모델 14개와 케이스 344개를 재현한다 (orbit 축소 없이 전수).
   케이스 = (t, S, W', F', exc, capA, capB). t=need+1, 균형 split
   cap (15,16)/(16,15)만 남는다 (a+b=33, ab+e+t>=312).
2. 케이스마다 Farkas 인증서(LP 쌍대 승수)를 추출한다. Farkas LP를
   HiGHS(scipy linprog)로 풀고 지지집합에서 정확 유리수 해를 구해
   공통분모로 정수화한 뒤, 정수 연산으로 직접 검증한다.
3. Lean 검사 파일을 생성한다: 모델별 파일에 간선·rainbow 족 리터럴,
   족별 witness 채색 검사, 케이스별 Farkas 검사(decide +kernel).
   행 목록은 리터럴로 박지 않고 Lean 생성 정의
   erdos1011StructuredRowsWithFams를 그대로 검사한다. 파이썬 행
   생성(structured_rows)은 그 정의를 계수 순서까지 거울처럼 옮긴
   것이며, 인증서 행 인덱스는 그 순서를 따른다.
   rainbow 족이 생성 정의와 같다는 decide는 비싸므로(모델당 ~14초)
   족마다 witness 채색을 제시해 "족 = 그 채색의 rainbow 마스크"만
   검사한다. 접합(반례 족 -> 배정)에는 이 형태면 충분하다.

사용법:
  python3 farkas41.py [--jobs N] [--extract-only] [--out-dir DIR]
기본 출력: ProofLab/Erdos1011Farkas41Model{i}.lean (큰 모델은 분할),
인증서 원본은 scripts/erdos1011/farkas41_cases.json.
Lean 파일은 ProofLab.lean에 수동 등록해야 한다 (스크립트는 안 건드림).
"""
import argparse
import itertools
import json
import os
import sys
import time
from fractions import Fraction
from math import gcd
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pricing41 as p41
import pricing40 as p40
import pricing45 as p
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

ALLOW = 39          # A(41,8)
TARGET = 312        # 반례는 ab + e + t >= 312
SPLIT_SUM = 33      # a + b = 41 - 8


# ------------------------------------------------------------ 모델/케이스 열거
def failing_models():
    """s=8, allow=39에서 가격+rainbow bound가 need를 넘는 orbit 모델."""
    out = []
    for name, ell, es in [("s8 l5", 5, [7, 8, 9, 10, 11, 12, 13]),
                          ("s8 l7", 7, [10, 11, 12, 13])]:
        reps, _ = p41.orbit_reps(8, ell, es, None, False, False)
        univ = p41.UNIVERSES[name]()
        univ_bad = {e: p40.univ_arrays(p41.bad_rows(8, univ, ALLOW - e)[0])
                    for e in es}
        for (e, _key), E in sorted(reps.items()):
            bound, _outcome, details = p40.bound_check(
                8, E, ALLOW - e, univ_bad[e])
            if bound > ALLOW - e:
                out.append({"name": name, "ell": ell, "e": e,
                            "edges": [list(x) for x in E],
                            "bound": bound,
                            "details": [list(d) for d in details]})
    return out


def model_cases(model):
    """모델의 structured 케이스 전부 (F' orbit 축소 없음).
    pricing40.structured_cases의 n=41판."""
    s, e, E = 8, model["e"], [tuple(x) for x in model["edges"]]
    need = ALLOW - e
    U = p.indep(s, E)
    rd = p40.FastRainbow(s, E, U)
    cases = []
    for S, _val, W, mf, bS in model["details"]:
        if bS <= need:
            continue
        for t in range(need + 1, model["bound"] + 1):
            if bS < t:
                continue
            caps = [(a - 1, SPLIT_SUM - a - 1) for a in range(1, SPLIT_SUM)
                    if a * (SPLIT_SUM - a) + e + t >= TARGET]
            if not caps:
                continue
            for Wprime in range(t + mf, W + 1):
                slack = Wprime - t
                fc = p40.fprime_cases(s, U, rd, S, slack)
                assert fc is not None, (S, t, Wprime, slack)
                for F, exc in fc:
                    for capA, capB in caps:
                        cases.append({"t": t, "S": S, "Wprime": Wprime,
                                      "Fprime": list(F), "exc": list(exc),
                                      "capA": capA, "capB": capB})
    return cases


# ------------------------------------------------------------ rainbow 족
def rainbow_families_with_witness(s, E, U):
    """포함-극소 rainbow 족 (Lean erdos1011RainbowFamilies와 같은 순서:
    (크기, 마스크) 정렬 후 극소만) + 족별 witness 채색."""
    witness = {}
    for col in p41.proper_colourings(s, E):
        mask = 0
        for i, I in enumerate(U):
            if len({col[v] for v in range(s) if I >> v & 1}) == 3:
                mask |= 1 << i
        witness.setdefault(mask, list(col))
    fams = sorted(witness, key=lambda m: (bin(m).count("1"), m))
    kept = [m for m in fams
            if not any(k != m and (m | k) == m for k in fams)]
    return kept, [witness[m] for m in kept]


# ------------------------------------------------------------ 행 생성 (Lean 거울)
def structured_rows(s, E, fams, t, S, Wprime, Fprime, excF, capA, capB):
    """Lean erdos1011StructuredRowsWithFams + erdos1011StructuredUb의
    파이썬 거울. 계수 순서까지 동일해야 인증서 행 인덱스가 맞는다."""
    U = p.indep(s, E)
    m = len(U)
    slack = Wprime - t
    r = slack - sum(excF)
    subS = [j for j in range(m) if U[j] & ~S == 0]
    inter = [[j for j in range(m) if U[i] & U[j]] for i in range(m)]
    sz = [p.w(I) for I in U]
    M = max(m, capA, capB)
    rows = []  # (coeffs [(j,c)], lo, hi); lo/hi None = 무한
    for i in range(m):  # dcRows
        rows.append(([(i, sz[i])] + [(m + j, -1) for j in inter[i]], None, 0))
        rows.append(([(j, -1) for j in inter[i]] + [(m + i, sz[i])], None, 0))
        rows.append(([(m + j, 1) for j in inter[i]], None, capB))
        rows.append(([(j, 1) for j in inter[i]], None, capA))
    # capRows
    rows.append(([(i, 1) for i in range(m)], None, capA))
    rows.append(([(m + i, 1) for i in range(m)], None, capB))
    rows.append(([(i, sz[i]) for i in range(m)], t, None))
    rows.append(([(m + i, sz[i]) for i in range(m)], t, None))
    for v in range(s):  # coverageRows
        rows.append(([(i, 1) for i in range(m) if U[i] >> v & 1], 1, None))
        rows.append(([(m + i, 1) for i in range(m) if U[i] >> v & 1], 1, None))
    for fam in fams:  # rainbowRows
        idxs = [i for i in range(m) if fam >> i & 1]
        rows.append(([(i, 1) for i in idxs], 1, None))
        rows.append(([(m + i, 1) for i in idxs], 1, None))
    for i in range(m):  # pRows
        rows.append(([(i, -1), (2 * m + i, 1)], None, 0))
    # weightRow
    rows.append(([(2 * m + i, sz[i]) for i in range(m)], Wprime, Wprime))
    Fexc = {}
    for J, x in zip(Fprime, excF):
        Fexc.setdefault(J, x)  # Lean List.lookup은 첫 일치
    for j in range(m):  # tightRows
        hits = [(2 * m + i, 1) for i in inter[j]]
        rows.append(([(m + j, -sz[j])] + hits, 0, None))
        if U[j] in Fexc:
            rows.append(([(m + j, 1)], 1, 1))
            rows.append((hits, sz[j] + Fexc[U[j]], sz[j] + Fexc[U[j]]))
        elif U[j] & ~S:
            rows.append(([(m + j, 1)], 0, 0))
        elif r == 0:
            rows.append(([(m + j, M)] + hits, None, sz[j] + M))
        else:
            ej = 3 * m + subS.index(j)
            rows.append(([(m + j, -M)] + [(2 * m + i, -1) for i in inter[j]]
                         + [(ej, 1)], -sz[j] - M, None))
            rows.append(([(m + j, sz[j] + M)]
                         + [(2 * m + i, -1) for i in inter[j]]
                         + [(ej, 1)], None, M))
            rows.append(([(m + j, -r), (ej, 1)], None, 0))
    if r > 0:  # excessRow
        rows.append(([(3 * m + k, 1) for k in range(len(subS))], r, r))
    for v in range(s):  # coverSRows
        if S >> v & 1:
            rows.append(([(m + j, 1) for j in subS if U[j] >> v & 1],
                         1, None))
    for i in range(m):  # equalityRows
        rows.append(([(i, M - sz[i])] + [(m + j, 1) for j in inter[i]]
                     + [(2 * m + i, -M)], None, M))
    for i in range(m):  # minimalRows
        cand = [j for j in inter[i] if U[j] & ~S == 0]
        rows.append(([(m + j, 1) for j in cand] + [(2 * m + i, -1)],
                     0, None))
    ub = [1] * (3 * m) + ([r] * len(subS) if r > 0 else [])
    return rows, ub, U


# ------------------------------------------------------------ Farkas 추출
def _exact_solve(Arows, b, cols):
    """A[:,cols] z = b의 정확 유리수 해 (자유변수 0). 음수면 None."""
    eqs = [[Fraction(Arows[i][k]) for k in cols] + [Fraction(b[i])]
           for i in range(len(b))]
    piv = []
    r0 = 0
    for c in range(len(cols)):
        pivrow = next((i for i in range(r0, len(eqs)) if eqs[i][c] != 0),
                      None)
        if pivrow is None:
            continue
        eqs[r0], eqs[pivrow] = eqs[pivrow], eqs[r0]
        pv = eqs[r0][c]
        eqs[r0] = [v / pv for v in eqs[r0]]
        for i in range(len(eqs)):
            if i != r0 and eqs[i][c] != 0:
                f = eqs[i][c]
                eqs[i] = [a - f * bb for a, bb in zip(eqs[i], eqs[r0])]
        piv.append(c)
        r0 += 1
        if r0 == len(eqs):
            break
    for row in eqs:
        if all(row[c] == 0 for c in range(len(cols))) and row[-1] != 0:
            return None
    z = [Fraction(0)] * len(cols)
    for i, c in enumerate(piv):
        z[c] = eqs[i][-1]
    if any(v < 0 for v in z):
        return None
    return z


def farkas_certificate(rows, ub, seed=0):
    """LP infeasible 시스템의 Farkas 인증서 (정수 승수).
    반환 (cert, bcert, 공통분모) 또는 LP feasible이면 None."""
    n = len(ub)
    mults = []  # (kind, idx, side) kind 0=행 1=경계, side True=상한 쪽
    for i, (_c, lo, hi) in enumerate(rows):
        if hi is not None:
            mults.append((0, i, True))
        if lo is not None:
            mults.append((0, i, False))
    for j in range(n):
        mults.append((1, j, True))
        mults.append((1, j, False))
    K = len(mults)
    # 등식: 변수별 총계수 0, 우변 합 -1
    A = lil_matrix((n + 1, K), dtype=float)
    Aint = [[0] * K for _ in range(n + 1)]
    b = [0] * n + [-1]
    for k, (kind, idx, side) in enumerate(mults):
        sgn = 1 if side else -1
        if kind == 0:
            coeffs, lo, hi = rows[idx]
            for j, c in coeffs:
                A[j, k] += sgn * c
                Aint[j][k] += sgn * c
            A[n, k] = sgn * (hi if side else lo)
            Aint[n][k] = sgn * (hi if side else lo)
        else:
            A[idx, k] += sgn
            Aint[idx][k] += sgn
            A[n, k] = ub[idx] if side else 0
            Aint[n][k] = ub[idx] if side else 0
    rng = np.random.default_rng(seed)
    for attempt in range(8):
        # L1 목적함수가 지지집합을 작게 만든다. 퇴화 시 가중치를 흔든다.
        obj = np.ones(K) if attempt == 0 else rng.uniform(0.5, 1.5, K)
        res = linprog(obj, A_eq=A.tocsr(), b_eq=np.array(b, dtype=float),
                      bounds=(0, None), method="highs")
        if res.status == 2:
            return None  # Farkas LP infeasible = 원래 시스템 LP feasible
        assert res.status == 0, res.message
        cols = [k for k in range(K) if res.x[k] > 1e-9]
        z = _exact_solve(Aint, b, cols)
        if z is None:
            continue
        # 정확 검증
        for i in range(n + 1):
            assert sum(Aint[i][cols[c]] * z[c]
                       for c in range(len(cols))) == b[i]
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
    raise RuntimeError("exact Farkas reconstruction failed after retries")


def check_certificate(rows, ub, cert, bcert):
    """Lean erdos1011FarkasCheck의 정수 거울 검사."""
    coeff = [0] * len(ub)
    rhs = 0
    for idx, side, mult in cert:
        coeffs, lo, hi = rows[idx]
        sgn = 1 if side else -1
        for j, c in coeffs:
            coeff[j] += mult * sgn * c
        rhs += mult * sgn * (hi if side else lo)
    for idx, side, mult in bcert:
        coeff[idx] += mult * (1 if side else -1)
        if side:
            rhs += mult * ub[idx]
    return all(c == 0 for c in coeff) and rhs < 0


def _extract_work(task):
    mi, ci, model, case = task
    E = [tuple(x) for x in model["edges"]]
    U = p.indep(8, E)
    fams, _wit = rainbow_families_with_witness(8, E, U)
    rows, ub, _ = structured_rows(
        8, E, fams, case["t"], case["S"], case["Wprime"],
        case["Fprime"], case["exc"], case["capA"], case["capB"])
    out = farkas_certificate(rows, ub, seed=1000 * mi + ci)
    if out is None:
        return mi, ci, None
    cert, bcert, den = out
    assert check_certificate(rows, ub, cert, bcert)
    return mi, ci, {"cert": cert, "bcert": bcert, "den": den,
                    "nrows": len(rows), "nvars": len(ub), "m": len(U)}


# ------------------------------------------------------------ Lean 생성
def emit_lean(models, out_dir, cases_per_file=48):
    """잎 단위 배치 파일 생성 (farkas_emit 공용). n=41 케이스는
    전부 enum 인코딩, 분기 없는 단일 잎이다."""
    import farkas_emit
    norm = []
    for model in models:
        cases = []
        for case in model["cases"]:
            cases.append({
                "kind": "enum", "t": case["t"], "S": case["S"],
                "Wprime": case["Wprime"], "Fprime": case["Fprime"],
                "exc": case["exc"], "capA": case["capA"],
                "capB": case["capB"],
                "leaves": [{"path": [], "cert": case["cert"],
                            "bcert": case["bcert"]}]})
        norm.append({"name": model["name"], "s": 8, "e": model["e"],
                     "edges": model["edges"], "fams": model["fams"],
                     "witnesses": model["witnesses"], "cases": cases})
    return farkas_emit.emit_batches(
        norm, out_dir, "Erdos1011Farkas41", "erdos1011F41",
        cases_per_file=cases_per_file, source_script="farkas41.py")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--extract-only", action="store_true")
    ap.add_argument("--out-dir", default=None,
                    help="Lean 파일 출력 디렉토리 (기본 ProofLab/)")
    ap.add_argument("--cases-per-file", type=int, default=48)
    ap.add_argument("--from-json", action="store_true",
                    help="farkas41_cases.json에서 읽어 생성만 한다")
    args = ap.parse_args()
    if args.from_json:
        here = os.path.dirname(os.path.abspath(__file__))
        with open(os.path.join(here, "farkas41_cases.json")) as f:
            models = json.load(f)["models"]
        out_dir = args.out_dir or os.path.join(here, "..", "..", "ProofLab")
        modules = emit_lean(models, out_dir, args.cases_per_file)
        print(f"emitted {len(modules)} Lean files:")
        for mod in modules:
            print(f"  ProofLab.{mod}")
        return
    t0 = time.time()
    models = failing_models()
    print(f"failing models: {len(models)} "
          f"({time.time() - t0:.1f}s)", flush=True)
    assert len(models) == 14, len(models)
    tasks = []
    for mi, model in enumerate(models):
        E = [tuple(x) for x in model["edges"]]
        U = p.indep(8, E)
        fams, witnesses = rainbow_families_with_witness(8, E, U)
        model["fams"] = fams
        model["witnesses"] = witnesses
        model["m"] = len(U)
        cases = model_cases(model)
        for ci, case in enumerate(cases):
            case["index"] = ci
            tasks.append((mi, ci, model, case))
        model["cases"] = cases
        print(f"model {mi} {model['name']} e={model['e']} m={len(U)} "
              f"fams={len(fams)} cases={len(cases)}", flush=True)
    print(f"total cases: {len(tasks)}", flush=True)
    assert len(tasks) == 344, len(tasks)
    with Pool(args.jobs) as pool:
        results = pool.map(_extract_work, tasks)
    nfail = 0
    maxsupp = maxden = 0
    for mi, ci, out in results:
        if out is None:
            nfail += 1
            print(f"LP FEASIBLE (no Farkas): model {mi} case {ci}")
            continue
        case = models[mi]["cases"][ci]
        case.update(out)
        maxsupp = max(maxsupp, len(out["cert"]) + len(out["bcert"]))
        maxden = max(maxden, out["den"])
    print(f"extracted {len(tasks) - nfail}/{len(tasks)}, "
          f"max support {maxsupp}, max denominator {maxden}, "
          f"{time.time() - t0:.1f}s", flush=True)
    assert nfail == 0
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "farkas41_cases.json"), "w") as f:
        json.dump({"allow": ALLOW, "models": models}, f)
    print("wrote farkas41_cases.json", flush=True)
    if not args.extract_only:
        out_dir = args.out_dir or os.path.join(
            here, "..", "..", "ProofLab")
        modules = emit_lean(models, out_dir, args.cases_per_file)
        print(f"emitted {len(modules)} Lean files:", flush=True)
        for mod in modules:
            print(f"  ProofLab.{mod}", flush=True)


if __name__ == "__main__":
    main()
