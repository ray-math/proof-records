#!/usr/bin/env python3
"""Farkas 인증서 Lean 배치 파일 생성 (n=40/41 공용).

모델/케이스/잎을 평탄화해 잎 48개씩 배치 파일로 묶는다. 파일마다
등장하는 모델의 간선·독립집합족 U·모델 데이터·rainbow 족을
리터럴로 제시하고, U와 데이터가 생성 정의와 같음을 모델당 한 번
decide +kernel로 확인한다. 케이스(잎)마다 정리는 structured
시스템 infeasibility 형태이며, 증명은 단일 패스 Farkas 검증기
(erdos1011FarkasCheckTree) 검사를 decide +kernel로 통과시키는
것이다. cert/bcert는 검증기가 요구하는 인덱스 오름차순으로 정렬해
넣는다.

모델 dict 형식:
  {name, s, e, edges, fams, witnesses,
   cases: [{kind: "enum"|"gen", t, S, Wprime, Fprime, exc, capA, capB,
            crit_fams, crit_witnesses,
            leaves: [{path: [[j, lo, hi], ...], cert, bcert}]}]}
"_index"가 있으면 모델 번호로 쓴다 (부분 추출 시 원래 인덱스 유지).
"""
import glob
import os


def lean_list(xs, fmt=str):
    return "[" + ", ".join(fmt(x) for x in xs) + "]"


def lean_cert(cert):
    return lean_list(cert,
                     lambda e: f"({e[0]}, {str(e[1]).lower()}, {e[2]})")


def lean_branch_rows(path):
    def fmt(r):
        j, lo, hi = r
        los = "none" if lo is None else f"some ({lo} : Int)"
        his = "none" if hi is None else f"some ({hi} : Int)"
        return f"⟨[({j}, (1 : Int))], {los}, {his}⟩"
    return lean_list(path, fmt)


def indep_masks(s, edges):
    return [m for m in range(1, 1 << s)
            if all(not (m >> a & 1 and m >> b & 1) for a, b in edges)]


def model_data(s, edges):
    U = indep_masks(s, edges)
    data = [(i, Ui, [j for j, Uj in enumerate(U) if Ui & Uj],
             bin(Ui).count("1")) for i, Ui in enumerate(U)]
    return U, data


def _model_defs(lines, pre, model):
    """모델 리터럴 정의와 witness/동등성 정리들을 lines에 추가한다.
    반환: m = |U|."""
    s = model["s"]
    E = [tuple(x) for x in model["edges"]]
    U, data = model_data(s, E)
    lines.append(f"def {pre}Edges : List (Nat × Nat) := "
                 + lean_list(E, lambda e: f"({e[0]}, {e[1]})"))
    lines.append(f"def {pre}U : List Nat := " + lean_list(U))
    lines.append(f"def {pre}Data : Erdos1011ModelData := "
                 + lean_list(data, lambda d:
                             f"({d[0]}, {d[1]}, {lean_list(d[2])}, {d[3]})"))
    lines.append(f"def {pre}Fams : List Nat := "
                 + lean_list(model["fams"]))
    lines.append(f"def {pre}FamWitnesses : List (Nat × List Nat) := "
                 + lean_list(zip(model["fams"], model["witnesses"]),
                             lambda fw: f"({fw[0]}, {lean_list(fw[1])})"))
    lines.append("")
    lines.append("set_option maxRecDepth 65536 in")
    lines.append(f"theorem {pre}_U_eq :")
    lines.append(f"    {pre}U = erdos1011IndepMasks {s} {pre}Edges := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("set_option maxRecDepth 65536 in")
    lines.append(f"theorem {pre}_Data_eq :")
    lines.append(f"    {pre}Data = erdos1011ModelDataOfU {pre}U := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("set_option maxRecDepth 65536 in")
    lines.append(f"theorem {pre}_M_eq : {len(U)} = {pre}Data.length := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("set_option maxRecDepth 65536 in")
    lines.append("/-- rainbow 족마다 witness 채색이 proper이고 족이 "
                 "그 채색의 rainbow 마스크와 같다. -/")
    lines.append(f"theorem {pre}_fams_witness :")
    lines.append(f"    {pre}FamWitnesses.map Prod.fst = {pre}Fams ∧")
    lines.append(f"    ∀ p ∈ {pre}FamWitnesses,")
    lines.append(f"      {pre}Edges.all (fun e => p.2[e.1]! != p.2[e.2]!) "
                 f"= true ∧")
    lines.append(f"      erdos1011RainbowMask {s} {pre}U p.2 = p.1 := by")
    lines.append("  decide +kernel")
    return len(U)


def _crit_defs(lines, pre, model, crit_seen):
    s = model["s"]
    for S, (cf, cw) in sorted(crit_seen.items()):
        lines.append("")
        lines.append(f"def {pre}CritFams{S} : List Nat := "
                     + lean_list(cf))
        lines.append(f"def {pre}CritWitnesses{S} : "
                     f"List (Nat × List Nat) := "
                     + lean_list(zip(cf, cw),
                                 lambda fw: f"({fw[0]}, "
                                            f"{lean_list(fw[1])})"))
        lines.append("")
        lines.append("set_option maxRecDepth 65536 in")
        lines.append(f"/-- S={S} critical 족마다 witness 채색이 proper, "
                     f"S 안 rainbow 독립집합이 없고, 족이 그 채색의 "
                     f"rainbow 마스크와 같다. -/")
        lines.append(f"theorem {pre}_crit{S}_witness :")
        lines.append(f"    {pre}CritWitnesses{S}.map Prod.fst = "
                     f"{pre}CritFams{S} ∧")
        lines.append(f"    ∀ p ∈ {pre}CritWitnesses{S},")
        lines.append(f"      {pre}Edges.all (fun e => p.2[e.1]! != "
                     f"p.2[e.2]!) = true ∧")
        lines.append(f"      erdos1011HasRainbowSubset {s} {pre}U "
                     f"{S} p.2 = false ∧")
        lines.append(f"      erdos1011RainbowMask {s} {pre}U p.2 = p.1 "
                     f":= by")
        lines.append("  decide +kernel")


def _leaf_theorem(lines, name_prefix, pre, m, mi, model, ci, case, li,
                  leaf):
    s = model["s"]
    cert = sorted(leaf["cert"], key=lambda e: e[0])
    bcert = sorted(leaf["bcert"], key=lambda e: e[0])
    # 변수 개수 = ub 길이. 계수 인덱스는 전부 그 미만이다.
    if case["kind"] == "gen":
        ublen = 5 * m
    else:
        r = (case["Wprime"] - case["t"]) - sum(case["exc"])
        sub_s = sum(1 for mask in indep_masks(s, [tuple(x) for x in
                                                  model["edges"]])
                    if mask & ~case["S"] == 0)
        ublen = 3 * m + (sub_s if r > 0 else 0)
    depth = max(1, (ublen - 1).bit_length())
    branch = lean_branch_rows(leaf["path"]) if leaf["path"] else None
    if case["kind"] == "gen":
        rows_expr = (f"erdos1011StructuredGeneralRowsWithFams {s} "
                     f"{pre}Edges {pre}Fams {pre}CritFams{case['S']} "
                     f"{case['t']} {case['S']} {case['Wprime']} "
                     f"{case['capA']} {case['capB']}")
        ub_expr = (f"erdos1011StructuredGeneralUb {s} {pre}Edges "
                   f"{case['t']} {case['Wprime']}")
        lemma = "erdos1011_structuredGeneral_infeasible_of_check"
    else:
        rows_expr = (f"erdos1011StructuredRowsWithFams {s} "
                     f"{pre}Edges {pre}Fams {case['t']} {case['S']} "
                     f"{case['Wprime']} {lean_list(case['Fprime'])} "
                     f"{lean_list(case['exc'])} {case['capA']} "
                     f"{case['capB']}")
        ub_expr = (f"erdos1011StructuredUb {s} {pre}Edges "
                   f"{case['t']} {case['S']} {case['Wprime']} "
                   f"{lean_list(case['exc'])}")
        lemma = "erdos1011_structured_infeasible_of_check"
    if branch is not None:
        lemma += "_append"
        rows_full = f"({rows_expr} ++ {branch})"
    else:
        rows_full = f"({rows_expr})"
    lines.append("")
    lines.append("set_option maxRecDepth 65536 in")
    lines.append(f"/-- 모델 {mi} ({model['name']}, e={model['e']}) "
                 f"케이스 {ci} ({case['kind']}): t={case['t']}, "
                 f"S={case['S']}, W'={case['Wprime']}, "
                 f"F'={case['Fprime']}, exc={case['exc']}, "
                 f"caps=({case['capA']},{case['capB']})"
                 + (f", 분기 잎 {li} 경로={leaf['path']}"
                    if branch is not None else "")
                 + ". -/")
    lines.append(f"theorem {name_prefix}M{mi}_case{ci}_leaf{li}"
                 f"_infeasible (x : Nat → Int)")
    lines.append(f"    (hrows : ∀ r ∈ {rows_full}, r.Satisfies x)")
    lines.append(f"    (hbounds : ∀ j, j < ({ub_expr}).length →")
    lines.append(f"      0 ≤ x j ∧ x j ≤ (({ub_expr})[j]?.getD 0 : Int))")
    lines.append(f"    (hidx : ∀ r ∈ {rows_full}, ∀ p ∈ r.coeffs, "
                 f"p.1 < {1 << depth}) :")
    lines.append("    False :=")
    if branch is not None:
        lines.append(f"  {lemma} {depth} {branch} {lean_cert(cert)} "
                     f"{lean_cert(bcert)} {pre}_U_eq {pre}_Data_eq "
                     f"{pre}_M_eq (by decide +kernel) x hrows hbounds hidx")
    else:
        lines.append(f"  {lemma} {depth} {lean_cert(cert)} "
                     f"{lean_cert(bcert)} "
                     f"{pre}_U_eq {pre}_Data_eq {pre}_M_eq "
                     f"(by decide +kernel) x hrows hbounds hidx")


def emit_batches(models, out_dir, module_prefix, name_prefix,
                 cases_per_file=48, source_script="farkas_emit.py",
                 clean=True):
    """배치 파일들을 생성하고 모듈 이름 목록을 반환한다."""
    os.makedirs(out_dir, exist_ok=True)
    if clean:
        for old in glob.glob(os.path.join(
                out_dir, module_prefix + "Batch*.lean")):
            os.remove(old)
    items = []
    for pos, model in enumerate(models):
        mi = model.get("_index", pos)
        for ci, case in enumerate(model["cases"]):
            for li, leaf in enumerate(case["leaves"]):
                items.append((mi, model, ci, case, li, leaf))
    modules = []
    chunks = [items[i:i + cases_per_file]
              for i in range(0, len(items), cases_per_file)]
    for bi, chunk in enumerate(chunks):
        mod = f"{module_prefix}Batch{bi}"
        modules.append(mod)
        lines = ["import ProofLab.Erdos1011StructuredGeneral",
                 # 큰 모델 데이터 리터럴 elaboration에 필요
                 "set_option maxRecDepth 65536",
                 "",
                 f"/- 자동 생성 (scripts/erdos1011/{source_script}): "
                 f"Farkas 인증서 배치 {bi}, 잎 {len(chunk)}개 "
                 f"(전체 {len(items)}개 중).",
                 "모델 데이터는 리터럴로 제시하고 생성 정의와 같음을 "
                 "확인하며,",
                 "케이스마다 단일 패스 Farkas 검증기를 decide +kernel로 "
                 "검사한다. -/",
                 ""]
        # 등장 모델 순서대로 정의 블록
        seen = []
        for mi, model, ci, case, li, leaf in chunk:
            if mi not in [x[0] for x in seen]:
                seen.append((mi, model))
        pres = {}
        ms = {}
        for mi, model in seen:
            pre = f"{name_prefix}M{mi}B{bi}"
            pres[mi] = pre
            ms[mi] = _model_defs(lines, pre, model)
            crit_seen = {}
            for mj, _model, ci, case, li, leaf in chunk:
                if mj == mi and case["kind"] == "gen":
                    crit_seen[case["S"]] = (case["crit_fams"],
                                            case["crit_witnesses"])
            if crit_seen:
                _crit_defs(lines, pre, model, crit_seen)
            lines.append("")
        for mi, model, ci, case, li, leaf in chunk:
            _leaf_theorem(lines, name_prefix, pres[mi], ms[mi], mi, model,
                          ci, case, li, leaf)
        lines.append("")
        with open(os.path.join(out_dir, mod + ".lean"), "w") as f:
            f.write("\n".join(lines))
    return modules
