#!/usr/bin/env python3
"""Farkas40 인증서 공유형 emit (OOM 대응, 2026-12-21).

기존 farkas_emit.emit_batches의 문제:
  잎 48개 배치 파일마다 등장 모델의 Edges/U/Data/Fams/FamWitnesses
  리터럴과 U_eq/Data_eq/M_eq/fams_witness decide 검사를 통째로
  복사한다. 체크포인트(795모델/12,706잎) 기준 모델-배치 등장
  1,038회로 모델 공통 블록이 평균 1.3회, 큰 모델(438/725 등)은
  19회까지 중복되고, 한 파일 안에 큰 Data 리터럴 elaboration +
  witness 전수 decide + 잎 48개의 FarkasCheckTree decide가 겹쳐
  Batch21~32(s10 희소, m=|U| 215~271, fams 최대 455)에서
  maxRecDepth를 올려도 OOM(exit 137)이 났다. split_batch_models.py의
  진단대로 범인은 행 목록 인라인이 아니라 (1) fams_witness 하나의
  decide가 witness 450개를 한 번에 검사하는 것과 (2) 파트/배치마다
  Data 리터럴·eq 검사를 복사하는 구조다.

공유형 구조 (모델 mi마다 한 번만):
  Erdos1011Farkas40Model{mi}Defs.lean
      Edges/U/Data/Fams 리터럴 + FamWitnessesChunk{k}(50개씩) +
      FamWitnesses := 청크 append (+ gen 케이스의 CritFams{S}/
      CritWitnesses{S} 청크). 식별자는 erdos1011F40M{mi}* (배치
      접미사 없음).
  작은 모델(m<100이고 fams<100):
      ...Model{mi}Eq.lean 하나에 U_eq/Data_eq/M_eq/fams_witness/
      crit witness decide를 모은다 (옛 배치 파일이 이런 모델 여럿 +
      잎 48개를 한 파일에서 빌드했으므로 단독으로는 안전).
  큰 모델:
      ...Model{mi}EqU_eq/EqData_eq/EqM_eq (각각 단독 decide),
      ...Model{mi}FamsChunk{k} (witness 50개씩 검사),
      ...Model{mi}EqFamsMap, ...Model{mi}Eq (청크 결합 조립).
      split_batch_models.py가 Batch21 모델들로 검증 중인 구조와 같다.
  잎 파일 Erdos1011Farkas40Model{mi}Leaves{p}.lean:
      모델 Eq 모듈만 import하고 그 모델의 잎 정리만 담는다.
      파일당 잎 수는 적응형: m>=200이면 4, m>=150이면 8,
      m>=100이면 16, 그 외 48 상한 + cert 리터럴 합 128KB 상한.
      잎 정리 이름/명제는 기존과 동일
      (erdos1011F40M{mi}_case{ci}_leaf{li}_infeasible).

사용법:
  farkas40_emit_shared.py --out-dir DIR [--only-models 104,105]
                          [--witness-chunk 50] [--force]
기본 입력은 farkas40_cases.jsonl 체크포인트다. out-dir에 기존
Erdos1011Farkas40Batch*.lean이 있으면 (빌드 루프와 충돌 방지)
--force 없이는 거부한다. 정리는 자기 패턴
(Erdos1011Farkas40Model*.lean)만 지운다.
"""
import argparse
import glob
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import farkas_emit as fe

HERE = os.path.dirname(os.path.abspath(__file__))
CASES_JSONL = os.path.join(HERE, "farkas40_cases.jsonl")
CERT_BYTES_PER_FILE = 128 * 1024
LARGE_M = 100
LARGE_FAMS = 100


def leaves_cap(m, nfams):
    if m >= 200 or nfams >= 200:
        return 4
    if m >= 150:
        return 8
    if m >= 100:
        return 16
    return 48


def chunked(xs, n):
    return [xs[i:i + n] for i in range(0, len(xs), n)] or [[]]


def witness_chunks_def(lines, pre, base, pairs, chunk):
    """{pre}{base}Chunk{k} 정의들과 {pre}{base} := append를 쓴다.
    반환: 청크 수."""
    chunks = chunked(pairs, chunk)
    for k, ch in enumerate(chunks):
        lines.append(f"def {pre}{base}Chunk{k} : "
                     f"List (Nat × List Nat) := "
                     + fe.lean_list(ch, lambda fw:
                                    f"({fw[0]}, {fe.lean_list(fw[1])})"))
    joined = " ++ ".join(f"{pre}{base}Chunk{k}"
                          for k in range(len(chunks)))
    lines.append(f"def {pre}{base} : List (Nat × List Nat) := {joined}")
    return len(chunks)


def crit_seen_of(model):
    seen = {}
    for case in model["cases"]:
        if case["kind"] == "gen":
            seen[case["S"]] = (case["crit_fams"], case["crit_witnesses"])
    return seen


def emit_defs(out_dir, mi, model, witness_chunk):
    """Defs 모듈을 쓰고 (모듈명, m, fams 청크 수, crit 정보) 반환."""
    pre = f"erdos1011F40M{mi}"
    s = model["s"]
    E = [tuple(x) for x in model["edges"]]
    U, data = fe.model_data(s, E)
    lines = ["import ProofLab.Erdos1011StructuredGeneral",
             "set_option maxRecDepth 65536",
             "",
             f"/- 자동 생성 (farkas40_emit_shared.py): 모델 {mi} "
             f"({model['name']}, s={s}, e={model['e']}) 공통 데이터. "
             f"잎 파일들이 공유한다. -/",
             ""]
    lines.append(f"def {pre}Edges : List (Nat × Nat) := "
                 + fe.lean_list(E, lambda e: f"({e[0]}, {e[1]})"))
    lines.append(f"def {pre}U : List Nat := " + fe.lean_list(U))
    lines.append(f"def {pre}Data : Erdos1011ModelData := "
                 + fe.lean_list(data, lambda d:
                                f"({d[0]}, {d[1]}, "
                                f"{fe.lean_list(d[2])}, {d[3]})"))
    lines.append(f"def {pre}Fams : List Nat := "
                 + fe.lean_list(model["fams"]))
    nfam_chunks = witness_chunks_def(
        lines, pre, "FamWitnesses",
        list(zip(model["fams"], model["witnesses"])), witness_chunk)
    crit = {}
    for S, (cf, cw) in sorted(crit_seen_of(model).items()):
        lines.append(f"def {pre}CritFams{S} : List Nat := "
                     + fe.lean_list(cf))
        crit[S] = witness_chunks_def(
            lines, pre, f"CritWitnesses{S}",
            list(zip(cf, cw)), witness_chunk)
    lines.append("")
    mod = f"Erdos1011Farkas40Model{mi}Defs"
    with open(os.path.join(out_dir, mod + ".lean"), "w") as f:
        f.write("\n".join(lines))
    return mod, len(U), nfam_chunks, crit


def eq_theorems(mi, model, m):
    """U_eq/Data_eq/M_eq 정리 블록 (기존 _model_defs와 동일 명제)."""
    pre = f"erdos1011F40M{mi}"
    s = model["s"]
    return {
        "U_eq": ["set_option maxRecDepth 65536 in",
                 f"theorem {pre}_U_eq :",
                 f"    {pre}U = erdos1011IndepMasks {s} {pre}Edges "
                 f":= by",
                 "  decide +kernel", ""],
        "Data_eq": ["set_option maxRecDepth 65536 in",
                    f"theorem {pre}_Data_eq :",
                    f"    {pre}Data = erdos1011ModelDataOfU {pre}U "
                    f":= by",
                    "  decide +kernel", ""],
        "M_eq": ["set_option maxRecDepth 65536 in",
                 f"theorem {pre}_M_eq : {m} = {pre}Data.length := by",
                 "  decide +kernel", ""],
    }


def fams_witness_stmt(mi, model):
    pre = f"erdos1011F40M{mi}"
    s = model["s"]
    return [f"theorem {pre}_fams_witness :",
            f"    {pre}FamWitnesses.map Prod.fst = {pre}Fams ∧",
            f"    ∀ p ∈ {pre}FamWitnesses,",
            f"      {pre}Edges.all (fun e => p.2[e.1]! != p.2[e.2]!) "
            f"= true ∧",
            f"      erdos1011RainbowMask {s} {pre}U p.2 = p.1"]


def crit_witness_stmt(mi, model, S):
    pre = f"erdos1011F40M{mi}"
    s = model["s"]
    return [f"theorem {pre}_crit{S}_witness :",
            f"    {pre}CritWitnesses{S}.map Prod.fst = "
            f"{pre}CritFams{S} ∧",
            f"    ∀ p ∈ {pre}CritWitnesses{S},",
            f"      {pre}Edges.all (fun e => p.2[e.1]! != p.2[e.2]!) "
            f"= true ∧",
            f"      erdos1011HasRainbowSubset {s} {pre}U {S} p.2 "
            f"= false ∧",
            f"      erdos1011RainbowMask {s} {pre}U p.2 = p.1"]


def assemble_proof(pre, base, nchunks, map_thm, chunk_thm):
    """map 정리 + 청크 정리들로 witness 정리를 조립하는 증명 줄들."""
    joined = " ++ ".join(f"{pre}{base}Chunk{k}" for k in range(nchunks))
    lines = [f"  refine ⟨{map_thm}, ?_⟩",
             "  intro p hp",
             f"  have hp' : p ∈ {joined} := hp"]
    if nchunks == 1:
        lines.append(f"  exact {chunk_thm(0)} p hp'")
    else:
        # ++는 왼쪽 결합: mem_append는 마지막 청크부터 떼어낸다
        def rec(k, ind):
            # hp' : p ∈ Chunk0 ++ ... ++ Chunk{k}
            if k == 0:
                return [f"{ind}exact {chunk_thm(0)} p hp'"]
            out = [f"{ind}rcases List.mem_append.mp hp' with hp'|hp",
                   f"{ind}· " + rec(k - 1, ind + "  ")[0].lstrip()]
            out += rec(k - 1, ind + "  ")[1:]
            out.append(f"{ind}· exact {chunk_thm(k)} p hp")
            return out
        lines += rec(nchunks - 1, "  ")
    return lines


def write_module(out_dir, mod, imports, body_lines):
    lines = [f"import ProofLab.{i}" for i in imports]
    lines += ["set_option maxRecDepth 65536", ""] + body_lines
    if lines[-1] != "":
        lines.append("")
    with open(os.path.join(out_dir, mod + ".lean"), "w") as f:
        f.write("\n".join(lines))
    return mod


def emit_eq(out_dir, mi, model, m, nfam_chunks, crit):
    """Eq 모듈(들)을 쓰고 (Eq 모듈명, 생성 모듈 목록) 반환."""
    pre = f"erdos1011F40M{mi}"
    s = model["s"]
    defs_mod = f"Erdos1011Farkas40Model{mi}Defs"
    eq_mod = f"Erdos1011Farkas40Model{mi}Eq"
    eqs = eq_theorems(mi, model, m)
    large = m >= LARGE_M or len(model["fams"]) >= LARGE_FAMS
    if not large:
        body = []
        for name in ("U_eq", "Data_eq", "M_eq"):
            body += eqs[name]
        body += ["set_option maxRecDepth 65536 in"] \
            + fams_witness_stmt(mi, model) + ["    := by", "  decide +kernel", ""]
        for S in sorted(crit):
            body += ["set_option maxRecDepth 65536 in"] \
                + crit_witness_stmt(mi, model, S) \
                + ["    := by", "  decide +kernel", ""]
        return eq_mod, [write_module(out_dir, eq_mod, [defs_mod], body)]

    mods = []
    imports = []
    for name in ("U_eq", "Data_eq", "M_eq"):
        mod = f"Erdos1011Farkas40Model{mi}Eq{name}"
        mods.append(write_module(out_dir, mod, [defs_mod], eqs[name]))
        imports.append(mod)
    for k in range(nfam_chunks):
        mod = f"Erdos1011Farkas40Model{mi}FamsChunk{k}"
        body = [f"theorem {pre}_fams_chunk{k} :",
                f"    ∀ p ∈ {pre}FamWitnessesChunk{k},",
                f"      {pre}Edges.all (fun e => p.2[e.1]! != "
                f"p.2[e.2]!) = true ∧",
                f"      erdos1011RainbowMask {s} {pre}U p.2 = p.1 "
                f":= by",
                "  decide +kernel", ""]
        mods.append(write_module(out_dir, mod, [defs_mod], body))
        imports.append(mod)
    mod = f"Erdos1011Farkas40Model{mi}EqFamsMap"
    body = [f"theorem {pre}_fams_map : {pre}FamWitnesses.map "
            f"Prod.fst = {pre}Fams := by",
            "  decide +kernel", ""]
    mods.append(write_module(out_dir, mod, [defs_mod], body))
    imports.append(mod)
    # crit 청크/맵 (gen 케이스; 현재 체크포인트는 crit 족이 비어 있다)
    for S, nch in sorted(crit.items()):
        for k in range(nch):
            mod = f"Erdos1011Farkas40Model{mi}Crit{S}Chunk{k}"
            body = [f"theorem {pre}_crit{S}_chunk{k} :",
                    f"    ∀ p ∈ {pre}CritWitnesses{S}Chunk{k},",
                    f"      {pre}Edges.all (fun e => p.2[e.1]! != "
                    f"p.2[e.2]!) = true ∧",
                    f"      erdos1011HasRainbowSubset {s} {pre}U {S} "
                    f"p.2 = false ∧",
                    f"      erdos1011RainbowMask {s} {pre}U p.2 = p.1 "
                    f":= by",
                    "  decide +kernel", ""]
            mods.append(write_module(out_dir, mod, [defs_mod], body))
            imports.append(mod)
        mod = f"Erdos1011Farkas40Model{mi}EqCrit{S}Map"
        body = [f"theorem {pre}_crit{S}_map : "
                f"{pre}CritWitnesses{S}.map Prod.fst = "
                f"{pre}CritFams{S} := by",
                "  decide +kernel", ""]
        mods.append(write_module(out_dir, mod, [defs_mod], body))
        imports.append(mod)
    body = fams_witness_stmt(mi, model) + ["    := by"] + assemble_proof(
        pre, "FamWitnesses", nfam_chunks, f"{pre}_fams_map",
        lambda k: f"{pre}_fams_chunk{k}") + [""]
    for S, nch in sorted(crit.items()):
        body += crit_witness_stmt(mi, model, S) + ["    := by"] \
            + assemble_proof(pre, f"CritWitnesses{S}", nch,
                             f"{pre}_crit{S}_map",
                             lambda k, S=S: f"{pre}_crit{S}_chunk{k}") \
            + [""]
    mods.append(write_module(out_dir, eq_mod, imports, body))
    return eq_mod, mods


def emit_leaves(out_dir, mi, model, m, eq_mod):
    """잎 파일들을 쓰고 모듈 목록 반환."""
    pre = f"erdos1011F40M{mi}"
    items = []
    for ci, case in enumerate(model["cases"]):
        for li, leaf in enumerate(case["leaves"]):
            cert_bytes = len(fe.lean_cert(
                sorted(leaf["cert"], key=lambda e: e[0]))) \
                + len(fe.lean_cert(
                    sorted(leaf["bcert"], key=lambda e: e[0])))
            items.append((ci, case, li, leaf, cert_bytes))
    cap = leaves_cap(m, len(model["fams"]))
    chunks, cur, cur_bytes = [], [], 0
    for it in items:
        if cur and (len(cur) >= cap
                    or cur_bytes + it[4] > CERT_BYTES_PER_FILE):
            chunks.append(cur)
            cur, cur_bytes = [], 0
        cur.append(it)
        cur_bytes += it[4]
    if cur:
        chunks.append(cur)
    mods = []
    for p, chunk in enumerate(chunks):
        lines = [f"/- 자동 생성 (farkas40_emit_shared.py): 모델 {mi} "
                 f"잎 {len(chunk)}개 (파트 {p}). -/", ""]
        for ci, case, li, leaf, _ in chunk:
            fe._leaf_theorem(lines, "erdos1011F40", pre, m, mi, model,
                             ci, case, li, leaf)
        mod = f"Erdos1011Farkas40Model{mi}Leaves{p}"
        mods.append(write_module(out_dir, mod, [eq_mod], lines))
    return mods


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--cases-jsonl", default=CASES_JSONL)
    ap.add_argument("--only-models", default="")
    ap.add_argument("--witness-chunk", type=int, default=50)
    ap.add_argument("--force", action="store_true",
                    help="기존 Batch 파일이 있는 디렉터리에도 쓴다")
    args = ap.parse_args()

    out_dir = os.path.abspath(args.out_dir)
    os.makedirs(out_dir, exist_ok=True)
    if glob.glob(os.path.join(out_dir,
                              "Erdos1011Farkas40Batch*.lean")) \
            and not args.force:
        sys.exit("거부: out-dir에 기존 Farkas40Batch 파일이 있다 "
                 "(빌드 루프 충돌 방지). --force로 강제 가능.")
    for old in glob.glob(os.path.join(
            out_dir, "Erdos1011Farkas40Model*.lean")):
        os.remove(old)

    recs = [json.loads(line) for line in open(args.cases_jsonl)]
    recs.sort(key=lambda r: r["index"])
    only = {int(x) for x in args.only_models.split(",") if x}
    modules, total_leaves, large_models = [], 0, 0
    for r in recs:
        mi, model = r["index"], r["model"]
        if only and mi not in only:
            continue
        defs_mod, m, nfam_chunks, crit = emit_defs(
            out_dir, mi, model, args.witness_chunk)
        if m >= LARGE_M or len(model["fams"]) >= LARGE_FAMS:
            large_models += 1
        eq_mod, eq_mods = emit_eq(out_dir, mi, model, m,
                                  nfam_chunks, crit)
        leaf_mods = emit_leaves(out_dir, mi, model, m, eq_mod)
        modules += [defs_mod] + eq_mods + leaf_mods
        total_leaves += sum(len(c["leaves"]) for c in model["cases"])
    with open(os.path.join(out_dir, "farkas40_shared_modules.txt"),
              "w") as f:
        f.write("\n".join(modules) + "\n")
    total_bytes = sum(os.path.getsize(os.path.join(out_dir, mod + ".lean"))
                      for mod in modules)
    biggest = max(modules, key=lambda mod: os.path.getsize(
        os.path.join(out_dir, mod + ".lean")))
    print(f"models={len([r for r in recs if not only or r['index'] in only])} "
          f"large={large_models} leaves={total_leaves} "
          f"modules={len(modules)} total={total_bytes/1e6:.1f}MB "
          f"biggest={biggest} "
          f"{os.path.getsize(os.path.join(out_dir, biggest + '.lean'))//1024}KB")


if __name__ == "__main__":
    main()
