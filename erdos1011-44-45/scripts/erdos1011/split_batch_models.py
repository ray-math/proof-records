#!/usr/bin/env python3
"""큰 Farkas 배치를 모델 공통 모듈 + 잎 파트로 쪼갠다 (OOM 대응).

진단 (2026-12-21, Batch21 모델 104): 잎 4개/2개 파트도, 모델 공통
모듈 하나로도 OOM(exit 137). 범인은 fams_witness의 decide +kernel
하나로 witness 450개 전부를 검사하는 것과, 파트마다 Data 리터럴·
eq 검사를 복사하는 구조였다. Defs 단독(79s), U_eq/Data_eq/M_eq
단독, witness 25개 청크 단독(16s)은 모두 빌드된다.

구조 (모델 m마다):
  ...Model{m}Defs.lean        def 4개 + FamWitnessesChunk{k} +
                               FamWitnesses := 청크들의 append
  ...Model{m}EqU_eq.lean 등   eq 정리 3개를 각각 단독 모듈로
  ...Model{m}FamsChunk{k}.lean witness 50개씩 검사
  ...Model{m}EqFamsMap.lean   map Prod.fst = Fams 검사
  ...Model{m}Eq.lean          위를 import해 fams_witness 조립
잎 파트 ...Part{k}.lean은 Eq 모듈을 import해 잎 정리만 담는다.
식별자는 원본 배치 이름 그대로다. 빌드는 lake build -j1 순차로.

사용법: split_batch_models.py <batch.lean> <parts> [모델=첫배치 ...]
"""
import re
import sys

CHUNK = 50


def blocks_of(text):
    lines = text.splitlines(True)
    blocks, cur = [], []

    def is_start(l):
        return l.startswith(("def ", "theorem ", "set_option ",
                             "import ", "/-"))

    for l in lines:
        only_option = all(x.startswith("set_option") or not x.strip()
                          for x in cur)
        if (is_start(l) and cur
                and not cur[-1].startswith("/--")
                and not (only_option
                         and l.startswith(("theorem ", "/--")))):
            blocks.append("".join(cur))
            cur = [l]
        else:
            cur.append(l)
    if cur:
        blocks.append("".join(cur))
    return blocks


def split_list_literal(s):
    """'[a, b, ...]' 문자열을 최상위 원소들로 나눈다."""
    assert s.startswith("[") and s.rstrip().endswith("]")
    body = s[s.index("[") + 1:s.rindex("]")]
    elems, depth, cur = [], 0, ""
    for ch in body:
        if ch in "[(":
            depth += 1
        elif ch in "])":
            depth -= 1
        if ch == "," and depth == 0:
            elems.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        elems.append(cur.strip())
    return elems


def split(src, parts, alias=None):
    alias = alias or {}
    text = open(src).read()
    blocks = blocks_of(text)
    common = [b for b in blocks if "_infeasible" not in b]
    leaves = [b for b in blocks if "_infeasible" in b]

    def models_of(b):
        return set(re.findall(r"erdos1011F40M(\d+)B", b))

    header = [b for b in common if not models_of(b)]
    import_lines = [l for b in header for l in b.splitlines(True)
                    if l.startswith("import ")]
    base = src.replace(".lean", "")
    mod_base = base.split("/")[-1]
    batch = re.search(r"Batch(\d+)$", mod_base).group(1)

    models = sorted({m for b in common for m in models_of(b)}, key=int)
    for m in models:
        defs = [b for b in common if models_of(b) == {m}
                and b.startswith("def ")]
        eqs = [b for b in common if models_of(b) == {m}
               and "theorem " in b]
        # CritFams/CritWitnesses/_crit*_witness가 붙은 모델도 있다.
        assert len(defs) >= 5 and len(eqs) >= 4, (m, len(defs), len(eqs))
        wit = [b for b in defs if "FamWitnesses :" in b][0]
        plain = [b for b in defs if "FamWitnesses :" not in b]
        lit = wit.split(":=", 1)[1].strip()
        elems = split_list_literal(lit)
        chunks = [elems[i:i + CHUNK] for i in range(0, len(elems), CHUNK)]
        if not chunks:
            chunks = [[]]
        pre = f"erdos1011F40M{m}B{batch}"
        first = alias.get(m)  # 같은 모델이 앞 배치에 있으면 별칭 재사용
        defs_path = f"{base}Model{m}Defs.lean"
        with open(defs_path, "w") as f:
            if first:
                f.write(f"import ProofLab.Erdos1011Farkas40Batch{first}"
                        f"Model{m}Defs\n")
            else:
                f.write("".join(import_lines))
            f.write("set_option maxRecDepth 65536\n\n")
            if first:
                for b in plain:
                    dm = re.match(r"def (\S+) : (.+?) :=", b, re.S)
                    name, typ = dm.group(1), dm.group(2)
                    if "Crit" in name:
                        f.write(b)
                    else:
                        suffix = name[len(pre):]
                        f.write(f"def {name} : {typ} := "
                                f"erdos1011F40M{m}B{first}{suffix}\n")
            else:
                f.write("".join(plain))
            for k, ch in enumerate(chunks):
                if first:
                    f.write(f"def {pre}FamWitnessesChunk{k} : "
                            f"List (Nat × List Nat) := "
                            f"erdos1011F40M{m}B{first}FamWitnessesChunk{k}\n")
                else:
                    f.write(f"def {pre}FamWitnessesChunk{k} : "
                            f"List (Nat × List Nat) := "
                            f"[{', '.join(ch)}]\n")
            if first:
                f.write(f"def {pre}FamWitnesses : List (Nat × List Nat) "
                        f":= erdos1011F40M{m}B{first}FamWitnesses\n")
            else:
                joined = f"{pre}FamWitnessesChunk{len(chunks) - 1}"
                for k in range(len(chunks) - 2, -1, -1):
                    joined = f"{pre}FamWitnessesChunk{k} ++ ({joined})"
                f.write(f"def {pre}FamWitnesses : List (Nat × List Nat) "
                        f":= {joined}\n")
        print(defs_path, f"witnesses {len(elems)} chunks {len(chunks)}")

        eq_mods = []
        eq_texts = []  # 별칭 모델은 Eq 파일 하나에 전부 넣는다
        s_val = None
        fams_block = None
        for b in eqs:
            name = re.search(r"theorem \S+?_(\w+) :", b).group(1)
            if name == "fams_witness":
                fams_block = b
                s_val = re.search(r"erdos1011RainbowMask (\d+)", b).group(1)
                continue
            if first and name in ("U_eq", "Data_eq", "M_eq"):
                stmt = b.split(":= by")[0]
                stmt = re.sub(r"^set_option.*\n", "", stmt, flags=re.M)
                eq_texts.append(stmt.rstrip() + " :=\n  "
                                f"erdos1011F40M{m}B{first}_{name}\n")
                continue
            if first:  # crit*_witness: 원본 블록 그대로 (빈 witness)
                eq_texts.append(b)
                continue
            mod = f"{mod_base}Model{m}Eq{name}"
            with open(f"{base}Model{m}Eq{name}.lean", "w") as f:
                f.write(f"import ProofLab.{mod_base}Model{m}Defs\n")
                f.write("set_option maxRecDepth 65536\n\n")
                f.write(b)
            eq_mods.append(mod)
        # witness 청크 검사
        for k in range(len(chunks)):
            text = (f"theorem {pre}_fams_chunk{k} :\n"
                    f"    ∀ p ∈ {pre}FamWitnessesChunk{k},\n"
                    f"      {pre}Edges.all (fun e => p.2[e.1]! != p.2[e.2]!) "
                    f"= true ∧\n"
                    f"      erdos1011RainbowMask {s_val} {pre}U p.2 "
                    f"= p.1 := by\n  "
                    + (f"exact erdos1011F40M{m}B{first}_fams_chunk{k}\n"
                       if first else "decide +kernel\n"))
            if first:
                eq_texts.append(text)
                continue
            mod = f"{mod_base}Model{m}FamsChunk{k}"
            with open(f"{base}Model{m}FamsChunk{k}.lean", "w") as f:
                f.write(f"import ProofLab.{mod_base}Model{m}Defs\n")
                f.write("set_option maxRecDepth 65536\n\n")
                f.write(text)
            eq_mods.append(mod)
        # map 검사
        proof = (f"exact erdos1011F40M{m}B{first}_fams_map"
                 if first else "decide +kernel")
        text = (f"theorem {pre}_fams_map : {pre}FamWitnesses.map "
                f"Prod.fst = {pre}Fams := by\n  {proof}\n")
        if first:
            eq_texts.append(text)
        else:
            mod = f"{mod_base}Model{m}EqFamsMap"
            with open(f"{base}Model{m}EqFamsMap.lean", "w") as f:
                f.write(f"import ProofLab.{mod_base}Model{m}Defs\n")
                f.write("set_option maxRecDepth 65536\n\n")
                f.write(text)
            eq_mods.append(mod)
        # Eq 조립 모듈: fams_witness 원본 명제, 증명은 청크 결합
        stmt = fams_block.split(":= by")[0]
        stmt = re.sub(r"^set_option.*\n", "", stmt, flags=re.M)
        with open(f"{base}Model{m}Eq.lean", "w") as f:
            if first:
                f.write(f"import ProofLab.{mod_base}Model{m}Defs\n")
                f.write(f"import ProofLab.Erdos1011Farkas40Batch{first}"
                        f"Model{m}Eq\n")
            for mod in eq_mods:
                f.write(f"import ProofLab.{mod}\n")
            f.write("set_option maxRecDepth 65536\n\n")
            for text in eq_texts:
                f.write(text + "\n")
            f.write(stmt.rstrip() + " := by\n")
            f.write(f"  refine ⟨{pre}_fams_map, ?_⟩\n")
            f.write("  intro p hp\n")
            joined = f"{pre}FamWitnessesChunk{len(chunks) - 1}"
            for k in range(len(chunks) - 2, -1, -1):
                joined = f"{pre}FamWitnessesChunk{k} ++ ({joined})"
            f.write(f"  have hp : p ∈ {joined} := hp\n")
            for k in range(len(chunks) - 1):
                f.write("  rcases List.mem_append.mp hp with hp|hp\n")
                f.write(f"  · exact {pre}_fams_chunk{k} p hp\n")
            f.write(f"  exact {pre}_fams_chunk{len(chunks) - 1} p hp\n")
        print(f"{base}Model{m}Eq.lean", "imports", len(eq_mods))

    for k in range(parts):
        sub = leaves[k::parts]
        need = sorted({m for b in sub for m in models_of(b)}, key=int)
        path = f"{base}Part{k}.lean"
        with open(path, "w") as f:
            for m in need:
                f.write(f"import ProofLab.{mod_base}Model{m}Eq\n")
            f.write("set_option maxRecDepth 65536\n\n")
            f.write("".join(sub))
        print(path, len(sub), "leaves, models", need)


if __name__ == "__main__":
    # 추가 인자: 모델=첫배치 별칭 (예: 105=21 111=24)
    alias = dict(a.split("=") for a in sys.argv[3:])
    split(sys.argv[1], int(sys.argv[2]), alias)
