#!/usr/bin/env python3
"""큰 Farkas 배치 파일을 잎 단위로 쪼갠다 (메모리 부족 대응).

공통 블록(모델 정의·witness 정리)은 각 파트에 복사하고, 잎 정리만
나눈다. 이름 충돌을 피하려고 erdos1011F40 식별자에 파트 접미사를
붙인다. 사용법: split_batch.py <batch.lean> <parts>
"""
import re
import sys


def split(src, parts):
    text = open(src).read()
    lines = text.splitlines(True)
    blocks, cur = [], []

    def is_start(l):
        return l.startswith(("def ", "theorem ", "set_option ",
                             "import ", "/-"))

    for l in lines:
        if (is_start(l) and cur
                and not cur[-1].startswith("/--")
                and not (cur[0].startswith("set_option")
                         and "theorem" not in "".join(cur))):
            blocks.append("".join(cur))
            cur = [l]
        else:
            cur.append(l)
    if cur:
        blocks.append("".join(cur))
    common = [b for b in blocks if "_infeasible" not in b]
    leaves = [b for b in blocks if "_infeasible" in b]
    # 공통 블록을 모델별로 나눠, 파트에 필요한 모델만 넣는다.
    def models_of(b):
        return set(re.findall(r"erdos1011F40M(\d+)B", b))
    header = [b for b in common if not models_of(b)]
    by_model = {}
    for b in common:
        for mi in models_of(b):
            by_model.setdefault(mi, []).append(b)
    base = src.replace(".lean", "")
    out_files = []
    for k in range(parts):
        sub = leaves[k::parts]
        need = set()
        for b in sub:
            need |= models_of(b)
        part_common = header + [b for mi in sorted(need, key=int)
                                for b in by_model.get(mi, [])]
        out = "".join(part_common + sub).replace(
            "erdos1011F40", f"erdos1011F40P{k}")
        if "\nset_option maxRecDepth 65536\n" not in out:
            out = out.replace(
                "import ProofLab.Erdos1011StructuredGeneral\n",
                "import ProofLab.Erdos1011StructuredGeneral\n"
                "set_option maxRecDepth 65536\n", 1)
        path = f"{base}Part{k}.lean"
        open(path, "w").write(out)
        out_files.append(path)
        print(path, len(sub), "leaves", len(out))
    return out_files


if __name__ == "__main__":
    split(sys.argv[1], int(sys.argv[2]))
