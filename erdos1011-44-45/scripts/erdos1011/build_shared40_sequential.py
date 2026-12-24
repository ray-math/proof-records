#!/usr/bin/env python3
"""Farkas40 공유형 모듈(3,337개)을 의존 순서대로 순차 빌드한다.

lake에 다중 모듈을 주면 병렬 lean이 떠서 OOM이 나므로 모듈 하나씩
lake build <mod>:olean 호출. olean이 소스보다 새것이면 건너뛴다.
실패 모듈은 기록하고 건너뛰되, 의존 모듈도 skip한다.
로그: /tmp/farkas40-shared-build.log
사용법: build_shared40_sequential.py [시작모델 끝모델]
"""
import glob
import os
import re
import subprocess
import sys
import time

ROOT = os.path.expanduser("~/workspace/proactivity/proof-lab")
LOG = "/tmp/farkas40-shared-build.log"


def rank(name):
    if name.endswith("Defs"):
        return 0
    if "FamsChunk" in name:
        return 2
    if name.endswith("EqFamsMap"):
        return 3
    if re.search(r"Model\d+Eq$", name):
        return 4
    if "Leaves" in name:
        return 5
    return 1  # EqU_eq / EqData_eq / EqM_eq


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    files = glob.glob(f"{ROOT}/ProofLab/Erdos1011Farkas40Model*.lean")
    names = [os.path.basename(f)[:-5] for f in files]

    def model(n):
        m = re.search(r"Model(\d+)", n)
        return int(m.group(1)) if m else 0

    names = [n for n in names if lo <= model(n) <= hi]

    def key(n):
        num = re.search(r"(?:Chunk|Leaves)(\d+)$", n)
        return (rank(n), model(n), int(num.group(1)) if num else 0, n)

    mods = sorted(names, key=key)
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin")
               + ":" + os.environ["PATH"])
    failed_models = set()
    done = skipped = failed = 0
    t0 = time.time()
    with open(LOG, "a") as log:
        log.write(f"START models={lo}..{hi} modules={len(mods)} "
                  f"{time.strftime('%F %T')}\n")
        log.flush()
        for i, name in enumerate(mods):
            if model(name) in failed_models:
                skipped += 1
                continue
            src = f"{ROOT}/ProofLab/{name}.lean"
            olean = f"{ROOT}/.lake/build/lib/lean/ProofLab/{name}.olean"
            if os.path.exists(olean) and os.path.getmtime(olean) > os.path.getmtime(src):
                skipped += 1
                continue
            t = time.time()
            r = subprocess.run(
                ["lake", "build", f"ProofLab.{name}:olean"],
                cwd=ROOT, env=env, capture_output=True, text=True)
            dt = time.time() - t
            if r.returncode == 0:
                done += 1
                log.write(f"OK {i+1}/{len(mods)} {name} {dt:.1f}s\n")
            else:
                failed += 1
                failed_models.add(model(name))
                log.write(f"FAIL {i+1}/{len(mods)} {name} {dt:.1f}s "
                          f"rc={r.returncode}\n{r.stdout[-2000:]}{r.stderr[-2000:]}\n")
            log.flush()
        log.write(f"END done={done} skipped={skipped} failed={failed} "
                  f"failed_models={sorted(failed_models)} "
                  f"elapsed={time.time()-t0:.0f}s {time.strftime('%F %T')}\n")
    print(f"done={done} skipped={skipped} failed={failed} "
          f"failed_models={sorted(failed_models)}")


if __name__ == "__main__":
    main()
