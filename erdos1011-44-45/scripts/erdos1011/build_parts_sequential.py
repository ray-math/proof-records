#!/usr/bin/env python3
"""Farkas40 Batch21~32 모델/파트 모듈을 의존 순서대로 순차 빌드한다.

lake build에 다중 모듈을 주면 병렬로 lean이 떠서 OOM이 나므로,
모듈 하나씩 lake build <mod>:olean 을 호출한다. 이미 olean이 있고
소스보다 새것이면 건너뛴다. 실패하면 즉시 멈추고 로그에 남긴다.
사용법: build_parts_sequential.py [batch ...]  (기본 21..32)
로그: /tmp/farkas-parts-build2.log
"""
import glob
import os
import re
import subprocess
import sys
import time

ROOT = os.path.expanduser("~/workspace/proactivity/proof-lab")
LOG = "/tmp/farkas-parts-build2.log"


def rank(name):
    if name.endswith("Defs"):
        return 0
    if "FamsChunk" in name:
        return 2
    if name.endswith("EqFamsMap"):
        return 3
    if re.search(r"Model\d+Eq$", name):
        return 4
    if "Part" in name:
        return 5
    return 1  # EqU_eq / EqData_eq / EqM_eq / Eqcrit*_witness


def modules(batches):
    out = []
    for b in batches:
        files = (glob.glob(f"{ROOT}/ProofLab/Erdos1011Farkas40Batch{b}Model*.lean")
                 + glob.glob(f"{ROOT}/ProofLab/Erdos1011Farkas40Batch{b}Part*.lean"))
        names = [os.path.basename(f)[:-5] for f in files]
        def key(n):
            model = re.search(r"Model(\d+)", n)
            num = re.search(r"(?:Chunk|Part)(\d+)$", n)
            return (rank(n), int(model.group(1)) if model else 0,
                    int(num.group(1)) if num else 0, n)
        out += sorted(names, key=key)
    return out


def main():
    batches = [int(x) for x in sys.argv[1:]] or list(range(21, 33))
    mods = modules(batches)
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin")
               + ":" + os.environ["PATH"])
    with open(LOG, "a") as log:
        log.write(f"START batches={batches} modules={len(mods)} "
                  f"{time.strftime('%F %T')}\n")
        log.flush()
        for i, name in enumerate(mods):
            src = f"{ROOT}/ProofLab/{name}.lean"
            olean = f"{ROOT}/.lake/build/lib/lean/ProofLab/{name}.olean"
            if (os.path.exists(olean)
                    and os.path.getmtime(olean) > os.path.getmtime(src)):
                print(f"[{i+1}/{len(mods)}] SKIP {name}", flush=True)
                continue
            t0 = time.time()
            r = subprocess.run(
                ["lake", "build", f"ProofLab.{name}:olean"],
                cwd=ROOT, env=env, capture_output=True, text=True)
            dt = int(time.time() - t0)
            if r.returncode == 0:
                msg = f"[{i+1}/{len(mods)}] OK {name} {dt}s"
                print(msg, flush=True)
                log.write(msg + "\n")
            else:
                msg = f"[{i+1}/{len(mods)}] FAIL {name} {dt}s rc={r.returncode}"
                print(msg, flush=True)
                log.write(msg + "\n" + r.stdout[-3000:] + r.stderr[-3000:])
                log.flush()
                return 1
            log.flush()
        log.write(f"DONE batches={batches} {time.strftime('%F %T')}\n")
    print("DONE", batches)
    return 0


if __name__ == "__main__":
    sys.exit(main())
