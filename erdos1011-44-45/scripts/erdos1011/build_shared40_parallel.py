#!/usr/bin/env python3
"""Farkas40 공유형 모듈(3,337개)을 의존 그래프 기반 병렬 빌드한다.

순차판(build_shared40_sequential.py)과의 차이:
- lake를 거치지 않고 lean을 직접 호출 (모듈당 lake 오버헤드 제거,
  동시 lake 호출의 락 경합 회피). olean/ilean은 임시 파일에 쓰고
  성공 시 원자적으로 교체한다.
- import를 파싱해 의존 모듈이 모두 끝난 모듈만 실행한다.
- 워커 수 기본 3. 실행 중 lean 프로세스들의 RSS 합이 한도
  (기본 4.2GB)를 넘으면 새 모듈을 띄우지 않고 기다린다.
  단, 실행 중인 게 하나도 없으면 무조건 하나는 띄운다.
- olean이 소스보다 새것이면 건너뛴다. 실패 모듈의 의존 모듈은 skip.
로그: /tmp/farkas40-parallel-build.log
사용법: build_shared40_parallel.py [워커수] [RSS한도GB]
"""
import glob
import os
import re
import subprocess
import sys
import time

ROOT = os.path.expanduser("~/workspace/proactivity/proof-lab")
LOG = "/tmp/farkas40-parallel-build.log"
PREFIX = "Erdos1011Farkas40Model"


def lean_path():
    pkgs = ["Cli", "batteries", "Qq", "aesop", "proofwidgets",
            "importGraph", "LeanSearchClient", "plausible", "mathlib"]
    parts = [f"{ROOT}/.lake/packages/{p}/.lake/build/lib/lean" for p in pkgs]
    parts.append(f"{ROOT}/.lake/build/lib/lean")
    tc = glob.glob(os.path.expanduser(
        "~/.elan/toolchains/leanprover--lean4---*/lib/lean"))
    parts.extend(sorted(tc))
    return ":".join(parts)


def rss_bytes(pid):
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) * 1024
    except OSError:
        pass
    return 0


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    rss_limit = int(float(sys.argv[2]) * 1024**3) if len(sys.argv) > 2 \
        else int(4.2 * 1024**3)
    files = glob.glob(f"{ROOT}/ProofLab/{PREFIX}*.lean")
    names = [os.path.basename(f)[:-5] for f in files]

    def is_done(n):
        src = f"{ROOT}/ProofLab/{n}.lean"
        olean = f"{ROOT}/.lake/build/lib/lean/ProofLab/{n}.olean"
        return os.path.exists(olean) and \
            os.path.getmtime(olean) > os.path.getmtime(src)

    pending = {n for n in names if not is_done(n)}
    total = len(names)
    already = total - len(pending)
    deps = {}
    for n in pending:
        with open(f"{ROOT}/ProofLab/{n}.lean") as f:
            head = f.read(4096)
        deps[n] = {m for m in re.findall(
            r"^import ProofLab\.(\w+)", head, re.M)} & pending

    os.makedirs(f"{ROOT}/.lake/build/f40tmp", exist_ok=True)
    env = dict(os.environ,
               PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"],
               LEAN_PATH=lean_path())
    done = failed = skipped = 0
    failed_set = set()
    running = {}  # pid -> (name, popen, t0, tmp_olean, tmp_ilean)
    t_start = time.time()

    with open(LOG, "a") as log:
        def emit(msg):
            log.write(msg + "\n")
            log.flush()

        emit(f"START parallel workers={workers} rss_limit={rss_limit/1024**3:.1f}GB "
             f"modules={total} already_done={already} pending={len(pending)} "
             f"{time.strftime('%F %T')}")
        while pending or running:
            # 실패한 의존 모듈이 있는 pending은 skip 전파
            bad = [n for n in pending if deps[n] & failed_set]
            for n in bad:
                pending.discard(n)
                failed_set.add(n)
                skipped += 1
                emit(f"SKIP {n} (failed dependency)")
            # 실행 가능 모듈 투입
            unfinished = pending | {v[0] for v in running.values()}
            ready = sorted(n for n in pending
                           if not (deps[n] & unfinished))
            for n in ready:
                if len(running) >= workers:
                    break
                rss = sum(rss_bytes(pid) for pid in running)
                if running and rss > rss_limit:
                    break
                tmp_o = f"{ROOT}/.lake/build/f40tmp/{n}.olean"
                tmp_i = f"{ROOT}/.lake/build/f40tmp/{n}.ilean"
                p = subprocess.Popen(
                    ["lean", "-j1", "-o", tmp_o, "-i", tmp_i,
                     f"ProofLab/{n}.lean"],
                    cwd=ROOT, env=env,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True)
                running[p.pid] = (n, p, time.time(), tmp_o, tmp_i)
                pending.discard(n)
            if not running:
                if pending:
                    emit(f"STUCK pending={len(pending)} (dependency cycle?)")
                    break
                continue
            time.sleep(2)
            for pid, (n, p, t0, tmp_o, tmp_i) in list(running.items()):
                rc = p.poll()
                if rc is None:
                    continue
                out = p.stdout.read() if p.stdout else ""
                dt = time.time() - t0
                del running[pid]
                if rc == 0 and os.path.exists(tmp_o):
                    dst_o = f"{ROOT}/.lake/build/lib/lean/ProofLab/{n}.olean"
                    dst_i = f"{ROOT}/.lake/build/lib/lean/ProofLab/{n}.ilean"
                    os.replace(tmp_o, dst_o)
                    if os.path.exists(tmp_i):
                        os.replace(tmp_i, dst_i)
                    done += 1
                    emit(f"OK {already+done}/{total} {n} {dt:.1f}s "
                         f"running={len(running)}")
                else:
                    failed += 1
                    failed_set.add(n)
                    for tmp in (tmp_o, tmp_i):
                        if os.path.exists(tmp):
                            os.remove(tmp)
                    emit(f"FAIL {n} {dt:.1f}s rc={rc}\n{out[-2000:]}")
        emit(f"END done={done} skipped={skipped} failed={failed} "
             f"elapsed={time.time()-t_start:.0f}s {time.strftime('%F %T')}")
    print(f"done={done} skipped={skipped} failed={failed}")


if __name__ == "__main__":
    main()
