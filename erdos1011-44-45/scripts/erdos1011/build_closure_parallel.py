#!/usr/bin/env python3
"""지정한 ProofLab 모듈의 의존 폐포를 병렬 빌드한다.

build_shared40_parallel.py 패턴 재사용:
- lake 없이 lean 직접 호출, olean/ilean 임시 파일 -> 성공 시 원자 교체.
- import 파싱으로 의존이 끝난 모듈만 실행. 워커 수/RSS 합 한도.
- olean이 소스보다 새것이면 skip. 실패 모듈의 의존 모듈은 skip 전파.
사용법: build_closure_parallel.py <RootModule> [워커수] [RSS한도GB] [로그경로]
예: build_closure_parallel.py Erdos1011Branches4544 2 4.2 /tmp/build45.log
"""
import glob
import os
import re
import subprocess
import sys
import time

_here = os.path.dirname(os.path.abspath(__file__))
_candidates = [os.environ.get("PROOF_LAB_ROOT", ""),
               os.path.dirname(os.path.dirname(_here)),
               os.path.expanduser("~/workspace/proactivity/proof-lab")]
ROOT = next(p for p in _candidates
            if p and os.path.isdir(os.path.join(p, "ProofLab")))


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
    # macOS에는 /proc이 없다. ps로 읽지 않으면 RSS 한도가 무력해진다
    # (2026-12-23 맥미니 n=44 빌드 정체 원인 중 하나).
    try:
        out = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)],
                             capture_output=True, text=True, timeout=5)
        return int(out.stdout.strip() or 0) * 1024
    except (OSError, ValueError, subprocess.SubprocessError):
        return 0


# decide +kernel로 큰 구간을 검사하는 모듈은 메모리를 수 GB씩 쓴다.
# 이런 모듈이 여럿 겹치면 클라우드에서는 OOM(rc=-9), 맥에서는
# 메모리 압박으로 사실상 멈춘다. 동시 실행 수를 제한한다.
HEAVY_RE = re.compile(r"(Ext\d+|Q\d+)(Batch|HitBatch)\d+(Part\d+)?$")


def is_heavy(n):
    return bool(HEAVY_RE.search(n))


def main():
    root = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    rss_limit = int(float(sys.argv[3]) * 1024**3) if len(sys.argv) > 3 \
        else int(4.2 * 1024**3)
    log_path = sys.argv[4] if len(sys.argv) > 4 else "/tmp/build-closure.log"
    # 무거운 모듈 동시 실행 한도. 기본값: 워커 2개 이하면 1개(혼자 실행),
    # 그보다 많으면 2개. 5번째 인자로 바꿀 수 있다.
    heavy_limit = int(sys.argv[5]) if len(sys.argv) > 5 else \
        (1 if workers <= 2 else 2)

    def imports_of(n):
        p = f"{ROOT}/ProofLab/{n}.lean"
        if not os.path.exists(p):
            return []
        with open(p, errors="ignore") as f:
            head = f.read(8192)
        return re.findall(r"^import ProofLab\.(\w+)", head, re.M)

    closure = set()
    stack = [root]
    while stack:
        x = stack.pop()
        if x in closure or not os.path.exists(f"{ROOT}/ProofLab/{x}.lean"):
            continue
        closure.add(x)
        stack += imports_of(x)

    def is_done(n):
        src = f"{ROOT}/ProofLab/{n}.lean"
        olean = f"{ROOT}/.lake/build/lib/lean/ProofLab/{n}.olean"
        return os.path.exists(olean) and \
            os.path.getmtime(olean) > os.path.getmtime(src)

    pending = {n for n in closure if not is_done(n)}
    total = len(closure)
    already = total - len(pending)
    deps = {n: set(imports_of(n)) & pending for n in pending}

    tmpdir = f"{ROOT}/.lake/build/closuretmp"
    os.makedirs(tmpdir, exist_ok=True)
    os.makedirs(f"{ROOT}/.lake/build/lib/lean/ProofLab", exist_ok=True)
    env = dict(os.environ,
               PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"],
               LEAN_PATH=lean_path())
    done = failed = skipped = 0
    failed_set = set()
    running = {}
    t_start = time.time()

    with open(log_path, "a") as log:
        def emit(msg):
            log.write(msg + "\n")
            log.flush()
            print(msg, flush=True)

        emit(f"START closure root={root} workers={workers} "
             f"rss_limit={rss_limit/1024**3:.1f}GB heavy_limit={heavy_limit} "
             f"modules={total} "
             f"already_done={already} pending={len(pending)} "
             f"{time.strftime('%F %T')}")
        while pending or running:
            bad = [n for n in pending if deps[n] & failed_set]
            for n in bad:
                pending.discard(n)
                failed_set.add(n)
                skipped += 1
                emit(f"SKIP {n} (failed dependency)")
            unfinished = pending | {v[0] for v in running.values()}
            ready = sorted(n for n in pending
                           if not (deps[n] & unfinished))
            for n in ready:
                if len(running) >= workers:
                    break
                heavy_running = sum(1 for v in running.values()
                                    if is_heavy(v[0]))
                if is_heavy(n) and heavy_running >= heavy_limit:
                    continue
                # 워커가 적은 환경(클라우드)에서는 무거운 모듈을 혼자 돌린다.
                if workers <= 2 and running and \
                        (is_heavy(n) or heavy_running):
                    continue
                rss = sum(rss_bytes(pid) for pid in running)
                if running and rss > rss_limit:
                    break
                tmp_o = f"{tmpdir}/{n}.olean"
                tmp_i = f"{tmpdir}/{n}.ilean"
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
