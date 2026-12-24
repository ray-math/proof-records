#!/usr/bin/env python3
"""Windows-compatible parallel closure builder for ProofLab modules.

Same behaviour as build_closure_parallel.py, adapted for Windows:
- LEAN_PATH / PATH use os.pathsep (';' on Windows).
- RSS is read via Win32 GetProcessMemoryInfo (ctypes), no /proc.
- lean is resolved via shutil.which (lean.exe) or ~/.elan/bin.
- All paths built with os.path.join.
Usage: build_closure_parallel_win.py <RootModule> [workers] [RSSlimitGB] [logpath]
Example (RAM 16GB): build_closure_parallel_win.py Erdos1011Branches4544 4 10 build45-win.log
Re-running resumes: modules whose .olean is newer than the source are skipped.
"""
import glob
import os
import re
import shutil
import subprocess
import sys
import time

_here = os.path.dirname(os.path.abspath(__file__))
_candidates = [os.environ.get("PROOF_LAB_ROOT", ""),
               os.path.dirname(os.path.dirname(_here)),
               os.path.expanduser("~/workspace/proactivity/proof-lab")]
ROOT = next(p for p in _candidates
            if p and os.path.isdir(os.path.join(p, "ProofLab")))
IS_WIN = sys.platform.startswith("win")


def lean_path():
    pkgs = ["Cli", "batteries", "Qq", "aesop", "proofwidgets",
            "importGraph", "LeanSearchClient", "plausible", "mathlib"]
    parts = [os.path.join(ROOT, ".lake", "packages", p,
                          ".lake", "build", "lib", "lean") for p in pkgs]
    parts.append(os.path.join(ROOT, ".lake", "build", "lib", "lean"))
    tc = glob.glob(os.path.join(os.path.expanduser("~"), ".elan",
                                "toolchains", "leanprover--lean4---*",
                                "lib", "lean"))
    parts.extend(sorted(tc))
    return os.pathsep.join(parts)


def lean_exe():
    elan_bin = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    name = "lean.exe" if IS_WIN else "lean"
    cand = os.path.join(elan_bin, name)
    if os.path.exists(cand):
        return cand
    found = shutil.which("lean")
    return found if found else cand


if IS_WIN:
    import ctypes
    from ctypes import wintypes

    class _PMC(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD),
                    ("PageFaultCount", wintypes.DWORD),
                    ("PeakWorkingSetSize", ctypes.c_size_t),
                    ("WorkingSetSize", ctypes.c_size_t),
                    ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                    ("PagefileUsage", ctypes.c_size_t),
                    ("PeakPagefileUsage", ctypes.c_size_t)]

    _kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    _psapi = ctypes.WinDLL("psapi", use_last_error=True)
    _PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
    _PROCESS_VM_READ = 0x0010

    def rss_bytes(pid):
        handle = _kernel32.OpenProcess(
            _PROCESS_QUERY_LIMITED_INFORMATION | _PROCESS_VM_READ,
            False, pid)
        if not handle:
            return 0
        try:
            pmc = _PMC()
            pmc.cb = ctypes.sizeof(_PMC)
            if _psapi.GetProcessMemoryInfo(handle, ctypes.byref(pmc),
                                           pmc.cb):
                return int(pmc.WorkingSetSize)
            return 0
        finally:
            _kernel32.CloseHandle(handle)
else:
    def rss_bytes(pid):
        try:
            with open("/proc/%d/status" % pid) as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        return int(line.split()[1]) * 1024
        except OSError:
            pass
        return 0


def main():
    root = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    rss_limit = int(float(sys.argv[3]) * 1024**3) if len(sys.argv) > 3 \
        else int(10 * 1024**3)
    log_path = sys.argv[4] if len(sys.argv) > 4 else \
        os.path.join(ROOT, "build-closure-win.log")

    def src_of(n):
        return os.path.join(ROOT, "ProofLab", n + ".lean")

    def imports_of(n):
        p = src_of(n)
        if not os.path.exists(p):
            return []
        with open(p, errors="ignore") as f:
            head = f.read(8192)
        return re.findall(r"^(?:public\s+)?import ProofLab\.(\w+)",
                          head, re.M)

    closure = set()
    stack = [root]
    while stack:
        x = stack.pop()
        if x in closure or not os.path.exists(src_of(x)):
            continue
        closure.add(x)
        stack += imports_of(x)

    def is_done(n):
        olean = os.path.join(ROOT, ".lake", "build", "lib", "lean",
                             "ProofLab", n + ".olean")
        return os.path.exists(olean) and \
            os.path.getmtime(olean) > os.path.getmtime(src_of(n))

    pending = {n for n in closure if not is_done(n)}
    total = len(closure)
    already = total - len(pending)
    deps = {n: set(imports_of(n)) & pending for n in pending}

    tmpdir = os.path.join(ROOT, ".lake", "build", "closuretmp")
    os.makedirs(tmpdir, exist_ok=True)
    os.makedirs(os.path.join(ROOT, ".lake", "build", "lib", "lean",
                             "ProofLab"), exist_ok=True)
    elan_bin = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    env = dict(os.environ,
               PATH=elan_bin + os.pathsep + os.environ.get("PATH", ""),
               LEAN_PATH=lean_path())
    lean = lean_exe()
    done = failed = skipped = 0
    failed_set = set()
    running = {}
    t_start = time.time()

    with open(log_path, "a", encoding="utf-8") as log:
        def emit(msg):
            log.write(msg + "\n")
            log.flush()
            print(msg, flush=True)

        emit("START closure root=%s workers=%d rss_limit=%.1fGB "
             "modules=%d already_done=%d pending=%d %s"
             % (root, workers, rss_limit / 1024**3, total, already,
                len(pending), time.strftime("%F %T")))
        while pending or running:
            bad = [n for n in pending if deps[n] & failed_set]
            for n in bad:
                pending.discard(n)
                failed_set.add(n)
                skipped += 1
                emit("SKIP %s (failed dependency)" % n)
            unfinished = pending | {v[0] for v in running.values()}
            ready = sorted(n for n in pending
                           if not (deps[n] & unfinished))
            for n in ready:
                if len(running) >= workers:
                    break
                rss = sum(rss_bytes(pid) for pid in running)
                if running and rss > rss_limit:
                    break
                tmp_o = os.path.join(tmpdir, n + ".olean")
                tmp_i = os.path.join(tmpdir, n + ".ilean")
                kw = {}
                if IS_WIN:
                    kw["creationflags"] = subprocess.CREATE_NO_WINDOW
                p = subprocess.Popen(
                    [lean, "-j1", "-o", tmp_o, "-i", tmp_i,
                     os.path.join("ProofLab", n + ".lean")],
                    cwd=ROOT, env=env,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, encoding="utf-8", errors="replace", **kw)
                running[p.pid] = (n, p, time.time(), tmp_o, tmp_i)
                pending.discard(n)
            if not running:
                if pending:
                    emit("STUCK pending=%d (dependency cycle?)"
                         % len(pending))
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
                    dst_o = os.path.join(ROOT, ".lake", "build", "lib",
                                         "lean", "ProofLab", n + ".olean")
                    dst_i = os.path.join(ROOT, ".lake", "build", "lib",
                                         "lean", "ProofLab", n + ".ilean")
                    os.replace(tmp_o, dst_o)
                    if os.path.exists(tmp_i):
                        os.replace(tmp_i, dst_i)
                    done += 1
                    emit("OK %d/%d %s %.1fs running=%d"
                         % (already + done, total, n, dt, len(running)))
                else:
                    failed += 1
                    failed_set.add(n)
                    for tmp in (tmp_o, tmp_i):
                        if os.path.exists(tmp):
                            os.remove(tmp)
                    emit("FAIL %s %.1fs rc=%s\n%s"
                         % (n, dt, rc, out[-2000:]))
        emit("END done=%d skipped=%d failed=%d elapsed=%.0fs %s"
             % (done, skipped, failed, time.time() - t_start,
                time.strftime("%F %T")))
    print("done=%d skipped=%d failed=%d" % (done, skipped, failed))


if __name__ == "__main__":
    main()
