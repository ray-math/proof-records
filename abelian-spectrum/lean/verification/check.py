"""Compile the reference without the development, then compare the seven targets."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
TARGETS = ["ProofLab.Claims.abelian_" + key for key in
           ("unbounded", "expansion", "iteration", "lengths", "short_lengths",
            "growth", "short_growth")]


def call(*args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def export(bin_dir, name, target, env, work):
    with target.open("x") as out:
        result = call(bin_dir / "leanexport", name, "--", *TARGETS,
                      cwd=work, env=env, stdout=out, stderr=subprocess.PIPE)
    if result.stderr or target.stat().st_size == 0:
        raise RuntimeError(result.stderr or "Empty export")


def compare(work):
    call("sha256sum", "--check", "verification/reference.sha256")
    # Schedule the largest certificate files separately on small machines.
    for target in ("PairSound", "Pair109LM", "Pair109MM", "Pair109MR", "Examples",
                   "RoundCheck109", "RoundCheck85", "TablesCheck", "Pair85LM", "Pair85MR"):
        call("lake", "build", "ProofLab.Abelian." + target)
    call("lake", "build")
    bin_dir = Path(call("lake", "env", "lean", "--print-prefix",
                        capture_output=True).stdout.strip()).resolve() / "bin"
    paths = call("lake", "env", "printenv", "LEAN_PATH", capture_output=True).stdout.strip()
    roots = [(ROOT / ".lake/packages").resolve(), bin_dir.parent]
    deps = [str(Path(p).resolve()) for p in paths.split(os.pathsep) if p
            and any(Path(p).resolve().is_relative_to(d) for d in roots)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]))
    # Challenge holes belong only to this isolated build.
    for module, parent in [("Reference017", ROOT), ("Challenge", ROOT / "verification")]:
        call(bin_dir / "lean", "-R", parent, "-o", work / (module + ".olean"),
             parent / (module + ".lean"), cwd=work, env=env)
    challenge = work / "challenge.ndjson"
    solution = work / "solution.ndjson"
    export(bin_dir, "Challenge", challenge, env, work)
    env["LEAN_PATH"] = os.pathsep.join([str(ROOT / ".lake/build/lib/lean"), *deps])
    export(bin_dir, "ProofLab.Claims", solution, env, work)
    info = {
        "lean": call(bin_dir / "lean", "--version", capture_output=True).stdout.strip(),
        "reference_manifest_sha256": digest("verification/reference.sha256"),
        "challenge_sha256": digest(challenge),
        "solution_sha256": digest(solution),
        "targets": TARGETS,
        "checks": {},
    }
    for tool in ["con-leche", "con-ron"]:
        p = subprocess.run([bin_dir / tool, "--verified", "--jobs=2", "--compare",
                            challenge, solution], capture_output=True, text=True)
        found = re.findall(rf"^{tool}: theorem (\S+) justified by the solution$", p.stdout, re.M)
        if p.returncode or sorted(found) != sorted(TARGETS):
            raise RuntimeError(p.stdout + p.stderr + f"\n{tool} did not verify all seven targets.")
        info["checks"][tool] = sorted(found)
        print(tool, "verified all seven targets", flush=True)
    print(json.dumps(info, sort_keys=True))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        compare(Path(folder))
