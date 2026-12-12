"""Fresh build, complete axiom audit and Lean kernel replay. Python 3.10+."""
import hashlib
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if sys.argv[1:] not in ([], ["--record"]):
    raise SystemExit("usage: python verify.py [--record]")
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
log = []


def emit(line):
    print(line, flush=True)
    log.append(line)


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


proofs = [Path("Conjugacy.lean"), *sorted(Path("Conjugacy").rglob("*.lean"))]
inputs = proofs + list(map(Path, ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                  "Audit.lean", "Replay.lean", "verify.py")))
for p in inputs:
    require(b"\r" not in p.read_bytes(), f"expected LF in {p} (see .gitattributes)")
initial = {p: p.read_bytes() for p in inputs}
declared = []
for p in proofs:
    s = initial[p].decode("utf-8")
    require(not re.search(
        r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|"
        r"implemented_by|extern|run_tac|run_cmd|elab|skip|exact\?)\b", s), f"review {p}")
    stack = []
    for line in s.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            require(line.split()[1] == stack.pop(), f"bad namespace in {p}")
        if line.startswith("theorem "):
            declared.append(".".join(stack + [line.split()[1]]))
    require(not stack, f"unclosed namespace in {p}")

audit = initial[Path("Audit.lean")].decode("utf-8")
for cmd in ("#print axioms", "#check"):
    names = re.findall(r"^" + cmd + r"\s+(\S+)", audit, re.M)
    require(declared and sorted(declared) == sorted(names), f"incomplete {cmd} inventory")
emit(f"PASS source scan, {len(proofs)} modules, {len(declared)} named public theorems")
env = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_ABORT_ON_PANIC"):
    env.pop(key, None)


def run(*args):
    emit("$ " + " ".join(args))
    p = subprocess.run(args, cwd=tmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = p.stdout.decode("utf-8").replace("\r\n", "\n").rstrip()
    emit(output)
    emit(f"exit {p.returncode}\n")
    require(p.returncode == 0, f"command failed: {args}")
    return output


with tempfile.TemporaryDirectory(prefix="sg-") as tmp:
    for p in inputs:
        dest = Path(tmp) / p
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(p, dest)
    emit("Clean temporary directory, source inputs only")
    version = run("lean", "--version")
    require("version 4.36.0," in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,
            "use the pinned Lean release")
    run("lake", "--version")
    run("lake", "build")
    out = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    for name in declared:
        require(f"'{name}'" in out, f"missing axiom report for {name}")
    count = re.search(r"PASS axiom audit of (\d+) declarations", out)
    require(count, "axiom check did not complete")
    replay = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean")
    info = re.search(r"PASS kernel replay of (\d+) modules, (\d+) declarations, (\d+) theorem", replay)
    require(info and int(info[1]) == len(proofs) and int(info[3]) >= len(declared), "bad replay")
    for p in proofs:
        module = ".".join(p.with_suffix("").parts)
        require(f"Replay input {module} (" in replay, f"missing module {module}")
    helpers = replay.count("Compiler auxiliary absent from replay environment:")
    repeats = replay.count("Identical theorem repeated in sibling modules:")
    require(int(info[2]) + helpers == int(count[1]), "declaration counts disagree")
    emit(f"Checked totals, {helpers} compiler-only auxiliaries, {repeats} identical repeats")
    emit("SHA-256 of inputs")
    for p in inputs:
        require((Path(tmp) / p).read_bytes() == initial[p] == p.read_bytes(), f"input changed: {p}")
        emit(hashlib.sha256(initial[p]).hexdigest() + "  " + p.as_posix())

emit("PASS fresh build, statement inventory, axiom audit and kernel replay")
if "--record" in sys.argv:
    record = Path("verification/check.txt")
    record.parent.mkdir(exist_ok=True)
    record.write_bytes(("\n".join(log) + "\n").encode("utf-8"))
