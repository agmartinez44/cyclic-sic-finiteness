"""Check the frozen files and optionally run Lean with its pinned libraries.
Python 3.9+ standard library. Run inside a trusted checkout.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = "BoundedFlat.lean"
FLAGS = ["-t0", "-j1", "-s65536", "-DwarningAsError=true",
         "-DsynthInstance.maxHeartbeats=160000"]
NAMES = set("""CITATION.cff LICENSE LICENSE-Apache-2.0.txt LICENSE-CC-BY-4.0.txt
.gitattributes .gitignore BoundedFlat.lean KernelReplay.lean
README.md REPLAY.md REVIEW.md START-HERE.html boundedness.pdf boundedness.tex
evidence/declarations.log evidence/kernel.log lake-manifest.json
lakefile.toml lean-toolchain verify.py""".split())
PINS = {
    PROJECT: "87a1fda8c66c24321892f33a13e836b1ee3ad169914da28df5f368951e199505",
    "KernelReplay.lean": "4a912cf7a9475fb3abb03f053c342d46a890041651185f639a04dbaf4cdcbf05",
    "lake-manifest.json": "fb22131f0921fd7bea4315adb14866a36a83df454424cd7f173ffe69901a921c",
    "lakefile.toml": "7b79cacffe5c4c3ebf056b987e267fc032b284084411421e119ecffe9aac369b",
    "lean-toolchain": "42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434",
}
LEAN_COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
TARGETS = ["WH10.lines_iff", "WH10.cyclic_boundedness",
           "WH10.geometric_boundedness", "Review10.boundedness"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"
KERNEL = ["Checked " + n for n in TARGETS] + [
    "PASS  Lean.Environment.replay checked 849 of 849 entries, "
    "638 theorem entries, 0 unsafe or partial entries skipped."]


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL  " + message)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def files():
    manifest = ROOT / "SHA256SUMS"
    require(manifest.is_file(), "missing SHA256SUMS. Check the extraction.")
    listed = set()
    for i, line in enumerate(read("SHA256SUMS").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(m, f"malformed SHA256SUMS line {i}")
        digest, name = m.groups()
        require(name in NAMES and name not in listed, f"unexpected or duplicate entry {i}")
        path = (ROOT / name).resolve()
        require(ROOT in path.parents and path.is_file(), "missing or external file " + name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, "changed " + name)
        require(PINS.get(name, digest) == digest, "unexpected pinned file " + name)
        listed.add(name)
    require(listed == NAMES, "missing checksum for " + ", ".join(sorted(NAMES - listed)))
    text = read(PROJECT)
    imports = re.findall(r"^import (.+)$", text, re.M)
    require(len(imports) == 29 and all(i.startswith("Mathlib.") for i in imports),
            "unexpected import")
    # These are additional source checks. The actual proof check is below.
    banned = (r"(?m)^\s*(axiom|unsafe|macro|elab|syntax|#eval|run_cmd)\b|"
              r"\b(sorry|sorryAx|admit|native_decide|implemented_by)\b")
    require(not re.search(banned, text), "inspect the proof source")
    names = re.findall(r"^#print axioms (\S+)\s*$", text, re.M)
    require(len(names) == len(set(names)) == 164 and set(TARGETS) <= set(names),
            "missing or duplicate declaration")
    expected = [f"'{name}' depends on axioms: {AXIOMS}" for name in names]
    require(read("evidence/declarations.log").splitlines() == expected, "source log mismatch")
    require(read("evidence/kernel.log").splitlines() == KERNEL, "kernel log mismatch")
    return expected


def run(cmd, env, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE)
    if p.stderr:
        sys.stderr.write(p.stderr.decode("utf-8", errors="replace"))
    if p.returncode:
        sys.stderr.write(p.stdout.decode("utf-8", errors="replace"))
        raise SystemExit(f"FAIL  {Path(cmd[0]).name} exited with status {p.returncode}")
    return p.stdout.decode("utf-8").splitlines()


def check_pins(env):
    git = shutil.which("git")
    require(git, "Git is required to check dependency revisions.")
    packages = json.loads(read("lake-manifest.json"))["packages"]
    require(len(packages) == 9, "unexpected lockfile")
    for p in packages:
        name = p["name"]
        repo = ROOT / ".lake" / "packages" / name
        require((repo / ".git").exists(), "prepare the Lake dependencies first. Missing " + name)
        head = run([git, "rev-parse", "HEAD"], env, repo)
        require(head == [p["rev"]], "wrong Git revision for " + name)
        diff = run([git, "diff", "--no-ext-diff", "--no-textconv", "--name-only", "HEAD", "--"],
                   env, repo)
        require(not diff, "changed tracked dependency files in " + name)
    print("PASS  Nine pinned Git revisions and tracked files", flush=True)


def compare(actual, expected, label):
    if actual != expected:
        for i in range(max(len(actual), len(expected))):
            if actual[i:i+1] != expected[i:i+1]:
                print("First difference", i+1, actual[i:i+1], expected[i:i+1])
                break
        raise SystemExit("FAIL  unexpected " + label)
    for line in actual:
        print(line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--files-only", action="store_true",
                        help="read the package and saved reports without invoking Lean")
    args = parser.parse_args()
    expected = files()
    print("PASS  20 file hashes, 164 archived reports and the saved kernel log", flush=True)
    if args.files_only:
        print("No Lean process was run.")
        return
    lake = shutil.which("lake")
    require(lake, "Lake was not found on PATH. See REPLAY.md.")
    env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(name, None)
    check_pins(env)
    lean = [lake, "env", "lean"]
    ver = run(lean + ["--version"], env)
    require(len(ver) == 1 and "version 4.24.0," in ver[0] and LEAN_COMMIT in ver[0],
            "use the pinned Lean release")
    print(ver[0], flush=True)
    directory = Path(tempfile.mkdtemp(prefix="sic-proof-", dir=ROOT / ".lake"))
    obj = (directory / "BoundedFlat.olean").relative_to(ROOT)
    print("Checking the source and writing", obj, flush=True)
    compare(run(lean + FLAGS + ["-o", str(obj), PROJECT], env), expected, "axiom report")
    print("PASS  All 164 fresh reports match. Replaying compiled declarations.", flush=True)
    compare(run(lean + ["-j1", "-s65536", "--run", "KernelReplay.lean", str(obj)], env),
            KERNEL, "kernel replay")
    require(files() == expected, "input changed during replay")
    print("PASS  Source and compiled declarations checked with Lean 4.24.0.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, ValueError, KeyError) as err:
        raise SystemExit(f"FAIL  {err}") from None
