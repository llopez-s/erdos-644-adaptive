"""Reproduce the Lean sources and compile them in a fresh temporary directory."""
import argparse
import os
from pathlib import Path
import re
import shutil
import sys
import subprocess
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent
MODULES = (
    "AffineCore", "Atoms", "Clauses", "Arithmetic", "Propagation",
    "RealBridge", "Statement", "Transfer", "Infeasible",
)
HANDWRITTEN = {"AffineCore", "RealBridge", "Infeasible"}
MATHLIB_COMMIT = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"


def prepare(work):
    if not __debug__:
        raise RuntimeError("Run without -O.")
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    import generate_lean as gen
    import statement
    gen.HERE = work
    gen.rows()
    gen.clauses()
    gen.proofs()
    statement.statement()
    statement.transfer()
    for module in MODULES:
        src = ROOT / (module + ".lean")
        dst = work / src.name
        if module in HANDWRITTEN:
            shutil.copyfile(src, dst)
        elif dst.read_text(encoding="utf-8") != src.read_text(encoding="utf-8"):
            raise ValueError(f"{src.name} disagrees with the generator")
    print("The six generated Lean files agree with the checked-in text.", flush=True)


def check_report(log):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    pattern = re.compile(
        r"'Erdos644\.(noRealSolution|noCounterprofile)'\s+"
        r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    )
    remaining = {"noRealSolution", "noCounterprofile"}
    tail = log.strip()
    while tail:
        match = pattern.match(tail)
        if not match or match[1] not in remaining:
            raise RuntimeError(f"Unexpected output in final axiom reports: {tail[:100]}")
        remaining.remove(match[1])
        if match[2] is not None:
            names = [s.strip() for s in match[2].split(",")]
            if len(set(names)) != len(names) or not set(names) <= allowed:
                raise RuntimeError(f"Unexpected axioms of {match[1]}: {names}")
        tail = tail[match.end():]
        if tail and not tail.startswith("\n"):
            raise RuntimeError("Unexpected suffix on axiom report.")
        tail = tail.lstrip()
    if remaining:
        raise RuntimeError(f"Missing axiom reports for {sorted(remaining)}.")


def compile_all(work, mathlib, lean):
    root = mathlib.resolve()
    lib = Path(".lake/build/lib/lean")
    if not (root / lib / "Mathlib/Basic/Real/Basic.olean").is_file():
        raise FileNotFoundError("Expected a compiled Mathlib checkout at --mathlib.")
    version = subprocess.check_output([lean, "--version"], text=True, cwd=work).strip()
    print(version)
    if "version 4.37.1," not in version:
        raise ValueError("This reproduction uses Lean 4.37.1.")
    if (root / ".git").exists() and shutil.which("git"):
        rev = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True)
        if rev.strip() != MATHLIB_COMMIT:
            raise ValueError(f"Expected Mathlib at {MATHLIB_COMMIT}.")
    deps = sorted((root / ".lake/packages").iterdir())
    dirs = [work, root / lib] + [dep / lib for dep in deps if (dep / lib).is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, dirs)))
    for module in MODULES:
        print(f"Checking {module}.lean", flush=True)
        before = time.monotonic()
        cmd = [lean, "-j1", "-o", module + ".olean", module + ".lean"]
        if module == "Infeasible":
            result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            sys.stdout.write(result.stdout)
            result.check_returncode()
            check_report(result.stdout)
        else:
            subprocess.run(cmd, cwd=work, env=env, check=True)
        print(f"  {time.monotonic() - before:.1f} s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-source", action="store_true", help="stop before compiling")
    parser.add_argument("--mathlib", type=Path, help="directory of a compiled Mathlib checkout")
    parser.add_argument("--lean", default="lean", help="Lean binary, default lean on PATH")
    args = parser.parse_args()
    if not args.check_source and not args.mathlib:
        parser.error("supply --mathlib or use --check-source")
    with TemporaryDirectory(prefix="erdos644-") as tmp:
        work = Path(tmp)
        prepare(work)
        if not args.check_source:
            lean = shutil.which(args.lean)
            if not lean:
                raise FileNotFoundError(args.lean)
            compile_all(work, args.mathlib, os.path.abspath(lean))


if __name__ == "__main__":
    main()
