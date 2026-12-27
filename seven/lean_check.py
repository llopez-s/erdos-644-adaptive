"""Check the real inequality system in Lean, reusing the repository's proof generator.

Only the Statement file is duplicated in this directory. Use --export with a
fresh directory to inspect all nine files. Compilation uses a clean directory.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def run(*args, cwd):
    subprocess.run([sys.executable, "-B", "-S", "-X", "utf8", *args], cwd=cwd,
                   check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, default=ROOT.parent / "lean")
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--check-source", action="store_true")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.check_source == bool(args.mathlib):
        parser.error("Choose exactly one of --mathlib and --check-source.")
    if args.export and args.export.exists():
        parser.error("--export needs a new path.")
    lib = args.library.resolve()
    with TemporaryDirectory(prefix="erdos644-seven-") as tmp:
        # Reproduce the layout expected by the previous numerical checker.
        # Supply only the new problem data and the three generic Lean modules.
        work = Path(tmp) / "lean"
        data = Path(tmp) / "supplement"
        work.mkdir()
        data.mkdir()
        for filename in ("linear.py", "verify.py", "conditions.py", "certificate.txt"):
            shutil.copyfile(ROOT / filename, data / filename)
        for filename in ("generate_lean.py", "build.py", "statement.py",
                         "lean-toolchain", "AffineCore.lean", "RealBridge.lean", "Infeasible.lean"):
            shutil.copyfile(lib / filename, work / filename)
        # Only the path named in the Lean module comment changes.
        ref = work / "statement.py"
        ref.write_text(ref.read_text(encoding="utf-8").replace(
            "Names follow supplement/conditions.py", "Names follow seven/conditions.py"
        ), encoding="utf-8")
        # Reword the legacy report. Only Statement.lean is checked in here.
        builder = work / "build.py"
        builder.write_text(builder.read_text(encoding="utf-8").replace(
            "The six generated Lean files agree with the checked-in text.",
            "All six generated modules agree with a second regeneration."
        ), encoding="utf-8")
        run("generate_lean.py", cwd=work)
        run("statement.py", cwd=work)
        statement = (work / "Statement.lean").read_text(encoding="utf-8")
        if statement != (ROOT / "Statement.lean").read_text(encoding="utf-8"):
            raise ValueError("The generated statement differs from Statement.lean.")
        if args.export:
            args.export.mkdir()
            for src in work.glob("*.lean"):
                shutil.copyfile(src, args.export / src.name)
        print("Statement matches the new numerical profile.", flush=True)
        opts = ["--check-source"] if args.check_source else [
            "--mathlib", str(args.mathlib.resolve()), "--lean", args.lean
        ]
        run("build.py", *opts, cwd=work)
        if args.check_source:
            print("Source check only. No Lean compilation requested.")


if __name__ == "__main__":
    main()
