"""Exercise the seven-edge source wrapper in a disposable copy.

Run python -IB -X utf8 test_wrapper.py beside lean_check.py.
No call to Lean is needed.
"""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--balances", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--library", type=Path)
    opts = parser.parse_args()
    root = opts.balances.resolve()
    lib = (opts.library or root.parent / "lean").resolve()
    with tempfile.TemporaryDirectory(prefix="wrapper-audit-") as tmp:
        work = Path(tmp)
        for f in ("lean_check.py", "Statement.lean", "conditions.py", "verify.py",
                  "linear.py", "certificate.txt", "statement.py"):
            shutil.copyfile(root / f, work / f)

        def trial(*args, expected, message):
            cmd = [sys.executable, "-IB", "-X", "utf8", "lean_check.py",
                   "--library", str(lib), *args]
            run = subprocess.run(cmd, text=True, encoding="utf-8", stderr=subprocess.STDOUT,
                                 stdout=subprocess.PIPE, cwd=work)
            assert run.returncode == expected and message in run.stdout, run
            return run.stdout

        trial(expected=2, message="Choose exactly one")
        trial("--check-source", "--mathlib", ".", expected=2, message="Choose exactly one")
        trial("--check-source", "--export", ".", expected=2, message="needs a new path")
        path = work / "Statement.lean"
        source = path.read_text(encoding="utf-8")
        path.write_text(source.replace("req3 : 256 < p.y", "req3 : 256 ≤ p.y"), encoding="utf-8")
        out = work / "sources"
        trial("--check-source", "--export", str(out), expected=1, message="differs from Statement.lean")
        assert not out.exists()
        path.rename(work / "hidden")
        trial("--check-source", "--export", str(out), expected=1, message="FileNotFoundError")
        assert not out.exists()
        shutil.copyfile(root / "Statement.lean", path)
        result = trial("--check-source", "--export", str(out), expected=0,
                       message="Source check only. No Lean compilation requested.")
        assert "All six generated modules agree with a second regeneration." in result
        assert "checked-in text" not in result
        assert "Statement matches the new numerical profile." in result
        assert len(list(out.glob("*.lean"))) == 9
        assert (out / "Statement.lean").read_text(encoding="utf-8") == source
        print("Six wrapper checks passed.")


if __name__ == "__main__":
    main()
