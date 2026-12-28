"""Run optional independent checks in this directory against an adjacent or named paper package."""
from pathlib import Path
import subprocess
import sys
if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled.")
here=Path(__file__).resolve().parent
source=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here
for script in ("branch_tests","closing_tests","finite_queries","incidences","contacts","full_trace","independent","translation","logic"):
    print("\n==",script,"==",flush=True)
    arg=[str(source)] if script in ("translation","logic") else []
    subprocess.run([sys.executable,"-B",str(here/(script+".py")),*arg],check=True)
print("\nPASS all supplementary checks.")
