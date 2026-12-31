"""Fail closed on missing declarations and unexpected Lean axioms."""
from pathlib import Path
import re
import subprocess
from audit_list import generate

if generate() != Path("Audit.lean").read_text():
    raise SystemExit("Stale theorem list. Run python3 audit_list.py")
for file in sorted(Path("Econometrics").glob("*.lean")) + [Path("Econometrics.lean")]:
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", file.read_text()):
        raise SystemExit(f"Unexpected proof shortcut: {file}")

expected = {s.split()[-1] for s in Path("Audit.lean").read_text().splitlines()
            if s.startswith("#print axioms ")}
if not expected:
    raise SystemExit("Empty audit")
allowed = {"propext", "Classical.choice", "Quot.sound"}
res = subprocess.run(["lake", "env", "lean", "Audit.lean"],
                     text=True, capture_output=True)
print(res.stdout, end="")
if res.returncode:
    raise SystemExit(res.stderr or res.returncode)
seen = set()
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", res.stdout):
    unexpected = {d.strip() for d in deps.split(",") if d.strip()} - allowed
    if unexpected:
        raise SystemExit(f"{name} unexpected axioms {unexpected}")
    seen.add(name)
seen.update(re.findall(r"'([^']+)' does not depend on any axioms", res.stdout))
if expected != seen:
    raise SystemExit(f"Audit mismatch {expected ^ seen}")
print(f"Checked {len(seen)} theorem dependencies.")
