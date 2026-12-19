#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
lake build --offline
lake env lean Audit.lean >axioms.txt
python3 - <<'PY'
import re
from pathlib import Path

names = set()
for path in [Path("Mechanism.lean"),Path("Audit.lean"),*Path("Mechanism").glob("*.lean")]:
    text = path.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text):
        raise SystemExit(f"Unexpected proof token in {path}")
    module = ""
    for line in text.splitlines():
        if line.startswith("namespace "):
            module = line.split()[1]
        if line.startswith("theorem "):
            names.add(module+"."+line.split()[1])
audit = set()
deps = set()
for line in Path("axioms.txt").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
    if not m:
        raise SystemExit(line)
    audit.add(m[1])
    deps.update(m[2].split(", "))
if not names or audit != names or deps - {"propext","Classical.choice","Quot.sound"}:
    raise SystemExit(f"Audit failed {audit ^ names}, {deps}")
print(f"PASS {len(names)} theorems, 0 sorry, 0 custom axioms")
print("Dependencies: "+", ".join(sorted(deps)))
PY
