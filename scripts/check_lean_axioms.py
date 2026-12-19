#!/usr/bin/env python3
"""Require full coverage and the exact standard dependencies at each endpoint."""

import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
audit = (root / "Axioms.lean").read_text()
checks = re.findall(r"^#check (\S+)$", audit, re.M)
prints = re.findall(r"^#print axioms (\S+)$", audit, re.M)

# Project files declare public results at column zero in a single namespace.
public = set()
for path in [root / "OmegaBase2.lean", *(root / "OmegaBase2").rglob("*.lean")]:
    ns = ""
    for line in path.read_text().splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1] + "."
        match = re.match(r"^(?:theorem|lemma) (\S+)", line)
        if match:
            public.add(ns + match[1])

if not checks or checks != prints or len(set(checks)) != len(checks):
    sys.exit("Expected one matching #check and #print axioms per theorem.")
if set(checks) != public:
    sys.exit(f"Endpoint list mismatch: {sorted(set(checks) ^ public)}")

log = Path(sys.argv[1]).read_text()
records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
if len(records) != len(checks) or {name for name, _ in records} != public:
    sys.exit("Missing, duplicated, or unexpected dependency records.")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, dependencies in records:
    if {item.strip() for item in dependencies.split(",")} != allowed:
        sys.exit(f"{name} has unexpected dependencies [{dependencies}]")
print(f"Verified {len(public)} public theorems with exactly [propext, Classical.choice, Quot.sound].")
