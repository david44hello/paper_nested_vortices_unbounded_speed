#!/usr/bin/env python3
"""Search the Lean files for open proofs and custom axioms, and check the axioms of the results.

Copyright (C) Dave Goel 2026--now. See LICENSE.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

RESULTS = [
    "NestedVortices.theorem_1_1",
    "NestedVortices.theorem_1_1_euler",
    "NestedVortices.corollary_1_2",
    "NestedVortices.theorem_1_3",
    "NestedVortices.theorem_1_3_euler",
    "NestedVortices.theorem_1_4",
    "NestedVortices.proposition_4_2",
    "NestedVortices.proposition_5_1",
]
EXAMPLES = [
    "NestedVortices.isBUCDivergenceFree_const",
    "NestedVortices.isMildSolution_const",
]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STATEMENT_FILE = "RegistryChallenge.lean"


def strip_comments(source: str) -> str:
    """Remove comments (block comments may be nested) from Lean source text."""
    kept: list[str] = []
    depth = 0
    position = 0
    while position < len(source):
        pair = source[position:position + 2]
        if pair == "/-":
            depth += 1
            position += 2
        elif pair == "-/" and depth:
            depth -= 1
            position += 2
        elif pair == "--" and not depth:
            end = source.find("\n", position)
            position = len(source) if end < 0 else end
        else:
            if not depth:
                kept.append(source[position])
            position += 1
    return "".join(kept)


def scan_sources(root: Path) -> list[str]:
    """Report every open proof and every axiom declaration outside the statement file."""
    issues: list[str] = []
    files = [path for path in sorted(root.rglob("*.lean")) if ".lake" not in path.parts]
    for path in files:
        name = path.relative_to(root).as_posix()
        code = strip_comments(path.read_text(encoding="utf-8"))
        if re.search(r"\b(axiom|native_decide)\b", code):
            issues.append(f"{name}: axiom or native_decide")
        if name != STATEMENT_FILE and re.search(r"\b(sorry|admit)\b", code):
            issues.append(f"{name}: open proof")
    return issues


def scan_axioms(root: Path) -> list[str]:
    """Run PrintAxioms.lean and compare the axioms of every result with the standard ones."""
    run = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=root,
                         capture_output=True, text=True, check=False)
    if run.returncode != 0:
        return [f"PrintAxioms.lean failed: {run.stdout.strip()} {run.stderr.strip()}"]
    issues: list[str] = []
    for name in RESULTS + EXAMPLES:
        found = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
        if not found:
            issues.append(f"{name}: no line in the output of PrintAxioms.lean")
            continue
        extra = {word.strip() for word in found.group(1).split(",")} - STANDARD_AXIOMS
        if extra:
            issues.append(f"{name}: uses {sorted(extra)}")
    return issues


def self_test() -> int:
    """Test the removal of comments."""
    sample = "-- sorry\n/- axiom /- sorry -/ sorry -/\ntheorem ok : True := trivial\n"
    code = strip_comments(sample)
    if "sorry" in code or "axiom" in code or "theorem ok" not in code:
        print("SELF-TEST FAILED", file=sys.stderr)
        return 1
    print("SELF-TEST PASS")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", help="test this program only")
    if parser.parse_args().test:
        return self_test()
    root = Path(__file__).resolve().parent.parent
    issues = scan_sources(root) + scan_axioms(root)
    for issue in issues:
        print(f"FAIL: {issue}", file=sys.stderr)
    if issues:
        return 1
    print(f"AUDIT PASS: {len(RESULTS)} theorems and {len(EXAMPLES)} examples use only Lean's three "
          "standard axioms; no sorry.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
