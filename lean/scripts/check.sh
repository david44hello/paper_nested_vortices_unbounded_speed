#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "[1/3] Building the library..."
lake build NestedVortices RegistrySolution

echo "[2/3] Searching for sorry and axioms..."
python3 scripts/audit.py

echo "[3/3] Comparing the statements..."
lake --no-cache comparator --config=comparator.json

echo "ALL CHECKS PASSED"
