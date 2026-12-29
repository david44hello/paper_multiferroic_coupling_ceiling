#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Building MultiferroicCeiling and RegistrySolution ==="
lake build MultiferroicCeiling RegistrySolution

echo "=== 2. Checking PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "=== 3. Checking comparator ==="
lake --no-cache comparator

echo "=== 4. Checking for sorry/admit/axiom in proof sources ==="
if grep -rnE '\b(sorry|admit|axiom)\b' MultiferroicCeiling MultiferroicCeiling.lean RegistrySolution.lean; then
  echo "ERROR: Found sorry/admit/axiom in proof sources!" >&2
  exit 1
fi

echo "ALL CHECKS PASSED."
