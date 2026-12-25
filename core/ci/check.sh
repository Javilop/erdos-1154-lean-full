#!/usr/bin/env bash
# Run in core/ with Lean 4.36.0 on PATH.
set -euo pipefail
mkdir -p logs
lean --version | grep -F 'version 4.36.0'
lake exe cache get
lake build 2>&1 | tee logs/build.txt
# No sorry/admit, and no axiom declarations, in the sources.
if grep -nwE 'sorry|admit' E1154/*.lean; then echo "sorry/admit found"; exit 1; fi
if grep -nE '^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' E1154/*.lean; then echo "axiom declaration found"; exit 1; fi
# Axioms of the two main results: only the three standard ones.
lake env lean E1154/Main.lean 2>&1 | tee logs/axioms.txt
test "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" logs/axioms.txt)" -eq 2
if grep -q sorryAx logs/axioms.txt; then exit 1; fi
# Fresh kernel replay of the main module and all its imports (Mathlib included).
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
leanchecker -v --fresh E1154.Main 2>&1 | tee logs/kernel.txt
grep -Fq "replaying E1154.Main with --fresh" logs/kernel.txt
echo "Fresh kernel replay completed for E1154.Main including imports."
