#!/usr/bin/env bash
# Run in ctm/ with Lean 4.37.0-rc1 on PATH, after ci/fetch-tbe.sh at the repository root.
set -euo pipefail
mkdir -p logs
lean --version | grep -F 'version 4.37.0-rc1'
lake update 2>&1 | tee logs/update.txt
grep -F '"rev": "d747d5237e0ed5c590edf2e8a9bf17702373c0a4"' lake-manifest.json
lake exe cache get 2>&1 | tail -n 5
# The default target: every module under E1154/CTM.
lake build 2>&1 | tee logs/build.txt
# No sorry/admit except marked stubs: a line in a *Stubs*.lean file carrying `-- TODO(WPn)`.
bad="$(grep -rnwE 'sorry|admit' E1154/CTM --include='*.lean' \
  | grep -vE '^E1154/CTM/[^:]*Stubs[^:]*\.lean:[0-9]+:.*-- TODO\(WP[0-9]+\)' || true)"
if [ -n "$bad" ]; then echo "$bad"; echo "unmarked sorry/admit found"; exit 1; fi
if grep -rnE '^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' E1154/CTM --include='*.lean'; then
  echo "axiom declaration found"; exit 1
fi
# Axiom checks: every ci/Axioms*.lean file, only the three standard axioms.
shopt -s nullglob
for f in ci/Axioms*.lean; do
  out="logs/$(basename "$f" .lean).txt"
  lake env lean "$f" 2>&1 | tee "$out"
  if grep -q sorryAx "$out"; then echo "sorryAx in $f"; exit 1; fi
  # `#print axioms` wraps long lists over several lines: flatten before matching.
  flat="$(tr '\n' ' ' < "$out" | tr -s ' ' | grep -oE 'depends on axioms: \[[^]]*\]' || true)"
  if printf '%s\n' "$flat" | grep -E 'depends on axioms' \
      | grep -vE '^depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "non-standard axiom in $f"; exit 1
  fi
done
echo "ctm checks passed"
