#!/usr/bin/env bash
# WP4 CI driver. Run from the repository root with Lean 4.37.0-rc1 on PATH.
#   bash ci/wp4/check.sh <ambient|ctm> resolve   # copy sources, resolve dependencies
#   bash ci/wp4/check.sh <ambient|ctm> deps      # build the third-party imports only
#   bash ci/wp4/check.sh <ambient|ctm> build     # build, no sorry/axiom, axiom report
set -euo pipefail
pkg="ci/wp4/$1"
case "$2" in
  resolve)
    mkdir -p "$pkg/E1154/CTM" "$pkg/logs"
    cp core/E1154/CTM/Mauldin*.lean "$pkg/E1154/CTM/"
    cd "$pkg"
    lean --version | grep -F 'version 4.37.0-rc1'
    lake update 2>&1 | tee logs/update.txt
    grep -F '"rev": "d747d5237e0ed5c590edf2e8a9bf17702373c0a4"' lake-manifest.json
    if [ "$1" = ctm ]; then
      grep -F '"rev": "bc1c08a364f3d55beca7e2b637ebbd1035ff1ab9"' lake-manifest.json
    fi
    lake exe cache get 2>&1 | tail -n 5
    ;;
  deps)
    cd "$pkg"
    if [ "$1" = ctm ]; then
      lake build TopologyByExample.Forcing.Layer015 TopologyByExample.Forcing.Layer007 \
        ForcingToolkitCTM 2>&1 | tee logs/deps.txt
    fi
    ;;
  build)
    cd "$pkg"
    lake build 2>&1 | tee logs/build.txt
    if grep -nwE 'sorry|admit' E1154/CTM/Mauldin*.lean; then echo "sorry/admit found"; exit 1; fi
    if grep -nE '^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' E1154/CTM/Mauldin*.lean; then
      echo "axiom declaration found"; exit 1
    fi
    lake env lean Axioms.lean 2>&1 | tee logs/axioms.txt
    if grep -q sorryAx logs/axioms.txt; then exit 1; fi
    n="$(grep -c '^#print axioms' Axioms.lean)"
    test "$(tr -s ' \n' ' ' < logs/axioms.txt | grep -o 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' | wc -l)" -eq "$n"
    ;;
esac
