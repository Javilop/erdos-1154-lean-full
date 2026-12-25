#!/usr/bin/env bash
# Fetch DRMacIver/topology-by-example at one pinned commit, shallow and sparse (lean/ only),
# into .tbe at the repository root. Run from the repository root.
set -euo pipefail
sha=bc1c08a364f3d55beca7e2b637ebbd1035ff1ab9
rm -rf .tbe/.git
mkdir -p .tbe
cd .tbe
git init -q
git remote add origin https://github.com/DRMacIver/topology-by-example.git
git config core.sparseCheckout true
git sparse-checkout set --no-cone '/lean/'
git fetch -q --depth 1 --filter=blob:none origin "$sha"
git checkout -q FETCH_HEAD
test "$(git rev-parse HEAD)" = "$sha"
test -f lean/lakefile.toml
grep -F 'rev = "d747d5237e0ed5c590edf2e8a9bf17702373c0a4"' lean/lakefile.toml
if grep -nE 'preferReleaseBuild|extern_lib|precompileModules' lean/lakefile.toml; then
  echo "unexpected build option in the dependency's lakefile"; exit 1
fi
echo "topology-by-example at $sha (lean/ only)"
