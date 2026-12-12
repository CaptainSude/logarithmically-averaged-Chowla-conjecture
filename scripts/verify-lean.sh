#!/usr/bin/env bash
# Reproduce the two checked implications and their printed axiom reports.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
project="${1:-$root/.lake/liouville}"
revision=350b2149b4089c2b8699b6be7a79f28444d5ae97
source_url=https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant.git

if [[ ! -d "$project" ]]; then
  git init -q "$project"
  git -C "$project" fetch --depth 1 "$source_url" "$revision"
  git -C "$project" checkout --detach FETCH_HEAD
fi
cd "$project"
if [[ "$(git rev-parse HEAD)" != "$revision" ]] || ! git diff --quiet HEAD --; then
  echo "Use a clean checkout of $source_url at $revision." >&2
  exit 1
fi
cmp "$root/lean-toolchain" lean-toolchain
lean --version
# A shallow checkout of the locked Mathlib release avoids cloning its history.
if [[ ! -d .lake/packages/mathlib ]]; then
  mkdir -p .lake/packages
  git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git .lake/packages/mathlib
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$(jq -r '.packages[] | select(.name == "mathlib") | .rev' lake-manifest.json)"
if [[ ! -f .lake/build/lib/lean/Liouville/LaunchFinish.olean ]]; then
  if ! bash scripts/cache.sh; then
    echo "Mathlib cache incomplete. Lake will build missing dependencies." >&2
  fi
fi
lake build +Liouville.LaunchFinish
mkdir -p "$root/build/lean"
for module in Backward ShortOrderCore; do
  echo "Checking $module.lean"
  log="$root/build/lean/$module.log"
  lake env lean "$root/lean/$module.lean" | tee "$log"
  diff -u "$root/lean/$module.log" "$log"
  if grep -q 'sorryAx' "$log"; then exit 1; fi
done
