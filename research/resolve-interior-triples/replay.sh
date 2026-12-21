#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(git -C "$source_dir" rev-parse --show-toplevel)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$root"/lean/environment/{lean-toolchain,lakefile.toml,lake-manifest.json} "$work/"
cp "$root/lean/targets/proposition/Target.lean" "$work/"
cp "$source_dir/"*.lean "$work/"
cd "$work"
printf '%s  %s\n' 54946c1501f0fac63676b586a5671eb0d54ac69398c9a9422d8145c89836193f Target.lean | shasum -a 256 -c -
lake exe cache get
check_lean() {
  lake env bash -c 'export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"; exec lean "$@"' lean "$@"
}
for module in Target GenericShear IsolatingDisk Replacement GraphShifts FiniteReplacement GraphPatch VerticalShift CrossingCharts ResolveTriples; do
  check_lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  printf 'checked %s\n' "$module"
done
cat > Axioms.lean <<'LEAN'
import ResolveTriples
#print axioms ConwayThrackle.drawing_can_avoid_interior_triples
LEAN
check_lean --trust=0 -DwarningAsError=true Axioms.lean
