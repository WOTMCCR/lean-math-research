#!/usr/bin/env bash
# Re-export Sharp from the objects produced by verify.sh and check it with the selected readers.
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
M="$(cd "${1:?mathlib4}" && pwd)"
shift
cd "$base"
unset LEAN_PATH
export LEAN_PATH="$base/out/build:$(cd "$M" && lake env printenv LEAN_PATH)"
ulimit -c 0
test -s "$base/out/build/Sharp.olean"
d="$(mktemp -d "$base/out/export-XXXXXXXX")"
python3 -u independent.py "$d/Sharp.ndjson" "$@" 2>&1 | tee "$d/independent.log"
echo "Audit log: $d/independent.log"
