#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply formal-conjectures}"
out="${2:?supply output directory of verify.sh}"
test -s "$out/Graph402.olean"
unset LEAN_PATH
lake env bash -c '
  set -eo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for mod in Cheap402 Square402 SquareExact402 TwoSided402 Cutoff402 Booster402 Near402 BoosterExact402 Strict402 Pressure402 Peaks402 Plus402 Local402 Budget402 Edge402 Triad402 TriadLayers402 TriadCost402 TriadLower402 Packing402 Optimal402 Stop402 Axis402 Count402 Large402 Small402 Image402 Spare402 Total402 Even402 Absolute402; do
    echo "Proof: $mod"
    lean --root "$2" -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
      -o "$mod.olean" "$2/$mod.lean" 2>&1 | tee "$mod.log" || exit 1
    python3 "$2/audit-extra.py" "$mod" "$mod.log" || exit 1
    leanchecker -v "$mod" 2>&1 | tee "$mod.replay.log" || exit 1
  done
  if [ "$3" = 1 ]; then
    leanchecker -v --fresh BoosterExact402 2>&1 | tee BoosterExact402.fresh.log || exit 1
    leanchecker -v --fresh Optimal402 2>&1 | tee Optimal402.fresh.log || exit 1
    leanchecker -v --fresh Absolute402 2>&1 | tee Absolute402.fresh.log || exit 1
  fi
' _ "$out" "$cert" "${FRESH:-0}"
echo "PASS: the 31 extra modules, 122 axiom checks, warnings-as-errors, kernel module replay."
