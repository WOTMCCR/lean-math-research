#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?provide the absolute path to formal-conjectures 9bc65daced6ad17f08f3fada894af359ce75c38b}"
out="$cert/out"
mkdir -p "$out"
python3 "$cert/inspect.py" "$PWD"
lake env lean --version | tee "$out/version.log"
grep -F 'version 4.33.1' "$out/version.log"
lake build +FormalConjecturesUtil > "$out/upstream-build.log" 2>&1 || { tail -24 "$out/upstream-build.log"; exit 1; }
tail -1 "$out/upstream-build.log"
for mod in AllDirect Proofs; do
  lake env lean --root "$cert" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/$mod.olean" "$cert/$mod.lean" 2>&1 | tee "$out/$mod.log"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool' "$out/$mod.log"; then exit 1; fi
  for name in PathExcess.arbitrary_set CenterBound.core_bound CenterBound.eccentricity_estimate CenterBound.main PackingBound.packing PackingBound.arbitrary_set; do
    grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$mod.log"
  done
  for key in 418b 434d 434e; do
    grep -Fxq "'WrittenOnTheWallII.GraphConjecture$key.conjecture$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$mod.log"
  done
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v "$2"' _ "$out" "$mod" 2>&1 | tee "$out/$mod.replay.log"
  echo "PASS: $mod original signatures, warnings-as-errors, axiom audit, and leanchecker module replay."
done
if [ "${FRESH:-0}" = 1 ]; then
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v --fresh Proofs' _ "$out" 2>&1 | tee "$out/Proofs.fresh.log"
  echo "PASS: leanchecker --fresh Proofs from an empty environment."
fi
