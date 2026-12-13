#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply the formal-conjectures directory at 9bc65daced6ad17f08f3fada894af359ce75c38b}"
out="$cert/out"
mkdir -p "$out"
python3 "$cert/inspect.py" "$PWD" | tee "$out/inspect.log"
lake env lean --version | tee "$out/version.log"
grep -Fq 'version 4.33.1' "$out/version.log"
lake build +FormalConjecturesUtil > "$out/upstream.log" 2>&1 || { tail -24 "$out/upstream.log"; exit 1; }
tail -1 "$out/upstream.log"
for mod in Graph392 Direct392; do
  lake env lean --root "$cert" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out/$mod.olean" "$cert/$mod.lean" 2>&1 | tee "$out/$mod.log"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool' "$out/$mod.log"; then exit 1; fi
  for key in local_five gamma_lb gamma_eq matching_ub matching_lb no_matching parameters exact_gap thirty_one failure not_conjecture392f; do
    grep -Fxq "'Root392.$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$mod.log"
  done
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v "$2"' _ "$out" "$mod" 2>&1 | tee "$out/$mod.replay.log"
  echo "PASS: $mod original statement negated, warnings-as-errors, axiom audit, and leanchecker module replay."
done
if [ "${FRESH:-0}" = 1 ]; then
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker -v --fresh Graph392' _ "$out" 2>&1 | tee "$out/Graph392.fresh.log"
  echo "PASS: leanchecker --fresh Graph392 from an empty environment."
fi

