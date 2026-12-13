#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply formal-conjectures at 9bc65daced6ad17f08f3fada894af359ce75c38b}"
mkdir -p "$cert/out"
out="$(mktemp -d "$cert/out/verify.XXXXXX")"
unset LEAN_PATH
python3 "$cert/inspect.py" "$PWD" | tee "$out/inspect.log"
lake env lean --version | tee "$out/version.log"
grep -Fq 'version 4.33.1' "$out/version.log"
lake build +FormalConjecturesUtil >"$out/upstream.log" 2>&1 || { tail -20 "$out/upstream.log"; exit 1; }
tail -1 "$out/upstream.log"
for mod in Graph402 Direct402; do
  lake env lean --root "$cert" -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
   -o "$out/$mod.olean" "$cert/$mod.lean" 2>&1 | tee "$out/$mod.log"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool' "$out/$mod.log"; then exit 1; fi
  for key in Root402.{connected,isolates,exceptional,total_eq,gamma_eq,parameters,exact_gap,unbounded,thirteen,failure,not_conjecture402} \
   Eleven402.{degrees,connected,total,lower,gamma,eleven} Upper402.{extension_bound,total_bound,upper,defect} \
   Linear402.{parameters,prescribed_gap,all_orders,sharp_coefficient}; do
   grep -Fxq "'$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$mod.log"
  done
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH";leanchecker -v "$2"' _ "$out" "$mod" 2>&1 |tee "$out/$mod.replay.log"
  echo "PASS: $mod, exact negation, 25 axiom checks, warnings-as-errors, kernel module replay."
done
mod=Envelope402
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH";lean --root "$2" -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$1/Envelope402.olean" "$2/Envelope402.lean"' _ "$out" "$cert" 2>&1 | tee "$out/$mod.log"
if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool' "$out/$mod.log"; then exit 1; fi
for key in Sharp402.{neighborhood_bound,clean_bound,degree_sum,sharp_two,all_but_even_three,sharp_odd,optimal_every_order} \
 Pairs402.{pairing,Pairing.cancel,Pairing.remove} \
 Exact402.{top_isolate,other_high,five,top_in,large_pair,no_exception,envelope,bound,attained}; do
  grep -Fxq "'$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$mod.log"
done
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH";leanchecker -v Envelope402' _ "$out" 2>&1 |tee "$out/$mod.replay.log"
echo 'PASS: Envelope402, 19 axiom checks, warnings-as-errors, kernel module replay.'
bash "$cert/verify-extra.sh" "$PWD" "$out"
if [ "${FRESH:-0}" = 1 ]; then
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH";leanchecker -v --fresh Envelope402' _ "$out" 2>&1 | tee "$out/Envelope402.fresh.log"
  echo "PASS: leanchecker --fresh Envelope402 from an empty environment."
fi
