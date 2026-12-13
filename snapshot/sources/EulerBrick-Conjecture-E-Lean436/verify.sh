#!/usr/bin/env bash
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
export MATHLIB="$(cd "${1:?supply mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842}" && pwd)"
export MATVEEV="$(cd "${2:?supply lean-matveev-theorem at 4ecdc9f1dc6bac40a7f61ca41f620b176704e550}" && pwd)"
out="$base/out"
mkdir -p "$out/build" "$out/logs"
cd "$base"
unset LEAN_PATH
python3 inspect.py "$MATHLIB" "$MATVEEV" | tee "$out/pins.log"
lean --version | tee "$out/version.log"
grep -Fq 'version 4.36.0' "$out/version.log"
python3 build.py | tee "$out/build.log"
export LEAN_PATH="$out/build:$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
cd "$base/proof"
for m in Foundation PrimeTerminal PrimeDescent BrickReduction BrickLeg Orbit Digits Fast Exclude Table Cover Trillion Quartic Shape DirectLarge Source Quadratic LogGrowth Arch Coeff Scale ConjectureE Sharp; do
 echo "===== $m ====="
 lean -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$out/build/$m.olean" "$m.lean" 2>&1 | tee "$out/logs/$m.log"
 if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool' "$out/logs/$m.log";then exit 1;fi
 if grep 'depends on axioms:' "$out/logs/$m.log" | grep -vE 'depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$'; then exit 1; fi
done
for key in Matveev.matveev_real PrimeBrick.Logs.orbit_impossible PerfectCuboid.BrickPrimePower.no_brick_eq PerfectCuboid.BrickPrimePower.no_equation PerfectCuboid.BrickPrimePower.conjecture_E EulerBrick.IsEulerBrick.no_prime_power;do
 grep -Fxq "'$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/logs/ConjectureE.log"
done
for key in EulerBrick.IsEulerBrick.no_twice EulerBrick.IsEulerBrick.two_prime_factors EulerBrick.sharp_odd EulerBrick.sharp_even;do
 grep -Fxq "'$key' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/logs/Sharp.log"
done
echo "PASS: problem statements and standard-axiom audit."
leanchecker -v ConjectureE 2>&1 | tee "$out/logs/replay.log"
leanchecker -v Sharp 2>&1 | tee "$out/logs/Sharp.replay.log"
echo "PASS: kernel module replay."
if [ "${FRESH:-0}" = 1 ]; then
 leanchecker -v --fresh Sharp 2>&1 | tee "$out/logs/fresh.log"
 echo "PASS: kernel replay from an empty environment."
fi
