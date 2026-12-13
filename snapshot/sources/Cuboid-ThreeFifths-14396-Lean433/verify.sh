#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?Pass mathlib4 at 0df444a360eaa60ab8c11dca51a86af692955474}" && pwd)"
fc="$(cd "${2:?Pass formal-conjectures at 9bc65daced6ad17f08f3fada894af359ce75c38b}" && pwd)"
cd "$cert"
unset PYTHONOPTIMIZE
python3 check.py "$mathlib" "$fc"
mkdir -p out
out="$(mktemp -d "$cert/out/run.XXXXXX")"
cd "$mathlib"
unset LEAN_PATH
lake env lean --version | tee "$out/version.log"
grep -Fq 'version 4.33.1' "$out/version.log"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$out"
for mod in Initial Wide Approximate Saving Triangle EdgeSaving PrimeFactor PrimeCap Comparison AllUnits Wedge Runge Ninth RungeTwo Discrete Residual Scarcity Separation Density Finite512 Close Pell Balanced Cofactor PrimeLink SecondOrder Orientation PowerProfile Taylor ThirdGap ThirdOrder Drift DriftEqual Secondary DualError ErrorSplit PrimaryBound MainTriangle MainEdge Distinction ConcreteBrick; do
    echo "Proof: $mod"
    lean --root "$cert" -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
      -o "$out/$mod.olean" "$cert/$mod.lean" 2>&1 |tee "$out/$mod.log"
    python3 "$cert/check.py" --audit "$out/$mod.log"
    leanchecker -v "$mod" 2>&1 |tee "$out/$mod.replay.log"
done
if [ "${FRESH:-0}" = 1 ]; then
    leanchecker -v --fresh ConcreteBrick 2>&1 |tee "$out/ConcreteBrick.fresh.log"
fi
for mod in Support Early; do
    echo "Proof: $mod"
    lean --root "$cert" -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
      -o "$out/$mod.olean" "$cert/$mod.lean" 2>&1 |tee "$out/$mod.log"
    python3 "$cert/check.py" --audit "$out/$mod.log"
    leanchecker -v "$mod" 2>&1 |tee "$out/$mod.replay.log"
done
echo 'PASS: 43 modules, 141 exact standard-only axiom audits and module replay.'
