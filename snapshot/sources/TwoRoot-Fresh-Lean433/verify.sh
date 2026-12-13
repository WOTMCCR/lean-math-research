#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?Pass an existing mathlib4 checkout at 0df444a360eaa60ab8c11dca51a86af692955474}" && pwd)"
source_root="$(cd "${2:?Pass an existing yachi/lean-playground checkout at fa9f1abf44db835b54667120a3c545a7eb2c30e7}" && pwd)"
rel=LeanPlayground/PerfectCuboid
cd "$cert"
unset PYTHONOPTIMIZE
python3 validate.py "$mathlib" "$source_root"
mkdir -p "$cert/out"
out="$(mktemp -d "$cert/out/check.XXXXXX")"
cd "$out"
mkdir -p "$out/$rel"
cp "$cert/upstream.sha256" "$out/"
cp "$cert/"*.lean "$out/"
python3 "$cert/prepare.py" "$source_root/$rel"
python3 "$cert/bridge.py" "$source_root/$rel"
python3 "$cert/validate.py" --prepared "$out"
cd "$mathlib"
unset LEAN_PATH
lake env lean --version |tee "$out/version.log"
grep -Fq 'version 4.33.1' "$out/version.log"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
flags=(-j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
cd "$out"
for mod in PolyCharP PolyNegOne PolyPythagoras PolyGenusOne Basic CongruentRank ConfigCuboid PolynomialCuboid PolyQuadraticEdge PolyTwoRootGeneral; do
  echo "Upstream dependency: $mod"
  lean -j2 -DwarningAsError=true --root "$out/src" -o "$out/$rel/$mod.olean" "$out/src/$rel/$mod.lean" 2>&1 |tee "$out/$mod.log"
done
for mod in Sparse Boundary TwoRoot Mobius Projective Answers; do
  echo "Proof: $mod"
  lean --root "$out" "${flags[@]}" -o "$out/$mod.olean" "$out/$mod.lean" 2>&1 |tee "$out/$mod.log"
  python3 "$cert/validate.py" --audit "$out/$mod.log"
  leanchecker -v "$mod" 2>&1 |tee "$out/$mod.replay.log"
done
if [ "${FRESH:-0}" = 1 ]; then
  leanchecker -v --fresh Answers 2>&1 |tee "$out/Answers.fresh.log"
fi
echo "PASS. Output: $out"
