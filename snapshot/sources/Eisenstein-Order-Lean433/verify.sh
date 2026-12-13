#!/usr/bin/env bash
set -euo pipefail
cert="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?Pass an existing mathlib4 checkout at 0df444a360eaa60ab8c11dca51a86af692955474}" && pwd)"
source_root="$(cd "${2:?Pass an existing yachi/lean-playground checkout at fa9f1abf44db835b54667120a3c545a7eb2c30e7}" && pwd)"
rel=LeanPlayground/PerfectCuboid/LatticeBox
cd "$cert"
python3 inspect.py "$mathlib" "$source_root"
cd "$mathlib"
unset LEAN_PATH
mkdir -p "$cert/out"
out="$(mktemp -d "$cert/out/check.XXXXXX")"
mkdir -p "$out/LeanPlayground/PerfectCuboid"
lake env lean --version | tee "$out/version.log"
grep -Fq 'version 4.33.1' "$out/version.log"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
flags=(-j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean -j2 --root "$source_root" -o "$out/$rel.olean" "$source_root/$rel.lean" 2>&1 | tee "$out/LatticeBox.log"
for mod in Eisenstein Original; do
  lean --root "$cert" "${flags[@]}" -o "$out/$mod.olean" "$cert/$mod.lean" 2>&1 |tee "$out/$mod.log"
  diff -u <(LC_ALL=C sort "$cert/logs/$mod.log") <(LC_ALL=C sort "$out/$mod.log")
  python3 "$cert/inspect.py" --audit "$out/$mod.log"
  leanchecker -v "$mod" 2>&1 |tee "$out/$mod.replay.log"
done
if [ "${FRESH:-0}" = 1 ]; then
  leanchecker -v --fresh Eisenstein 2>&1 |tee "$out/Eisenstein.fresh.log"
fi
echo "PASS. Output: $out"
