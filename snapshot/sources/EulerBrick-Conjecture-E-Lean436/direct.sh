#!/usr/bin/env bash
# Use the actual upstream Lean modules, not a restatement of the definitions.
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
M="$(cd "${1:?mathlib4}" && pwd)"
Y="$(cd "${2:?lean-playground}" && pwd)"
cd "$base"
D="$base/out/upstream"
mkdir -p "$D/src" "$D/build/LeanPlayground/PerfectCuboid" "$D/logs"
python3 - "$Y" "$D" <<'PY'
import hashlib,re,sys
from pathlib import Path
y,d=map(Path,sys.argv[1:])
if not __debug__:raise SystemExit('Python assertions required')
for module,expected in zip(['Basic','EdgePrimePower','BrickPrimePower'],[
'28874551b166e4e19e50c4114da70a97db1b2b86301c2a12e0f06d9574b16cf7',
'0797372a4b8b7fc273abdaba1c92b031c10d94556daca8b278b62c7239824755',
'6ddfd16f07380a2ee51cd16e426a0ae35a704ca9ce8a4352225c23e6dee86446']):
 p=y/'LeanPlayground/PerfectCuboid'/(module+'.lean')
 assert hashlib.sha256(p.read_bytes()).hexdigest()==expected,p
 print('PASS upstream unchanged:',p.name,expected)
for p in Path('proof').glob('*.lean'):
 text=p.read_text()
 if p.stem in ('BrickReduction','Source'):
  ref='BrickPrimePower.lean' if p.stem=='BrickReduction' else 'Basic.lean'
  tag='def BrickEq' if p.stem=='BrickReduction' else 'structure IsEulerBrick'
  definition=re.search('^'+tag+r' [^\n]*\n(?: +[^\n]+\n)+',text,re.M).group(0)
  assert definition in (y/'LeanPlayground/PerfectCuboid'/ref).read_text()
  text='import LeanPlayground.PerfectCuboid.BrickPrimePower\n'+text.replace(definition,'')
  print('removed duplicate definition in copy:',p.name,tag)
 (d/'src'/p.name).write_text(text)
PY
unset LEAN_PATH
export LEAN_PATH="$D/build:$base/out/build:$(cd "$M" && lake env printenv LEAN_PATH)"
cd "$Y"
for mod in Basic EdgePrimePower BrickPrimePower; do
 name="LeanPlayground/PerfectCuboid/$mod"
 echo "=== upstream: $mod ==="
 lean -j2 -o "$D/build/$name.olean" "$name.lean" 2>&1 | tee "$D/logs/$mod.log"
done
cd "$D/src"
for mod in Foundation PrimeTerminal PrimeDescent BrickReduction BrickLeg Orbit Digits Fast Exclude Table Cover Trillion Quartic Shape DirectLarge Source Quadratic LogGrowth Arch Coeff Scale ConjectureE Sharp; do
 echo "=== proof: $mod ==="
 lean -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$D/build/$mod.olean" "$mod.lean" 2>&1 |tee "$D/logs/$mod.log"
done
cp "$base/DirectOriginal.lean" "$D/src/DirectOriginal.lean"
lean -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$D/build/DirectOriginal.olean" DirectOriginal.lean 2>&1 | tee "$D/logs/DirectOriginal.log"
python3 - "$D/logs/DirectOriginal.log" <<'PY'
import sys
from pathlib import Path
s=' '.join(Path(sys.argv[1]).read_text().split())
for name in ('exists_isEulerBrick_prime_pow_iff','direct_original'):
 if "'PerfectCuboid.BrickPrimePower."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in s:
  raise SystemExit('axiom check failed: '+name)
PY
leanchecker -v DirectOriginal
echo "PASS: direct original reduction and kernel module replay."

if [ "${FRESH:-0}" = 1 ]; then
 leanchecker -v --fresh DirectOriginal
 echo "PASS: direct original reduction, empty-environment kernel replay."
fi
