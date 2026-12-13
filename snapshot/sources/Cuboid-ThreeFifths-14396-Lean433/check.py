from pathlib import Path
import re,sys,hashlib
if not __debug__:raise SystemExit("Use Python without -O")
root=Path(__file__).resolve().parent
names={
  "Initial": [
    "EulerBrick.question_iff",
    "EulerBrick.euler_example",
    "EulerBrick.not_perfect_example",
    "PowerBound.obstruction",
    "EulerBrick.IsPerfectCuboid.local_power_bound",
    "EulerBrick.IsPerfectCuboid.prime_power_bound",
    "EulerBrick.IsPerfectCuboid.all_edge_power_bound",
    "EulerBrick.IsPerfectCuboid.power_cube",
    "EulerBrick.IsPerfectCuboid.common_factor_forced",
    "EulerBrick.example_family"
  ],
  "Wide": [
    "PowerBound.Wide.split",
    "PowerBound.Data.long_factor"
  ],
  "Approximate": [
    "PowerBound.Data.residue",
    "PowerBound.Data.approximate",
    "PowerBound.Approx.deviation"
  ],
  "Saving": [
    "PowerBound.Approx.exact_gap",
    "PowerBound.Approx.gap_bound",
    "PowerBound.Approx.quantitative",
    "PowerBound.Data.bound"
  ],
  "Triangle": [
    "PowerBound.together",
    "PowerBound.separate",
    "PowerBound.nonoriented"
  ],
  "EdgeSaving": [
    "EulerBrick.IsPerfectCuboid.local_power_saving",
    "EulerBrick.IsPerfectCuboid.prime_power_saving",
    "EulerBrick.IsPerfectCuboid.all_edge_power_saving",
    "EulerBrick.IsPerfectCuboid.edge_exponent",
    "EulerBrick.IsPerfectCuboid.both",
    "EulerBrick.separating"
  ],
  "PrimeFactor": [
    "PowerBound.prime_conflict",
    "PowerBound.no_large_prime"
  ],
  "PrimeCap": [
    "EulerBrick.IsPerfectCuboid.all_edge_prime_cap",
    "EulerBrick.IsPerfectCuboid.root_cap",
    "EulerBrick.IsPerfectCuboid.factor_profile"
  ],
"Comparison":["EulerBrick.Comparison.no_2163","EulerBrick.Comparison.concrete","EulerBrick.Comparison.family"],

  "AllUnits": [
    "PowerBound.third_unit",
    "PowerBound.all_units"
  ],
  "Wedge": [
    "PowerBound.max_denominator",
    "PowerBound.floor_relation",
    "PowerBound.wedge_divisibility",
    "PowerBound.wedge_of_pairs"
  ],
  "Runge": [
    "PowerBound.Wedge.runge_identity",
    "PowerBound.Wedge.not_between",
    "PowerBound.Wedge.short_gap"
  ],
  "Ninth": [
    "PowerBound.Wedge.product",
    "PowerBound.Wedge.side_power",
    "PowerBound.Wedge.ninth",
    "PowerBound.Wedge.narrow"
  ],
  "RungeTwo": [
    "PowerBound.Wedge.runge_two",
    "PowerBound.Wedge.shorter_gap",
    "PowerBound.Wedge.interval"
  ],
  "Discrete": [
    "PowerBound.Exception.floor",
    "EulerBrick.IsPerfectCuboid.all_edge_prime_alternative",
    "EulerBrick.IsPerfectCuboid.prime_floor"
  ],
  "Residual": [
    "PowerBound.Wedge.denominator",
    "PowerBound.Wedge.discriminant_impossible",
    "PowerBound.Wedge.not_one"
  ],
  "Scarcity": [
    "PowerBound.Wedge.lower",
    "PowerBound.Wedge.sublinear",
    "PowerBound.Wedge.twist",
    "PowerBound.Wedge.scarcity",
    "EulerBrick.IsPerfectCuboid.prime_scarcity"
  ],
  "Separation": [
    "PowerBound.Rare.low_slope",
    "PowerBound.Rare.high_slope",
    "PowerBound.Rare.separation"
  ],
  "Density": [
    "PowerBound.Rare.sample",
    "PowerBound.Rare.effective",
    "PowerBound.Rare.density_zero",
    "EulerBrick.IsPerfectCuboid.rare_cofactor"
  ],
  "Finite512": [
    "PowerBound.Wedge.level",
    "PowerBound.Wedge.base",
    "PowerBound.Wedge.coarse"
  ],
  "Close": [
    "PowerBound.Wedge.lower_even",
    "PowerBound.Wedge.strict",
    "PowerBound.Wedge.square",
    "EulerBrick.IsPerfectCuboid.precise_prime"
  ],
  "Pell": [
    "PowerBound.pell_descent"
  ],
  "Balanced": [
    "PowerBound.Wedge.unequal",
    "PowerBound.Wedge.no_chain",
    "PowerBound.Wedge.maximum_power",
    "PowerBound.Wedge.balanced"
  ],
  "Cofactor": [
    "PowerBound.Wedge.small_side",
    "PowerBound.Wedge.power_max",
    "PowerBound.Wedge.second_power",
    "EulerBrick.IsPerfectCuboid.cofactor_profile"
  ],
  "PrimeLink": [
    "PowerBound.Wedge.common_part",
    "PowerBound.Wedge.near_sign",
    "PowerBound.Wedge.twice_power",
    "PowerBound.Wedge.square_quotient"
  ],
  "SecondOrder": [
    "PowerBound.Wedge.no_cancellation",
    "PowerBound.Wedge.second_order"
  ],
  "Orientation": [
    "PowerBound.Wedge.gap_part",
    "PowerBound.Wedge.oriented_base",
    "PowerBound.Wedge.oriented_order"
  ],
  "PowerProfile": [
    "PowerBound.Wedge.size_estimate",
    "PowerBound.Wedge.oriented_power",
    "PowerBound.Wedge.power_five_ninths",
    "EulerBrick.IsPerfectCuboid.cofactor_five_ninths"
  ],
  "Taylor": [
    "PowerBound.Wedge.taylor6",
    "PowerBound.Wedge.taylor_sign"
  ],
  "ThirdGap": [
    "PowerBound.Wedge.no_third_square",
    "PowerBound.Wedge.third_plus",
    "PowerBound.Wedge.third_minus"
  ],
  "ThirdOrder": [
    "PowerBound.Wedge.third_order"
  ],
  "Drift": [
    "PowerBound.Wedge.make_drift",
    "PowerBound.Wedge.drift_aux"
  ],
  "DriftEqual": [
    "PowerBound.Wedge.diagonal",
    "PowerBound.Wedge.diagonal_bound",
    "PowerBound.Wedge.off_diagonal"
  ],
  "Secondary": [
    "PowerBound.Wedge.reduced_six",
    "PowerBound.Wedge.oriented_advanced",
    "PowerBound.Wedge.power_seven_thirteenths",
    "EulerBrick.IsPerfectCuboid.cofactor_seven_thirteenths"
  ],
  "DualError": [
    "PowerBound.Data.expanded",
    "PowerBound.Approx.refined"
  ],
  "ErrorSplit": [
    "PowerBound.ErrorPair.split",
    "PowerBound.ErrorPair.compare_powers",
    "PowerBound.ErrorPair.flat",
    "PowerBound.ErrorPair.outside"
  ],
  "PrimaryBound": [
    "PowerBound.ErrorPair.product_branch",
    "PowerBound.ErrorPair.square_branch",
    "PowerBound.Data.three_fifths"
  ],
  "MainTriangle": [
    "PowerBound.Sharper.together",
    "PowerBound.Sharper.separate",
    "PowerBound.Sharper.nonoriented"
  ],
  "MainEdge": [
    "PowerBound.scaled_full",
    "PowerBound.scaled_three_fifths",
    "EulerBrick.IsPerfectCuboid.local_three_fifths",
    "EulerBrick.IsPerfectCuboid.all_edge_three_fifths",
    "EulerBrick.IsPerfectCuboid.power_three_fifths",
    "EulerBrick.IsPerfectCuboid.power_fifth"
  ],
  "Distinction": [
    "EulerBrick.Comparison.improved_family"
  ],
  "ConcreteBrick": [
    "EulerBrick.Comparison.first_survives",
    "EulerBrick.Comparison.no_5491",
    "EulerBrick.Comparison.improved_concrete"
  ]
,
  "Support":["EulerBrick.Comparison.fifty_five","EulerBrick.Comparison.beyond_two_primes"],
  "Early":["PowerBound.Early.threshold","PowerBound.Early.large","EulerBrick.IsPerfectCuboid.no_early_exception"]
}
if sys.argv[1]=='--audit':
 p=Path(sys.argv[2]);r=p.read_text()
 assert not re.search('sorryAx|warning:|error:|Lean.ofReduceBool',r)
 nochoice={'PowerBound.Wedge.'+n for n in ['common_part','square_quotient','taylor6','taylor_sign']}
 nochoice.add('PowerBound.ErrorPair.split')
 nochoice.add('EulerBrick.Comparison.fifty_five')
 def expected(n):
    axioms='propext, Quot.sound' if n in nochoice else 'propext, Classical.choice, Quot.sound'
    return "'%s' depends on axioms: [%s]"%(n,axioms)
 assert r.strip().splitlines()==[expected(n) for n in names[p.stem]]
 print("PASS:",p.stem,len(names[p.stem]),"standard-only audits.")
 raise SystemExit()
m,fc=map(Path,sys.argv[1:3])
target=fc/'FormalConjectures/Wikipedia/EulerBrick.lean'
for p,h in [(target,'39300c3a0907baf39195149121d2c8442745be95faff68165908b06da6e206eb'),
 (m/'lean-toolchain','3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71'),
 (m/'lake-manifest.json','1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03')]:
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h
old=target.read_text();src=(root/'Initial.lean').read_text()
for n in ['IsEulerBrick','IsPerfectCuboid']:
 block=('def '+n+' '+old.split('def '+n+' ')[1].split('\n\n')[0])
 assert block in src,n
assert '∃ a b c : ℕ+, IsPerfectCuboid a b c' in old and '∃ a b c : ℕ+, IsPerfectCuboid a b c' in src
for n in names:
 s=(root/(n+'.lean')).read_text()
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx|run_tac|run_cmd)\b',s)
print('PASS: exact upstream definitions, toolchain and lockfile pins; source checks.')
