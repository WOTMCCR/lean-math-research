"""Generate the exact upstream-facing proof from the pinned source.

Only the coefficient/shape obstruction is replaced. The upstream support
extraction, face reduction, normalization, and parallelism steps are reused.
"""
from pathlib import Path
import sys,hashlib
src=Path(sys.argv[1])/'PolyTwoRootGeneral.lean'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='27ad67a8bd8c527552acb94be8173f7d3f95f05962f0d53362799508ae42860c'
lines=src.read_text().splitlines()
def part(i,j):
    return '\n'.join(lines[i-1:j])+'\n'
def new(name):
    return name+'_odd'
def theorem(i,j,name,aux='h2'):
    t=part(i,j).replace('[CharZero K]','('+aux+' : (2:K) ≠ 0)')
    return t.replace(name,new(name),1)
header="""import Sparse
import LeanPlayground.PerfectCuboid.PolyTwoRootGeneral

/-! Adapted proof glue for PolyTwoRootGeneral. The original source is
pinned and not modified; see bridge.py for the exact transformations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
open Polynomial
namespace PerfectCuboid.PolyTwoRootGeneral
open PolyCharP PolyQuadraticEdge
variable {K : Type*} [Field K]
"""
fold="""    have hb := hl₁.box hb₁
    have hh : ∑ s ∈ S, C (cf s) * Hexagon.tile s = 0 := hrelS
    rcases hl₁ with hl|hl
    · apply Hexagon.no_thin hzS hsub (f:=Prod.fst) _ _ _ (Hexagon.low_first hc hh)
      all_goals simp only [mir];omega
    · apply Hexagon.no_thin hzS hsub (f:=Prod.snd) _ _ _ (Hexagon.low_second hc hh)
      all_goals simp only [mir];omega
"""
finish="""  have symm : Hexagon.Mirror S j k := by
    intro x hx
    have hb := hbox x hx
    exact ⟨_,hmirS _ hx,by simp only [mir];omega,by simp only [mir];omega⟩
  exact Hexagon.sparse h2 symm hcard hzS hc hrelS
"""
p0='no_relation'
p1='exists_parallel_of_edge_X_pow_mul_X_sub_one_pow'
p2='exists_parallel_of_two_root_edge'
p3='proportional_of_two_root_edge'
p4='proportional_of_splits_roots_card_le_two'
p5='proportional_of_roots_card_le_two'
p6='proportional_of_two_root_space_diag'
out=[header,theorem(369,389,p0)+part(392,421)+fold+part(427,463)+finish]
out.append(theorem(534,539,p1)+part(541,559).replace('refine no_relation ','refine no_relation_odd h2 '))
out.append(theorem(574,588,p2).replace('('+p1+' ','('+new(p1)+' h2 '))
out.append(theorem(592,599,p3).replace('two_ne_zero','h2').replace('('+p2+' ','('+new(p2)+' h2 '))
out.append(theorem(602,606,p3).replace('.'+p3+' ','.'+new(p3)+' h2 '))
out.append(theorem(631,635,p4).replace('.'+p3+' ','.'+new(p3)+' h2 '))
out.append(theorem(641,644,p5).replace('.'+p4+' ','.'+new(p4)+' h2 '))
out.append(theorem(692,736,p6).replace(
    '  have hprop := hsw.'+p3+' ',
    '  have h2L : (2:L) ≠ 0 := by rw [← map_ofNat φ 2];exact (map_ne_zero φ).2 h2\n  have hprop := hsw.'+new(p3)+' h2L '))
out.append('\n'.join('#print axioms '+new(p) for p in [p0,p1,p2]))
out.append('end PerfectCuboid.PolyTwoRootGeneral')
out.append('\n'.join('#print axioms PerfectCuboid.PolyCharP.IsNondegCuboid.'+new(p) for p in [p3,p4,p5,p6]))
out.append('#print axioms PerfectCuboid.PolyCharP.IsCuboid.'+new(p3))
srcout='\n'.join(out)+'\n'
assert '[CharZero K]' not in srcout
Path('TwoRoot.lean').write_text(srcout)
