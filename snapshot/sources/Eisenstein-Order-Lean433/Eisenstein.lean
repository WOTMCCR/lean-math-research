import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor

/-!
# Duplication on Y² = X(X² + AX + B²)

The abscissa function takes value zero at infinity; thus the rational
duplication formula is also valid at the exceptional denominator zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000
namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K] [CharZero K]

def cubic (A B : K) : Affine K := ⟨0,A,0,B^2,0⟩
def absc {E : Affine K} : E.Point → K
  | .zero => 0
  | .some x _ _ => x

omit [CharZero K] in
theorem equation {A B x y : K} :
    (cubic A B).Equation x y ↔ y^2 = x*(x^2+A*x+B^2) := by
  rw [equation_iff]
  simp [cubic]
  ring_nf

theorem regular {A B x y : K} (h : y^2 = x*(x^2+A*x+B^2)) (hy : y ≠ 0) :
    (cubic A B).Nonsingular x y := by
  rw [nonsingular_iff']
  exact ⟨equation.mpr h,Or.inr (by simp [cubic,hy])⟩

def dbl (A B x : K) : K := (x^2-B^2)^2 / (4*x*(x^2+A*x+B^2))

theorem neg_ne {A B x y : K} (hy : y ≠ 0) : y ≠ (cubic A B).negY x y := by
  intro he
  have : 2*y = 0 := by simp [negY,cubic] at he; rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_ne_zero (by norm_num) hy) this

variable [DecidableEq K]

theorem double_point {A B x y : K} (h : (cubic A B).Nonsingular x y) (hy : y ≠ 0) :
    absc ((2:ℕ) • Point.some x y h) = dbl A B x := by
  have he := equation.mp h.1
  have hn := neg_ne (A:=A) (B:=B) (x:=x) hy
  rw [two_nsmul,Point.add_of_Y_ne hn,absc,slope_of_Y_ne rfl hn]
  unfold dbl
  rw [mul_assoc (4:K),← he]
  simp only [addX,negY,cubic,zero_mul,sub_zero,add_zero,sub_neg_eq_add,← two_mul]
  field_simp
  rw [he]
  ring

theorem double_X {A B : K} (P : (cubic A B).Point) :
    absc ((2:ℕ) • P) = dbl A B (absc P) := by
  cases P with
  | zero =>
    change absc ((2:ℕ) • (0 : (cubic A B).Point)) = dbl A B 0
    rw [smul_zero]
    simp [dbl,absc]
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      have he := equation.mp h.1
      have hn : (0:K) = (cubic A B).negY x 0 := by simp [negY,cubic]
      rw [two_nsmul,Point.add_of_Y_eq rfl hn,absc,dbl,mul_assoc (4:K),← he]
      simp [absc]
    · exact double_point h hy

theorem double_slope {A B x y : K} (hy : y ≠ 0) :
    (cubic A B).slope x x y y = (3*x^2+2*A*x+B^2)/(2*y) := by
  rw [slope_of_Y_ne rfl (neg_ne hy)]
  simp [negY,cubic,two_mul]

#print axioms double_X
end Eis

/-!
# A denominator criterion for the duplication orbit

Every doubling of a point with a pole at a characteristic-two specialization
multiplies its abscissa by another quantity with such a pole.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
namespace Eis
open WeierstrassCurve Affine

variable {R K : Type*} [CommRing R] [Field K]
variable {f : R →+* K} {ρ : R →+* ZMod 2}

def Pole (f : R →+* K) (ρ : R →+* ZMod 2) (x : K) : Prop :=
  ∃ u v : R, ρ u = 1 ∧ ρ v = 0 ∧ f v ≠ 0 ∧ x = f u / f v

theorem unit_ne (hf : Function.Injective f) {x : R} (hu : ρ x = 1) : f x ≠ 0 := by
  intro hn
  have : x = 0 := hf (hn.trans (map_zero f).symm)
  rw [this,map_zero] at hu
  exact zero_ne_one hu

theorem Pole.ne_zero {x : K} (hx : Pole f ρ x) (hf : Function.Injective f) : x ≠ 0 := by
  rcases hx with ⟨u,v,hu,_,hv,rfl⟩
  exact div_ne_zero (unit_ne hf hu) hv

theorem Pole.ne_one {x : K} (hx : Pole f ρ x) (hf : Function.Injective f) : x ≠ 1 := by
  rcases hx with ⟨u,v,hu,hv,hn,rfl⟩
  intro h
  have he : u = v := hf (by simpa using (div_eq_iff hn).mp h)
  rw [he,hv] at hu
  exact zero_ne_one hu

theorem Pole.mul {x y : K} (hx : Pole f ρ x) (hy : Pole f ρ y) : Pole f ρ (x*y) := by
  rcases hx with ⟨a,b,ha,hb,hb',rfl⟩
  rcases hy with ⟨c,d,hc,hd,hd',rfl⟩
  refine ⟨a*c,b*d,by simp [ha,hc],by simp [hb,hd],?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hb' hd'
  · rw [map_mul,map_mul,div_mul_div_comm]

variable [CharZero K]

theorem growth (A B : R) (hf : Function.Injective f) {x : K} (hx : Pole f ρ x) :
    ∃ z, Pole f ρ z ∧ dbl (f A) (f B) x = x * z := by
  rcases hx with ⟨u,v,hu,hv,hv0,rfl⟩
  let L := u^2 + A*u*v+B^2*v^2
  let U := (u^2-B^2*v^2)^2
  let V := 4*u^2*L
  have hL : ρ L = 1 := by simp [L,hu,hv]
  have hU : ρ U = 1 := by simp [U,hu,hv]
  have hV : ρ V = 0 := by
    rw [show V = 4*u^2*L from rfl,map_mul,map_mul,map_ofNat]
    rw [show (4 : ZMod 2)=0 by decide,zero_mul,zero_mul]
  have hL0 := unit_ne hf hL
  have hu0 := unit_ne hf hu
  have hV0 : f V ≠ 0 := by
    simp only [V,map_mul,map_ofNat,map_pow]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu0)) hL0
  refine ⟨_,⟨U,V,hU,hV,hV0,rfl⟩,?_⟩
  have he : (f u/f v)^2+f A*(f u/f v)+(f B)^2=f L/(f v)^2 := by
    simp only [L,map_add,map_mul,map_pow]
    field_simp
  unfold dbl
  rw [he]
  simp only [U,V,map_mul,map_pow,map_sub,map_ofNat]
  field_simp

variable {H : Type*} [AddCommGroup H]

def orbit (P : H) (n : ℕ) : H := (2^n : ℕ) • P

theorem orbit_succ (P : H) (n : ℕ) :
    orbit P (n+1) = (2:ℕ) • orbit P n := by
  simp only [orbit,pow_succ,mul_nsmul]

theorem pole_criterion (A B : R) (hf : Function.Injective f)
    (F : H → K) (dup : ∀ Q, F ((2:ℕ) • Q) = dbl (f A) (f B) (F Q)) {P : H}
    (hp : Pole f ρ (F P)) : ¬ IsOfFinAddOrder P := by
  have hu (i : ℕ) : Pole f ρ (F (orbit P i)) := by
    induction i with
    | zero => simpa [orbit] using hp
    | succ i ih =>
      obtain ⟨z,hz,he⟩ := growth A B hf ih
      rw [orbit_succ,dup,he]
      exact ih.mul hz
  have step {i j : ℕ} (h : i < j) :
      ∃ z, Pole f ρ z ∧ F (orbit P j) = F (orbit P i) * z := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨z,hz,he⟩ := growth A B hf (hu j)
      rw [orbit_succ,dup,he]
      by_cases h' : i=j
      · subst i
        exact ⟨z,hz,rfl⟩
      obtain ⟨w,hw,heq⟩ := ih (by omega)
      exact ⟨w*z,hw.mul hz,by rw [heq,mul_assoc]⟩
  have strict {i j : ℕ} (h : i < j) : orbit P i ≠ orbit P j := by
    obtain ⟨z,hz,he⟩ := step h
    intro hh
    rw [← hh] at he
    exact hz.ne_one hf (mul_left_cancel₀ ((hu i).ne_zero hf) (by rw [mul_one,← he]))
  intro hfin
  obtain ⟨n,hn,h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨2^i%n,Nat.mod_lt _ hn⟩ : Fin n))
  have hmod : 2^i ≡ 2^j [MOD n] := congrArg Fin.val he
  have ho : orbit P i = orbit P j := nsmul_eq_nsmul_of_modEq hmod h0
  rcases lt_or_gt_of_ne hij with h|h
  · exact strict h ho
  · exact strict h ho.symm

theorem pole_infinite [DecidableEq K] (A B : R) (hf : Function.Injective f)
    {P : (cubic (f A) (f B)).Point}
    (hp : Pole f ρ (absc P)) : ¬ IsOfFinAddOrder P :=
  pole_criterion A B hf absc double_X hp

#print axioms growth
#print axioms pole_criterion
#print axioms pole_infinite
end Eis

/-!
# Coordinate computations and the Eisenstein curve

All computations use the group law of Mathlib's nonsingular points.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000

namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K]

def At {W : Affine K} (P : W.Point) (x y : K) : Prop :=
  ∃ h : W.Nonsingular x y, P = .some x y h

theorem At.x {W : Affine K} {P : W.Point} {x y : K} (h : At P x y) : absc P = x := by
  rcases h with ⟨h,rfl⟩
  rfl

theorem At.eq {W : Affine K} {P Q : W.Point} {x y : K} (h : At P x y)
    (h' : At Q x y) : P = Q := by
  rcases h with ⟨_,rfl⟩
  rcases h' with ⟨_,rfl⟩
  rfl

theorem At.on {A B x y : K} {P : (cubic A B).Point} (h : At P x y) :
    y^2 = x*(x^2+A*x+B^2) := by
  obtain ⟨hh,_⟩ := h
  exact equation.mp hh.1

theorem At.neg {A B x y : K} {P : (cubic A B).Point} (h : At P x y) : At (-P) x (-y) := by
  rcases h with ⟨hh,rfl⟩
  have he : (cubic A B).negY x y = -y := by simp [negY,cubic]
  rw [← he,Point.neg_some]
  exact ⟨_,rfl⟩

section
variable [DecidableEq K]

theorem At.add_formula {A B x y u v z w l : K} {P Q : (cubic A B).Point}
    (hp : At P x y) (hq : At Q u v)
    (hn : ¬(x = u ∧ y = (cubic A B).negY u v))
    (hl : (cubic A B).slope x u y v = l)
    (hx : l^2 - A - x - u = z) (hy : l*(x-z)-y=w) :
    At (P+Q) z w := by
  rcases hp with ⟨h,rfl⟩
  rcases hq with ⟨h',rfl⟩
  rw [Point.add_some hn]
  have h₁ : (cubic A B).addX x u ((cubic A B).slope x u y v) = z := by
    rw [hl,addX]
    simpa only [cubic,zero_mul,add_zero] using hx
  have h₂ : (cubic A B).addY x u y ((cubic A B).slope x u y v) = w := by
    rw [addY,negAddY,h₁,hl]
    simp only [negY,cubic,zero_mul,sub_zero]
    rw [← hy]
    ring
  rw [← h₂,← h₁]
  exact ⟨_,rfl⟩

theorem At.chord {A B x y u v z w l : K} {P Q : (cubic A B).Point}
    (hp : At P x y) (hq : At Q u v) (hn : x ≠ u)
    (hl : (y-v)/(x-u) = l)
    (hx : l^2 - A - x - u = z) (hy : l*(x-z)-y=w) :
    At (P+Q) z w :=
  hp.add_formula hq (fun h => hn h.1) ((slope_of_X_ne hn).trans hl) hx hy

theorem At.tangent [CharZero K] {A B x y z w l : K} {P : (cubic A B).Point}
    (hp : At P x y) (hn : y ≠ 0) (hl : (3*x^2+2*A*x+B^2)/(2*y)=l)
    (hx : l^2 - A - x - x = z) (hy : l*(x-z)-y=w) :
    At ((2:ℕ) • P) z w := by
  rw [two_nsmul]
  exact hp.add_formula hp (fun h => neg_ne hn h.2) ((double_slope hn).trans hl) hx hy
end

def ac {R : Type*} [CommRing R] (b c : R) : R := 4*b^2-2*b*c+4*c^2
def bc {R : Type*} [CommRing R] (b c : R) : R := 3*b*c
abbrev E (b c : K) := cubic (ac b c) (bc b c)

theorem disc (b c : K) : (E b c).Δ = 20736*b^4*c^4*(b-c)^2*(b^2+b*c+c^2) := by
  simp only [E,cubic,ac,bc,Δ,b₂,b₄,b₆,b₈]
  ring

structure Good (b c : K) : Prop where
  left : b ≠ 0
  right : c ≠ 0
  plus : b+c ≠ 0
  diff : b-c ≠ 0
  norm : b^2+b*c+c^2 ≠ 0
  aux : 5*b^2+6*b*c+5*c^2 ≠ 0

variable [CharZero K] {b c : K}

theorem Good.smooth (h : Good b c) : (E b c).Δ ≠ 0 := by
  rw [disc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 4 h.left)) (pow_ne_zero 4 h.right)) (pow_ne_zero 2 h.diff)) h.norm

theorem Good.regular_base (h : Good b c) : (E b c).Nonsingular (b*c) (2*b*c*(b+c)) := by
  apply regular
  · unfold ac bc; ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.left) h.right) h.plus

def base (h : Good b c) : (E b c).Point := .some _ _ h.regular_base

theorem Good.base_xy (h : Good b c) : At (base h) (b*c) (2*b*c*(b+c)) := ⟨_,rfl⟩

#print axioms disc
#print axioms Good.smooth
#print axioms Good.base_xy
end Eis

/-!
# Explicit coordinates of the first multiples of the small point
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000

namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {b c : K}

def x₂ (b c : K) := 4*b^2*c^2/(b+c)^2
def y₂ (b c : K) := -(2*b^2*c^2*(5*b^2+6*b*c+5*c^2)/(b+c)^3)
def T {R : Type*} [CommRing R] (b c : R) := 9*b^2+14*b*c+9*c^2
def W {R : Type*} [CommRing R] (b c : R) := 9*b^4+76*b^3*c+86*b^2*c^2+76*b*c^3+9*c^4
def x₃ (b c : K) := b*c*(T b c)^2/(b-c)^4
def y₃ (b c : K) := 2*b*c*(b+c)*(T b c)*(W b c)/(b-c)^6
def L {R : Type*} [CommRing R] (b c : R) := (b+3*c)*(3*b+c)*(3*b^2+2*b*c+3*c^2)
def M {R : Type*} [CommRing R] (b c : R) := 4*(b+c)*(5*b^2+6*b*c+5*c^2)
def x₄ (b c : K) := (L b c / M b c)^2

theorem Good.two_xy (h : Good b c) :
    At ((2:ℕ) • base h) (x₂ b c) (y₂ b c) := by
  have hb := h.left
  have hc := h.right
  have hp := h.plus
  refine h.base_xy.tangent (l := 2*(b^2+b*c+c^2)/(b+c)) ?_ ?_ ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc) hp
  · unfold ac bc
    field_simp
    ring
  · unfold ac x₂
    field_simp
    ring
  · unfold x₂ y₂
    field_simp
    ring

omit [CharZero K] [DecidableEq K] in
theorem Good.delta_two (h : Good b c) : x₂ b c - b*c = -(b*c*(b-c)^2/(b+c)^2) := by
  have hp := h.plus
  unfold x₂
  field_simp
  ring

theorem Good.three_xy (h : Good b c) :
    At ((3:ℕ) • base h) (x₃ b c) (-y₃ b c) := by
  have hb := h.left
  have hc := h.right
  have hp := h.plus
  have hm := h.diff
  have hd : x₂ b c ≠ b*c := by
    rw [← sub_ne_zero,h.delta_two,neg_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hb hc) (pow_ne_zero 2 hm)) (pow_ne_zero 2 hp)
  rw [show (3:ℕ) = 2+1 by rfl,add_smul,one_smul]
  refine h.two_xy.chord h.base_xy hd
    (l:=2*(b^4+9*b^3*c+12*b^2*c^2+9*b*c^3+c^4)/((b-c)^2*(b+c))) ?_ ?_ ?_
  · rw [h.delta_two]
    unfold y₂
    field_simp
    ring
  · unfold ac x₂ x₃ T
    field_simp
    ring
  · unfold x₂ y₂ x₃ y₃ T W
    field_simp
    ring

theorem Good.family_xy (h : Good b c) :
    At (-((3:ℕ) • base h)) (x₃ b c) (y₃ b c) := by
  simpa only [neg_neg] using h.three_xy.neg

theorem Good.four_x (h : Good b c) : absc ((4:ℕ) • base h) = x₄ b c := by
  have hb := h.left
  have hc := h.right
  have hp := h.plus
  have ha := h.aux
  rw [show (4:ℕ)=2*2 by rfl,mul_smul,double_X,h.two_xy.x,dbl,
    mul_assoc (4:K),← h.two_xy.on]
  unfold x₂ y₂ bc x₄ L M
  field_simp
  ring

#print axioms Good.two_xy
#print axioms Good.family_xy
#print axioms Good.four_x
end Eis

/-!
# An odd/even criterion, including the two-variable function field case
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
namespace Eis
open WeierstrassCurve Affine

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] [DecidableEq K]
variable {f : R →+* K} {ρ : R →+* ZMod 2}

theorem non_torsion_on {u v : K} (A B : R) (hf : Function.Injective f)
    (ha : f A = u) (hb : f B = v) {Q : (cubic u v).Point}
    (h : Pole f ρ (absc Q)) : ¬ IsOfFinAddOrder Q := by
  subst u v
  exact pole_infinite A B hf h

theorem non_torsion_of_pole {b c : R} (hf : Function.Injective f)
    (h : Good (f b) (f c)) (m : ℕ)
    (hp : Pole f ρ (absc (m • base h))) : ¬ IsOfFinAddOrder (base h) := by
  have ha : f (ac b c) = ac (f b) (f c) := by simp [ac,map_ofNat]
  have hb : f (bc b c) = bc (f b) (f c) := by simp [bc,map_ofNat]
  have hm := non_torsion_on (ac b c) (bc b c) hf ha hb hp
  rintro ht
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  apply hm
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [smul_comm,hz,smul_zero]⟩

theorem opposite_pole {b c : R}
    (h : Good (f b) (f c)) (he : ρ b ≠ ρ c) :
    Pole f ρ (absc ((4:ℕ) • base h)) := by
  rw [h.four_x]
  have hu : ρ (L b c) = 1 := by
    simp only [L,map_mul,map_add,map_pow,map_ofNat]
    exact (show ∀ u v : ZMod 2, u ≠ v →
      (u+3*v)*(3*u+v)*(3*u^2+2*u*v+3*v^2) = 1 by decide +kernel) _ _ he
  have hv : ρ (M b c) = 0 := by
    simp [M,map_ofNat,show (4:ZMod 2)=0 by decide]
  have hm : f (M b c) ≠ 0 := by
    have hs : f (M b c) = M (f b) (f c) := by simp [M,map_ofNat]
    rw [hs,M]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h.plus) h.aux
  refine ⟨(L b c)^2,(M b c)^2,by simp [hu],by simp [hv],?_,?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hm
  · simp [x₄,L,M,map_ofNat,div_pow]

theorem non_torsion_opposite {b c : R} (hf : Function.Injective f)
    (h : Good (f b) (f c)) (he : ρ b ≠ ρ c) :
    ¬ IsOfFinAddOrder (base h) :=
  non_torsion_of_pole hf h 4 (opposite_pole h he)

theorem infinite_family {b c : K} (h : Good b c) (hn : ¬ IsOfFinAddOrder (base h)) :
    ¬ IsOfFinAddOrder (-((3:ℕ) • base h)) := by
  intro ht
  obtain ⟨n,hn',hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  apply hn
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n*3,by omega,?_⟩
  rw [mul_smul]
  simpa only [smul_neg,neg_eq_zero] using hz

#print axioms non_torsion_opposite
#print axioms infinite_family
end Eis

/-!
# Hypotheses for the family and two ways to check them
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
namespace Eis
variable {K R : Type*} [Field K] [CommRing R]

structure Nice (b c : K) : Prop extends Good b c where
  left3 : b+3*c ≠ 0
  right3 : 3*b+c ≠ 0
  extra : T b c ≠ 0
  mid : 3*b^2+2*b*c+3*c^2 ≠ 0
  positiveY : W b c ≠ 0

theorem rational_nice {b c : ℚ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) :
    Nice b c := by
  refine ⟨⟨hb.ne',hc.ne',?_,sub_ne_zero.mpr hne,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    (try unfold T) <;> (try unfold W) <;> positivity

variable {f : R →+* K} {ev : R →+* ℤ} {b c : R}

theorem via_eval (hf : Function.Injective f) {x : R} (hn : ev x ≠ 0) : f x ≠ 0 := by
  intro h
  exact hn (by rw [hf (h.trans (map_zero f).symm),map_zero])

theorem nice_of_eval (hf : Function.Injective f) (hb : ev b = 2) (hc : ev c = 1) :
    Nice (f b) (f c) := by
  have n (x : R) (hn : ev x ≠ 0) := via_eval hf hn
  have nl := n b (by norm_num [hb])
  have nr := n c (by norm_num [hc])
  have h1 := n (b+c) (by norm_num [hb,hc])
  have h2 := n (b-c) (by norm_num [hb,hc])
  have h3 := n (b^2+b*c+c^2) (by norm_num [hb,hc])
  have h4 := n (5*b^2+6*b*c+5*c^2) (by norm_num [hb,hc,map_ofNat])
  have h5 := n (b+3*c) (by norm_num [hb,hc,map_ofNat])
  have h6 := n (3*b+c) (by norm_num [hb,hc,map_ofNat])
  have h7 := n (T b c) (by norm_num [T,hb,hc,map_ofNat])
  have h8 := n (3*b^2+2*b*c+3*c^2) (by norm_num [hb,hc,map_ofNat])
  have h9 := n (W b c) (by norm_num [W,hb,hc,map_ofNat])
  refine ⟨⟨nl,nr,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa [map_ofNat] using h4
  · simpa [map_ofNat] using h5
  · simpa [map_ofNat] using h6
  · simpa [map_ofNat,T] using h7
  · simpa [map_ofNat] using h8
  · simpa [map_ofNat,W] using h9

theorem universal_base [CharZero K] [DecidableEq K] (hf : Function.Injective f)
    (hb : ev b = 2) (hc : ev c = 1) :
    ¬ IsOfFinAddOrder (base (nice_of_eval hf hb hc).toGood) := by
  apply non_torsion_opposite (ρ := (Int.castRingHom (ZMod 2)).comp ev) hf
  simp only [RingHom.comp_apply,hb,hc,map_ofNat,map_one]
  decide

#print axioms rational_nice
#print axioms universal_base
end Eis

/-!
# The generic curve over Frac ℤ[b,c] = ℚ(b,c).
-/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace Eis.Generic
open MvPolynomial
open scoped Classical

abbrev R := MvPolynomial (Fin 2) ℤ
abbrev K := FractionRing R
def ι : R →+* K := algebraMap R K
def ev : R →+* ℤ := MvPolynomial.eval (fun i : Fin 2 => if i=0 then 2 else 1)
def b : K := ι (X 0)
def c : K := ι (X 1)

theorem inj : Function.Injective ι := IsFractionRing.injective R K
instance : CharZero K where
  cast_injective m n h := by
    have hm : ι (m:R) = ι (n:R) := by simpa only [map_natCast] using h
    have hi := congrArg ev (inj hm)
    simpa using hi

theorem hb : ev (X 0) = 2 := by simp [ev]
theorem hc : ev (X 1) = 1 := by simp [ev]
theorem good : Nice b c := nice_of_eval inj hb hc
theorem base_infinite : ¬ IsOfFinAddOrder (base good.toGood) := universal_base inj hb hc
theorem family_infinite : ¬ IsOfFinAddOrder (-((3:ℕ) • base good.toGood)) :=
  infinite_family _ base_infinite
theorem no_multiple (n : ℕ) (hn : 0 < n) : n • (-((3:ℕ) • base good.toGood)) ≠ 0 :=
  fun h => family_infinite (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,h⟩)

#print axioms good
#print axioms base_infinite
#print axioms family_infinite
#print axioms no_multiple
end Eis.Generic
end

/-!
# Explicit birational maps, with the point at infinity fixed

For a point on the two quadrics set V=2a+2r+b, W=2a+2s+c.
Then V(V-4a-2b)=3b² and W(W-4a-2c)=3c². These factorizations
give X=VW and Y=V(X+3c²)-(b-c)X=W(X+3b²)+(b-c)X.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000
namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K] {a b c r s v w x y z : K}

def Quad (b c a r s : K) : Prop :=
  r^2 = a^2+a*b+b^2 ∧ s^2 = a^2+a*c+c^2

def HomQuad (b c a r s z : K) : Prop :=
  r^2 = a^2+a*(b*z)+(b*z)^2 ∧ s^2 = a^2+a*(c*z)+(c*z)^2

def lin (b a r : K) := 2*a+2*r+b
def X (b c a r s : K) := lin b a r * lin c a s
def Y (b c a r s : K) := lin b a r * (X b c a r s+3*c^2) - (b-c)*X b c a r s
def Form (b a v : K) : Prop := v*(v-4*a-2*b) = 3*b^2

theorem form_of_quad (h : r^2 = a^2+a*b+b^2) : Form b a (lin b a r) := by
  unfold Form lin
  linear_combination 4*h

theorem symmetric (hv : Form b a v) (hw : Form c a w) :
    v*(v*w+3*c^2) - (b-c)*(v*w) = w*(v*w+3*b^2)+(b-c)*(v*w) := by
  unfold Form at *
  linear_combination w*hv - v*hw

theorem Y_right (h : Quad b c a r s) :
    Y b c a r s = lin c a s * (X b c a r s+3*b^2) + (b-c)*X b c a r s :=
  symmetric (form_of_quad h.1) (form_of_quad h.2)

theorem cubic_product : (E b c).Equation x y ↔
    (y+(b-c)*x)*(y-(b-c)*x) = x*(x+3*b^2)*(x+3*c^2) := by
  rw [equation]
  unfold ac bc
  constructor <;> intro h <;> linear_combination h

theorem forward (h : Quad b c a r s) : (E b c).Equation (X b c a r s) (Y b c a r s) := by
  rw [cubic_product]
  have hv : Y b c a r s + (b-c)*X b c a r s = lin b a r * (X b c a r s+3*c^2) :=
    sub_add_cancel _ _
  rw [hv,Y_right h,add_sub_cancel_right,X]
  ring

def project (b c a r s z : K) : K × K × K :=
  (z*X (b*z) (c*z) a r s, Y (b*z) (c*z) a r s, z^3)

theorem homogeneous (h : HomQuad b c a r s z) :
    let p := project b c a r s z
    p.2.1^2*p.2.2 = p.1*(p.1^2+ac b c*p.1*p.2.2+(bc b c)^2*p.2.2^2) := by
  have h' : Quad (b*z) (c*z) a r s := h
  have he := equation.mp (forward h')
  dsimp only [project]
  rw [he]
  unfold ac bc
  ring

theorem normalization (hz : z ≠ 0) (h : HomQuad b c a r s z) :
    Quad b c (a/z) (r/z) (s/z) := by
  exact ⟨by field_simp; linear_combination h.1,
    by field_simp; linear_combination h.2⟩

theorem project_normalization (hz : z ≠ 0) :
    X b c (a/z) (r/z) (s/z) = X (b*z) (c*z) a r s / z^2 ∧
    Y b c (a/z) (r/z) (s/z) = Y (b*z) (c*z) a r s / z^3 := by
  unfold Y X lin
  constructor <;> field_simp

theorem origin (b c : K) :
    HomQuad b c 1 1 1 0 ∧ project b c 1 1 1 0 = (0,64,0) := by
  norm_num [HomQuad,project,Y,X,lin]

variable [CharZero K]

theorem Form.nonzero (hv : Form b a v) (hb : b ≠ 0) : v ≠ 0 := by
  intro hz
  unfold Form at hv
  rw [hz,zero_mul] at hv
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb) hv.symm

theorem X_nonzero (hb : b ≠ 0) (hc : c ≠ 0) (h : Quad b c a r s) :
    X b c a r s ≠ 0 :=
  mul_ne_zero ((form_of_quad h.1).nonzero hb) ((form_of_quad h.2).nonzero hc)

def pullA (b v : K) := (v^2-2*b*v-3*b^2)/(4*v)
def pullR (b a v : K) := (v-b)/2-a
def pullV (b c x y : K) := (y+(b-c)*x)/(x+3*c^2)
def pullW (b c x y : K) := (y-(b-c)*x)/(x+3*b^2)

theorem pullA_eq (hn : v ≠ 0) : Form b a v ↔ pullA b v = a := by
  unfold Form pullA
  rw [div_eq_iff (mul_ne_zero (by norm_num) hn)]
  constructor <;> intro h <;> linear_combination h

theorem pullR_eq (hv : Form b a v) : (pullR b a v)^2 = a^2+a*b+b^2 := by
  unfold pullR
  unfold Form at hv
  linear_combination hv/4

theorem pull_lin (b a v : K) : lin b a (pullR b a v) = v := by
  unfold lin pullR; ring

omit [CharZero K] in
theorem recover_form (hv : Form b a v) (hn : v ≠ 0)
    (hs : v*(v*w+3*c^2) - (b-c)*(v*w) = w*(v*w+3*b^2)+(b-c)*(v*w)) :
    Form c a w := by
  unfold Form at *
  apply mul_left_cancel₀ hn
  linear_combination w*hv - hs

theorem left_inv (hb : b ≠ 0) (h : Quad b c a r s)
    (h1 : X b c a r s+3*b^2 ≠ 0) (h2 : X b c a r s+3*c^2 ≠ 0) :
    let v := pullV b c (X b c a r s) (Y b c a r s)
    let w := pullW b c (X b c a r s) (Y b c a r s)
    let a' := pullA b v
    a' = a ∧ pullR b a' v = r ∧ pullR c a' w = s := by
  have hv : pullV b c (X b c a r s) (Y b c a r s) = lin b a r := by
    rw [pullV,Y,sub_add_cancel,mul_div_cancel_right₀ _ h2]
  have hw : pullW b c (X b c a r s) (Y b c a r s) = lin c a s := by
    rw [pullW,Y_right h,add_sub_cancel_right,mul_div_cancel_right₀ _ h1]
  have hf := form_of_quad h.1
  dsimp only
  rw [hv,hw,(pullA_eq (hf.nonzero hb)).mp hf]
  exact ⟨rfl,by unfold pullR lin;ring,by unfold pullR lin;ring⟩

theorem right_inv (h : (E b c).Equation x y)
    (hx : x ≠ 0) (h1 : x+3*b^2 ≠ 0) (h2 : x+3*c^2 ≠ 0) :
    let v := pullV b c x y
    let w := pullW b c x y
    let a := pullA b v
    let r := pullR b a v
    let s := pullR c a w
    Quad b c a r s ∧ X b c a r s = x ∧ Y b c a r s = y := by
  let v := pullV b c x y
  let w := pullW b c x y
  have hv : v*(x+3*c^2) = y+(b-c)*x := div_mul_cancel₀ _ h2
  have hw : w*(x+3*b^2) = y-(b-c)*x := div_mul_cancel₀ _ h1
  have hp : v*w = x := by
    apply mul_right_cancel₀ (mul_ne_zero h1 h2)
    calc
      _ = (v*(x+3*c^2))*(w*(x+3*b^2)) := by ring
      _ = _ := by rw [hv,hw,cubic_product.mp h,mul_assoc]
  have hn : v ≠ 0 := fun hh => hx (by rw [←hp,hh,zero_mul])
  have hf : Form b (pullA b v) v := (pullA_eq hn).mpr rfl
  have hg : Form c (pullA b v) w := recover_form hf hn (by rw [hp,hv,hw];ring)
  refine ⟨⟨pullR_eq hf,pullR_eq hg⟩,?_,?_⟩
  · rw [X,pull_lin,pull_lin];exact hp
  · unfold Y X
    rw [pull_lin,pull_lin,hp,hv,add_sub_cancel_right]

#print axioms forward
#print axioms homogeneous
#print axioms origin
#print axioms left_inv
#print axioms right_inv
end Eis

/-!
# The exact two signs printed in family_identity give the point −3P
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K] {b c : K}

def A (b c : K) := 8*b*c*(b+c)*(3*b^2+6*b*c+7*c^2)*(7*b^2+6*b*c+3*c^2)
def D (b c : K) := (b-c)^2*(b+3*c)*(3*b+c)*T b c
def R (b c : K) := b*(27*b^6+162*b^5*c+673*b^4*c^2+1164*b^3*c^3+
                       1197*b^2*c^4+690*b*c^5+183*c^6)
def S (b c : K) := c*(183*b^6+690*b^5*c+1197*b^4*c^2+1164*b^3*c^3+
                       673*b^2*c^4+162*b*c^5+27*c^6)

def fa (b c : K) := A b c / D b c
def fr (b c : K) := R b c / D b c
def fs (b c : K) := S b c / D b c

theorem family_identity (b c : K) : HomQuad b c (A b c) (R b c) (S b c) (D b c) := by
  unfold HomQuad R S A D T
  constructor <;> ring

theorem Nice.den (h : Nice b c) : D b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.diff) h.left3) h.right3) h.extra

theorem Nice.family (h : Nice b c) : Quad b c (fa b c) (fr b c) (fs b c) :=
  normalization h.den (family_identity b c)

def vPlus (b c : K) := b*(b+3*c)*T b c / ((b-c)^2*(3*b+c))
def wPlus (b c : K) := c*(3*b+c)*T b c / ((b-c)^2*(b+3*c))
def vMinus (b c : K) := -3*b*(b-c)^2*(3*b+c) / ((b+3*c)*T b c)
def wMinus (b c : K) := -3*c*(b-c)^2*(b+3*c) / ((3*b+c)*T b c)

theorem Nice.v_plus (h : Nice b c) : lin b (fa b c) (fr b c) = vPlus b c := by
  have he : 2*A b c+2*R b c+b*D b c = b*(b+3*c)^2*(T b c)^2 := by
    unfold A R D T;ring
  have hd := h.den
  have h1 := h.left3
  have h2 := h.right3
  have h3 := h.diff
  have h4 := h.extra
  calc
    _ = (2*A b c+2*R b c+b*D b c) / D b c := by unfold lin fa fr;field_simp
    _ = _ := by rw [he,vPlus,D];field_simp

theorem Nice.w_plus (h : Nice b c) : lin c (fa b c) (fs b c) = wPlus b c := by
  have he : 2*A b c+2*S b c+c*D b c = c*(3*b+c)^2*(T b c)^2 := by
    unfold A S D T;ring
  have hd := h.den
  have h1 := h.left3
  have h2 := h.right3
  have h3 := h.diff
  have h4 := h.extra
  calc
    _ = (2*A b c+2*S b c+c*D b c) / D b c := by unfold lin fa fs;field_simp
    _ = _ := by rw [he,wPlus,D];field_simp

theorem Nice.v_minus (h : Nice b c) : lin b (fa b c) (-fr b c) = vMinus b c := by
  have he : 2*A b c-2*R b c+b*D b c = -3*b*(b-c)^4*(3*b+c)^2 := by
    unfold A R D T;ring
  have hd := h.den
  have h1 := h.left3
  have h2 := h.right3
  have h3 := h.diff
  have h4 := h.extra
  calc
    _ = (2*A b c-2*R b c+b*D b c) / D b c := by unfold lin fa fr;field_simp;ring
    _ = _ := by rw [he,vMinus,D];field_simp

theorem Nice.w_minus (h : Nice b c) : lin c (fa b c) (-fs b c) = wMinus b c := by
  have he : 2*A b c-2*S b c+c*D b c = -3*c*(b-c)^4*(b+3*c)^2 := by
    unfold A S D T;ring
  have hd := h.den
  have h1 := h.left3
  have h2 := h.right3
  have h3 := h.diff
  have h4 := h.extra
  calc
    _ = (2*A b c-2*S b c+c*D b c) / D b c := by unfold lin fa fs;field_simp;ring
    _ = _ := by rw [he,wMinus,D];field_simp

theorem Nice.family_X (h : Nice b c) : X b c (fa b c) (fr b c) (fs b c) = x₃ b c := by
  have h1 := h.left3
  have h2 : b*3+c ≠ 0 := by rw [mul_comm];exact h.right3
  have h3 := h.diff
  rw [X,h.v_plus,h.w_plus,vPlus,wPlus,x₃]
  field_simp

theorem Nice.family_Y (h : Nice b c) : Y b c (fa b c) (fr b c) (fs b c) = y₃ b c := by
  have h2 : b*3+c ≠ 0 := by rw [mul_comm];exact h.right3
  have h3 := h.diff
  rw [Y,h.family_X,h.v_plus,vPlus,x₃,y₃]
  field_simp
  unfold T W
  ring

variable [CharZero K] [DecidableEq K]

theorem Nice.identify (h : Nice b c) :
    At (-((3:ℕ) • base h.toGood))
      (X b c (fa b c) (fr b c) (fs b c))
      (Y b c (fa b c) (fr b c) (fs b c)) := by
  rw [h.family_X,h.family_Y]
  exact h.toGood.family_xy

def InfiniteAt (b c a r s : K) : Prop :=
  Quad b c a r s ∧ ∃ Q : (E b c).Point,
    At Q (X b c a r s) (Y b c a r s) ∧ ∀ n : ℕ, 0 < n → n • Q ≠ 0

theorem family_result (h : Nice b c) (hn : ¬ IsOfFinAddOrder (base h.toGood)) :
    InfiniteAt b c (fa b c) (fr b c) (fs b c) :=
  ⟨h.family,_,h.identify,fun n hp he => infinite_family h.toGood hn
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hp,he⟩)⟩

namespace Generic
open scoped Classical


theorem family_has_infinite_order : InfiniteAt Generic.b Generic.c (fa Generic.b Generic.c)
    (fr Generic.b Generic.c) (fs Generic.b Generic.c) :=
  family_result good base_infinite

end Generic
#print axioms family_identity
#print axioms Nice.identify
#print axioms Generic.family_has_infinite_order
end Eis

/-!
# Scaling and the finite list of possible poles

The denominator criterion can be applied to the scaled abscissa without
assuming an isomorphism of the two Weierstrass groups.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K] {b c d : K}

theorem dbl_hom (hd : d ≠ 0) (b c x : K) :
    dbl (ac (d*b) (d*c)) (bc (d*b) (d*c)) (d^2*x) =
      d^2*dbl (ac b c) (bc b c) x := by
  have h1 : ac (d*b) (d*c) = d^2*ac b c := by unfold ac;ring
  have h2 : bc (d*b) (d*c) = d^2*bc b c := by unfold bc;ring
  have h3 : ((d^2*x)^2 - (d^2*bc b c)^2)^2 = d^8*(x^2-(bc b c)^2)^2 := by ring
  have h4 : 4*(d^2*x)*((d^2*x)^2+d^2*ac b c*(d^2*x)+(d^2*bc b c)^2) =
      d^6*(4*x*(x^2+ac b c*x+(bc b c)^2)) := by ring
  rw [h1,h2,dbl,dbl,h3,h4,div_mul_eq_div_div]
  field_simp

theorem x₂_hom (hd : d ≠ 0) (b c : K) : x₂ (d*b) (d*c) = d^2*x₂ b c := by
  rw [x₂,x₂,← mul_add,mul_pow,mul_pow,mul_pow]
  field_simp

theorem x₃_hom (hd : d ≠ 0) (b c : K) : x₃ (d*b) (d*c) = d^2*x₃ b c := by
  have ht : T (d*b) (d*c) = d^2*T b c := by unfold T;ring
  rw [x₃,x₃,ht,← mul_sub,mul_pow,mul_pow]
  field_simp

theorem x₄_hom (hd : d ≠ 0) (b c : K) : x₄ (d*b) (d*c) = d^2*x₄ b c := by
  have hl : L (d*b) (d*c) = d^4*L b c := by unfold L;ring
  have hm : M (d*b) (d*c) = d^3*M b c := by unfold M;ring
  rw [x₄,x₄,hl,hm]
  field_simp

variable [CharZero K] [DecidableEq K]

theorem scaled_double (hd : d ≠ 0) (Q : (E (d*b) (d*c)).Point) :
    absc ((2:ℕ) • Q)/d^2 = dbl (ac b c) (bc b c) (absc Q/d^2) := by
  rw [double_X]
  have hn := pow_ne_zero 2 hd
  have h := dbl_hom hd b c (absc Q/d^2)
  rw [mul_div_cancel₀ _ hn] at h
  rw [h,mul_div_cancel_left₀ _ hn]

variable {R : Type*} [CommRing R] {f : R →+* K} {ρ : R →+* ZMod 2}

def Cert (f : R →+* K) (ρ : R →+* ZMod 2) (b c : K) : Prop :=
  Pole f ρ (x₂ b c) ∨ Pole f ρ (x₃ b c) ∨ Pole f ρ (x₄ b c) ∨
    Pole f ρ (dbl (ac b c) (bc b c) (x₄ b c))

theorem use_cert {u v : R} (hf : Function.Injective f) (hd : d ≠ 0)
    (h : Good (d*f u) (d*f v)) (hc : Cert f ρ (f u) (f v)) :
    ¬ IsOfFinAddOrder (base h) := by
  let F (Q : (E (d*f u) (d*f v)).Point) := absc Q/d^2
  have hd2 := pow_ne_zero 2 hd
  have dup (Q) : F ((2:ℕ) • Q) = dbl (f (ac u v)) (f (bc u v)) (F Q) := by
    have ha : f (ac u v) = ac (f u) (f v) := by simp [ac,map_ofNat]
    have hb : f (bc u v) = bc (f u) (f v) := by simp [bc,map_ofNat]
    rw [ha,hb];exact scaled_double hd Q
  have h4 : F ((4:ℕ) • base h) = x₄ (f u) (f v) := by
    unfold F; rw [h.four_x,x₄_hom hd,mul_div_cancel_left₀ _ hd2]
  have ready : ∃ m : ℕ, Pole f ρ (F (m • base h)) := by
    rcases hc with hx|hx|hx|hx
    · refine ⟨2,?_⟩
      unfold F;rw [h.two_xy.x,x₂_hom hd,mul_div_cancel_left₀ _ hd2];exact hx
    · refine ⟨3,?_⟩
      unfold F;rw [h.three_xy.x,x₃_hom hd,mul_div_cancel_left₀ _ hd2];exact hx
    · exact ⟨4,by rw [h4];exact hx⟩
    · refine ⟨2*4,?_⟩
      rw [mul_smul,dup,h4]
      simpa [ac,bc,map_ofNat] using hx
  obtain ⟨m,hm⟩ := ready
  have hi := pole_criterion _ _ hf F dup hm
  intro hp
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hp
  exact hi (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [smul_comm,hz,smul_zero]⟩)

#print axioms dbl_hom
#print axioms use_cert
end Eis

/-!
# Three elementary 2-adic tests for integer representatives
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Eis.Parity
def f := Int.castRingHom ℚ
def ρ := Int.castRingHom (ZMod 2)

theorem inj : Function.Injective f := Int.cast_injective
theorem zero2 : (2 : ZMod 2) = 0 := by decide
theorem zero4 : (4 : ZMod 2) = 0 := by decide
theorem one3 : (3 : ZMod 2) = 1 := by decide

theorem after_double {A B u v : ℤ} (hB : ρ B = 1) (hu : ρ u = 0)
    (hv : ρ v = 1) (hn : f u ≠ 0) :
    Pole f ρ (dbl (f A) (f B) (f u / f v)) := by
  let L := u^2+A*u*v+B^2*v^2
  let U := (u^2-B^2*v^2)^2
  let V := 4*u*v*L
  have hL : ρ L = 1 := by
    simp only [L,map_add,map_mul,map_pow,hu,hv,hB];simp
  have hU : ρ U = 1 := by
    simp only [U,map_sub,map_mul,map_pow,hu,hv,hB];simp
  have hV : ρ V = 0 := by
    simp only [V,map_mul,hu];simp
  have hL0 := unit_ne inj hL
  have hv0 := unit_ne inj hv
  have hV0 : f V ≠ 0 := by
    simp only [V,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hv0) hL0
  refine ⟨U,V,hU,hV,hV0,?_⟩
  have he : (f u/f v)^2+f A*(f u/f v)+(f B)^2=f L/(f v)^2 := by
    simp only [L,map_add,map_mul,map_pow]
    field_simp
  unfold dbl
  rw [he]
  simp only [U,V,map_mul,map_pow,map_sub,map_ofNat]
  field_simp

variable {b c u v : ℤ}

theorem opposite (h : Good (f b) (f c)) (he : ρ b ≠ ρ c) :
    Cert f ρ (f b) (f c) := by
  have hp := opposite_pole h he
  rw [h.four_x] at hp
  exact Or.inr (Or.inr (Or.inl hp))

theorem sum_four (h : Good (f b) (f c)) (hb : ρ b = 1) (hc : ρ c = 1)
    (h4 : 4 ∣ b+c) : Cert f ρ (f b) (f c) := by
  obtain ⟨k,hk⟩ := h4
  have he : f b+f c = 4*f k := by rw [←map_add,hk,map_mul,map_ofNat]
  have hn : f k ≠ 0 := fun hz => h.plus (by rw [he,hz,mul_zero])
  left
  refine ⟨(b*c)^2,4*k^2,by rw [map_pow,map_mul,hb,hc,one_mul,one_pow],by rw [map_mul,map_ofNat,zero4,zero_mul],?_,?_⟩
  · rw [map_mul,map_ofNat,map_pow];exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · rw [x₂,he]
    simp only [map_pow,map_mul,map_ofNat]
    field_simp

theorem diff_eight (h : Good (f b) (f c)) (hb : ρ b = 1) (hc : ρ c = 1)
    (h8 : 8 ∣ b-c) : Cert f ρ (f b) (f c) := by
  obtain ⟨k,hk⟩ := h8
  have he : f b-f c = 8*f k := by rw [←map_sub,hk,map_mul,map_ofNat]
  have hn : f k ≠ 0 := fun hz => h.diff (by rw [he,hz,mul_zero])
  have ht : T (f b) (f c) = 32*(18*(f k)^2+f b*f c) := by
    rw [show T (f b) (f c) = 9*(f b-f c)^2+32*f b*f c by unfold T;ring,he]
    ring
  right;left
  refine ⟨b*c*(18*k^2+b*c)^2,4*k^4,?_,by rw [map_mul,map_ofNat,zero4,zero_mul],?_,?_⟩
  · simp only [map_add,map_mul,map_pow,hb,hc,map_ofNat,show (18:ZMod 2)=0 by decide];simp
  · rw [map_mul,map_ofNat,map_pow];exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · rw [x₃,ht,he]
    simp only [map_mul,map_pow,map_ofNat,map_add]
    field_simp
    ring

theorem lift_even (hb : ρ b = 1) (hc : ρ c = 1)
    (hu : ρ u = 0) (hv : ρ v = 1) (hn : f u ≠ 0)
    (hx : L (f b) (f c) / M (f b) (f c) = f u / f v) :
    Cert f ρ (f b) (f c) := by
  have hp : ρ (bc b c) = 1 := by rw [bc,map_mul,map_mul,map_ofNat,hb,hc,one3,one_mul,one_mul]
  have hw := after_double (A:=ac b c) (B:=bc b c) (u:=u^2) (v:=v^2)
    hp (by rw [map_pow,hu];norm_num) (by rw [map_pow,hv,one_pow]) (by rw [map_pow]; exact pow_ne_zero _ hn)
  right;right;right
  rw [x₄,hx,div_pow]
  simpa only [ac,bc,map_add,map_sub,map_mul,map_pow,map_ofNat] using hw

#print axioms after_double
#print axioms opposite
#print axioms sum_four
#print axioms diff_eight
#print axioms lift_even
end Eis.Parity

/-!
# The remaining odd-odd case, and coverage
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace Eis.Parity
variable {b c : ℤ}

theorem fourth_case (h : Nice (f b) (f c)) (hb : ρ b = 1) (hc : ρ c = 1)
    (u r : ℤ) (hu : Odd u) (hr : Odd r) (h₁ : b = u+2*r) (h₂ : c = u-2*r) :
    Cert f ρ (f b) (f c) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hr
  let q := 2*(i^2+i-j^2-j)
  let p := 2*(i^2+i+j^2+j)+1
  let U := q*(u^2+2*r^2)
  let V := u*p
  have hq : u^2-r^2 = 2*q := by unfold q;rw [hi,hj]; ring
  have hp : u^2+r^2 = 2*p := by unfold p;rw [hi,hj]; ring
  have he : ρ U = 0 := by unfold U q;rw [map_mul,map_mul,map_ofNat,zero2,zero_mul,zero_mul]
  have ho : ρ V = 1 := by
    unfold V p
    rw [hi]
    simp only [map_mul,map_add,map_one,map_ofNat,zero2,zero_mul,zero_add,one_mul]
  have hl : L b c = 256*U := by
    calc
      _ = 128*(u^2-r^2)*(u^2+2*r^2) := by rw [h₁,h₂];unfold L;ring
      _ = _ := by rw [hq];unfold U;ring
  have hm : M b c = 256*V := by
    calc
      _ = 128*u*(u^2+r^2) := by rw [h₁,h₂];unfold M;ring
      _ = _ := by rw [hp];unfold V;ring
  have hl' : L (f b) (f c) = 256*f U := by
    simpa only [L,map_add,map_mul,map_ofNat,map_pow] using congrArg f hl
  have hm' : M (f b) (f c) = 256*f V := by
    simpa only [M,map_add,map_mul,map_ofNat,map_pow] using congrArg f hm
  have hL : L (f b) (f c) ≠ 0 := mul_ne_zero (mul_ne_zero h.left3 h.right3) h.mid
  have hn : f U ≠ 0 := fun hz => hL (by rw [hl',hz,mul_zero])
  exact lift_even hb hc he ho hn (by rw [hl',hm',mul_div_mul_left _ _ (by norm_num : (256:ℚ) ≠ 0)])

theorem all_cases (h : Nice (f b) (f c)) (hn : ¬ (2 ∣ b ∧ 2 ∣ c)) :
    Cert f ρ (f b) (f c) := by
  by_cases he : ρ b = ρ c
  · have hb : ρ b = 1 := by
      have hh : ρ b ≠ 0 := by
        intro hz
        apply hn
        exact ⟨even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp hz),
               even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp (he.symm.trans hz))⟩
      exact (show ∀ x:ZMod 2, x ≠ 0 → x = 1 by decide +kernel) _ hh
    have hc : ρ c = 1 := he.symm.trans hb
    by_cases h4 : 4 ∣ b+c
    · exact sum_four h.toGood hb hc h4
    by_cases h8 : 8 ∣ b-c
    · exact diff_eight h.toGood hb hc h8
    have hb' : b % 2 = 1 := Int.odd_iff.mp (ZMod.intCast_eq_one_iff_odd.mp hb)
    have hc' : c % 2 = 1 := Int.odd_iff.mp (ZMod.intCast_eq_one_iff_odd.mp hc)
    refine fourth_case h hb hc ((b+c)/2) ((b-c)/4) ?_ ?_ ?_ ?_
    · rw [Int.odd_iff];omega
    · rw [Int.odd_iff];omega
    · omega
    · omega
  · exact opposite h.toGood he

#print axioms fourth_case
#print axioms all_cases
end Eis.Parity

/-!
# Specialization at every pair of distinct positive rational parameters
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Eis
open Parity

theorem scaled_positive {m n : ℤ} {d : ℚ}
    (hm : 0 < m) (hn : 0 < n) (hp : ¬ (2 ∣ m ∧ 2 ∣ n))
    (hd : d ≠ 0) (h : Nice (d*f m) (d*f n)) :
    ¬ IsOfFinAddOrder (base h.toGood) := by
  have h₁ : (0:ℚ) < f m := by change (0:ℚ) < (m : ℚ);exact_mod_cast hm
  have h₂ : (0:ℚ) < f n := by change (0:ℚ) < (n : ℚ);exact_mod_cast hn
  have h₃ : f m ≠ f n := fun e => h.diff (by rw [e,sub_self])
  exact use_cert inj hd h.toGood (all_cases (rational_nice h₁ h₂ h₃) hp)

theorem positive_presentation {b c : ℚ} (hb : 0 < b) (hc : 0 < c) :
    ∃ (m n : ℤ) (d : ℚ), 0 < m ∧ 0 < n ∧ ¬ (2 ∣ m ∧ 2 ∣ n) ∧
    d ≠ 0 ∧ b = d*f m ∧ c = d*f n := by
  let q := b/c
  have hp : 0 < q := div_pos hb hc
  have hm : 0 < q.num := Rat.num_pos.mpr hp
  have hn := q.den_pos
  have hq : (q.num : ℚ)/q.den = q := Rat.num_div_den q
  have hn' : (0:ℚ) < (q.den:ℚ) := by exact_mod_cast hn
  refine ⟨q.num,q.den,c/q.den,hm,by omega,?_,(div_pos hc hn').ne',?_,?_⟩
  · rintro ⟨h₁,h₂⟩
    have hd : 2 ∣ q.num.natAbs := by omega
    have he : 2 ∣ q.den := by omega
    have h3 := Nat.dvd_gcd hd he
    rw [q.reduced.gcd_eq_one] at h3
    omega
  · change b = c/q.den*(q.num:ℚ)
    calc
      _ = c*q := (mul_div_cancel₀ b hc.ne').symm
      _ = _ := (congrArg (c*·) hq.symm).trans (by ring)
  · change c = c/q.den*((q.den:ℤ):ℚ)
    rw [Int.cast_natCast,div_mul_cancel₀ _ hn'.ne']

theorem rational_base {b c : ℚ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) :
    ¬ IsOfFinAddOrder (base (rational_nice hb hc hne).toGood) := by
  obtain ⟨m,n,d,hm,hn,hp,hd,h₁,h₂⟩ := positive_presentation hb hc
  subst b c
  exact scaled_positive hm hn hp hd (rational_nice hb hc hne)

theorem rational_family {b c : ℚ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) :
    InfiniteAt b c (fa b c) (fr b c) (fs b c) :=
  family_result (rational_nice hb hc hne) (rational_base hb hc hne)

theorem rational_no_multiple {b c : ℚ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (n : ℕ) (hn : 0 < n) : n • (-((3:ℕ) • base (rational_nice hb hc hne).toGood)) ≠ 0 :=
  fun he => infinite_family _ (rational_base hb hc hne)
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,he⟩)

#print axioms positive_presentation
#print axioms rational_base
#print axioms rational_family
#print axioms rational_no_multiple
end Eis

/-!
# A point of exact order four and the sign changes of the two roots
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace Eis
open WeierstrassCurve Affine
variable {K : Type*} [Field K] [CharZero K] {b c : K}

theorem Good.oz (h : Good b c) : (E b c).Nonsingular 0 0 := by
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h.smooth,equation]
  simp

theorem Good.oq (h : Good b c) : (E b c).Nonsingular (-3*b*c) (6*b*c*(b-c)) := by
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h.smooth,equation]
  unfold ac bc
  ring

def Z (h : Good b c) : (E b c).Point := .some _ _ h.oz
def Q (h : Good b c) : (E b c).Point := .some _ _ h.oq

theorem Good.Z_xy (h : Good b c) : At (Z h) 0 0 := ⟨_,rfl⟩
theorem Good.Q_xy (h : Good b c) : At (Q h) (-3*b*c) (6*b*c*(b-c)) := ⟨_,rfl⟩

variable [DecidableEq K]
theorem Good.double_Z (h : Good b c) : (2:ℕ) • Z h = 0 := by
  have hn : (0:K) = (E b c).negY 0 0 := by simp [negY,E,cubic]
  rw [two_nsmul,Z,Point.add_of_Y_eq rfl hn]

theorem Good.double_Q (h : Good b c) : (2:ℕ) • Q h = Z h := by
  have hb := h.left
  have hc := h.right
  have hd := h.diff
  refine At.eq ?_ h.Z_xy
  refine h.Q_xy.tangent (l := -2*(b-c)) ?_ ?_ ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc) hd
  · unfold ac bc;field_simp;ring
  · unfold ac;ring
  · ring

theorem Good.four_Q (h : Good b c) : (4:ℕ) • Q h = 0 := by
  rw [show (4:ℕ)=2*2 by rfl,mul_smul,h.double_Q,h.double_Z]

theorem Good.Q_order (h : Good b c) : addOrderOf (Q h) = 4 := by
  have hd : addOrderOf (Q h) ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h.four_Q
  have hn : ¬ addOrderOf (Q h) ∣ 2 := by
    intro he
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp he
    rw [h.double_Q] at hz
    change Point.some _ _ _ = Point.zero at hz
    contradiction
  have le := Nat.le_of_dvd (by decide : (0:ℕ)<4) hd
  interval_cases addOrderOf (Q h) <;> simp at hd hn ⊢

omit [DecidableEq K] [CharZero K] in
theorem Nice.separate (h : Nice b c) : x₂ b c - -3*b*c =
    b*c*(b+3*c)*(3*b+c)/(b+c)^2 := by
  have hp := h.plus
  unfold x₂
  field_simp
  ring

omit [DecidableEq K] [CharZero K] in
theorem Nice.separate_ne (h : Nice b c) : x₂ b c ≠ -3*b*c := by
  rw [←sub_ne_zero,h.separate]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.left h.right) h.left3) h.right3)
    (pow_ne_zero _ h.plus)

#print axioms Good.double_Q
#print axioms Good.four_Q
#print axioms Good.Q_order
end Eis

/-!
# Coordinates for the three other sign choices
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Eis
open WeierstrassCurve Affine
variable {K : Type*} [Field K] {b c : K}

def xPM (b c : K) := -3*b*c*(b+3*c)^2/(3*b+c)^2
def yPM (b c : K) := -6*b*c*(b-c)*(b+3*c)*(3*b^2+2*b*c+3*c^2)/(3*b+c)^3
def xMP (b c : K) := -3*b*c*(3*b+c)^2/(b+3*c)^2
def yMP (b c : K) := 6*b*c*(b-c)*(3*b+c)*(3*b^2+2*b*c+3*c^2)/(b+3*c)^3
def xMM (b c : K) := 9*b*c*(b-c)^4/(T b c)^2
def yMM (b c : K) := -18*b*c*(b-c)^2*(b+c)*W b c/(T b c)^3

theorem Nice.mapPM (h : Nice b c) :
    X b c (fa b c) (fr b c) (-fs b c) = xPM b c ∧
    Y b c (fa b c) (fr b c) (-fs b c) = yPM b c := by
  have h2 : b*3+c ≠ 0 := by rw [mul_comm];exact h.right3
  have h2' := h.right3
  have h3 := h.diff
  have h4 := h.extra
  have hx : X b c (fa b c) (fr b c) (-fs b c) = xPM b c := by
    rw [X,h.v_plus,h.w_minus,vPlus,wMinus,xPM];field_simp
  refine ⟨hx,?_⟩
  rw [Y,hx,h.v_plus,vPlus,xPM,yPM]
  field_simp;unfold T;ring

theorem Nice.mapMP (h : Nice b c) :
    X b c (fa b c) (-fr b c) (fs b c) = xMP b c ∧
    Y b c (fa b c) (-fr b c) (fs b c) = yMP b c := by
  have h1 := h.left3
  have h3 := h.diff
  have h4 := h.extra
  have hx : X b c (fa b c) (-fr b c) (fs b c) = xMP b c := by
    rw [X,h.v_minus,h.w_plus,vMinus,wPlus,xMP];field_simp
  refine ⟨hx,?_⟩
  rw [Y,hx,h.v_minus,vMinus,xMP,yMP]
  field_simp;unfold T;ring

theorem Nice.mapMM (h : Nice b c) :
    X b c (fa b c) (-fr b c) (-fs b c) = xMM b c ∧
    Y b c (fa b c) (-fr b c) (-fs b c) = yMM b c := by
  have h1 := h.left3
  have h2 : b*3+c ≠ 0 := by rw [mul_comm];exact h.right3
  have h2' := h.right3
  have h4 := h.extra
  have hx : X b c (fa b c) (-fr b c) (-fs b c) = xMM b c := by
    rw [X,h.v_minus,h.w_minus,vMinus,wMinus,xMM];field_simp;ring
  refine ⟨hx,?_⟩
  rw [Y,hx,h.v_minus,vMinus,xMM,yMM]
  field_simp;unfold T W;ring

variable [CharZero K] [DecidableEq K]

theorem Nice.xyPM (h : Nice b c) :
    At ((2:ℕ) • base h.toGood + Q h.toGood) (xPM b c) (yPM b c) := by
  have hb := h.left
  have hc := h.right
  have h1 : b+c*3 ≠ 0 := by rw [mul_comm c];exact h.left3
  have h2 : b*3+c ≠ 0 := by rw [mul_comm];exact h.right3
  have h2' := h.right3
  have hp := h.plus
  refine h.toGood.two_xy.chord h.toGood.Q_xy h.separate_ne
    (l := -2*(3*b^3+2*b^2*c-c^3)/((b+c)*(3*b+c))) ?_ ?_ ?_
  · rw [h.separate];unfold y₂;field_simp;ring
  · unfold ac x₂ xPM;field_simp;ring
  · unfold x₂ y₂ xPM yPM;field_simp;ring

theorem Nice.xyMP (h : Nice b c) :
    At ((2:ℕ) • base h.toGood + -Q h.toGood) (xMP b c) (yMP b c) := by
  have hb := h.left
  have hc := h.right
  have h1 : b+c*3 ≠ 0 := by rw [mul_comm c];exact h.left3
  have h2 : b*3+c ≠ 0 := by rw [mul_comm];exact h.right3
  have h2' := h.right3
  have hp := h.plus
  refine h.toGood.two_xy.chord h.toGood.Q_xy.neg h.separate_ne
    (l := 2*(b^3-2*b*c^2-3*c^3)/((b+c)*(b+3*c))) ?_ ?_ ?_
  · rw [h.separate];unfold y₂;field_simp;ring
  · unfold ac x₂ xMP;field_simp;ring
  · unfold x₂ y₂ xMP yMP;field_simp;ring

theorem add_Z (h : Good b c) {D : (E b c).Point} {x y : K}
    (hp : At D x y) (hn : x ≠ 0) :
    At (D + Z h) ((bc b c)^2/x) (-((bc b c)^2*y/x^2)) := by
  refine hp.chord h.Z_xy hn (l:=y/x) (by simp) ?_ ?_
  · field_simp;rw [hp.on];ring
  · field_simp;ring

theorem Nice.xyMM (h : Nice b c) :
    At (-((3:ℕ) • base h.toGood) + Z h.toGood) (xMM b c) (yMM b c) := by
  have hb := h.left
  have hc := h.right
  have hd := h.diff
  have ht := h.extra
  have hn : x₃ b c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hb hc)
    (pow_ne_zero 2 ht)) (pow_ne_zero 4 hd)
  have hz := add_Z h.toGood h.toGood.family_xy hn
  have hx : (bc b c)^2/x₃ b c = xMM b c := by unfold bc x₃ xMM;field_simp;ring
  have hy : -((bc b c)^2*y₃ b c/(x₃ b c)^2) = yMM b c := by
    unfold bc x₃ y₃ yMM;field_simp;ring
  rwa [hx,hy] at hz

#print axioms Nice.mapPM
#print axioms Nice.mapMP
#print axioms Nice.mapMM
#print axioms Nice.xyPM
#print axioms Nice.xyMP
#print axioms Nice.xyMM
end Eis

/-!
# All square-root choices give infinite order for this origin
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace Eis
variable {H : Type*} [AddCommGroup H]

theorem infinite_plus {p q : H} (hp : ¬ IsOfFinAddOrder p)
    {k : ℕ} (hk : 0 < k) (hq : k • q = 0) :
    ∀ n : ℕ, 0 < n → n • (p+q) ≠ 0 := by
  intro n hn he
  have hz := congrArg (fun t : H => k • t) he
  simp only [smul_add,smul_zero] at hz
  rw [smul_comm k n q,hq,smul_zero,add_zero] at hz
  exact hp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k*n,Nat.mul_pos hk hn,by rw [mul_smul,hz]⟩)

theorem infinite_double {p : H} (hp : ¬ IsOfFinAddOrder p) :
    ¬ IsOfFinAddOrder ((2:ℕ) • p) := by
  intro he
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp he
  exact hp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n*2,by omega,by rw [mul_smul,hz]⟩)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {b c : K}

theorem all_roots (h : Nice b c) (hn : ¬ IsOfFinAddOrder (base h.toGood))
    {r s : K} (hf : Quad b c (fa b c) r s) :
    InfiniteAt b c (fa b c) r s := by
  have hr := sq_eq_sq_iff_eq_or_eq_neg.mp (hf.1.trans h.family.1.symm)
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (hf.2.trans h.family.2.symm)
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · exact family_result h hn
  · refine ⟨hf,_,?_,infinite_plus (infinite_double hn) (by decide : (0:ℕ)<4) h.toGood.four_Q⟩
    rw [h.mapPM.1,h.mapPM.2];exact h.xyPM
  · have hz : (4:ℕ) • (-Q h.toGood) = 0 := by rw [smul_neg,h.toGood.four_Q,neg_zero]
    refine ⟨hf,_,?_,infinite_plus (infinite_double hn) (by decide : (0:ℕ)<4) hz⟩
    rw [h.mapMP.1,h.mapMP.2];exact h.xyMP
  · refine ⟨hf,_,?_,infinite_plus (infinite_family h.toGood hn)
      (by decide : (0:ℕ)<2) h.toGood.double_Z⟩
    rw [h.mapMM.1,h.mapMM.2];exact h.xyMM

theorem rational_all_roots {u v r s : ℚ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (hf : Quad u v (fa u v) r s) :
    InfiniteAt u v (fa u v) r s :=
  all_roots (rational_nice hu hv hne) (rational_base hu hv hne) hf

namespace Generic
open scoped Classical
theorem generic_all_roots {r s : Generic.K}
    (hf : Quad Generic.b Generic.c (fa Generic.b Generic.c) r s) :
    InfiniteAt Generic.b Generic.c (fa Generic.b Generic.c) r s :=
  all_roots good base_infinite hf
end Generic

#print axioms all_roots
#print axioms rational_all_roots
#print axioms Generic.generic_all_roots
end Eis

/-!
# Independence from the square roots and from any choice of a = 0 as origin
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Eis
open WeierstrassCurve Affine

variable {H : Type*} [AddCommGroup H]

def Far (p f : H) : Prop := (4:ℕ) • f = -((12:ℕ) • p) ∨ (4:ℕ) • f = (8:ℕ) • p
def Near (p z : H) : Prop := (4:ℕ) • z = -((4:ℕ) • p) ∨
    (4:ℕ) • z = 0 ∨ (4:ℕ) • z = (4:ℕ) • p

theorem relative_no_multiple {p f z : H} (hp : ¬ IsOfFinAddOrder p)
    (hf : Far p f) (hz : Near p z) (n : ℕ) (hn : 0 < n) : n • (f-z) ≠ 0 := by
  intro he
  have hx : n • ((4:ℕ) • f) = n • ((4:ℕ) • z) := by
    rw [smul_sub,sub_eq_zero] at he
    rw [smul_comm n 4,smul_comm n 4,he]
  have inj := injective_nsmul_iff_not_isOfFinAddOrder.mpr hp
  have zero (m : ℕ) (hm : 0 < m) : m • p ≠ 0 :=
    fun e => hp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,e⟩)
  rcases hf with hf|hf <;> rcases hz with hz|hz|hz <;> rw [hf,hz] at hx
  · rw [smul_neg,smul_neg,neg_inj,←mul_smul,←mul_smul] at hx
    have := inj hx;omega
  · rw [smul_zero,smul_neg,neg_eq_zero,←mul_smul] at hx
    exact zero _ (by omega) hx
  · rw [smul_neg,neg_eq_iff_add_eq_zero,←mul_smul,←mul_smul,←add_smul] at hx
    exact zero _ (by omega) hx
  · rw [smul_neg,eq_neg_iff_add_eq_zero,←mul_smul,←mul_smul,←add_smul] at hx
    exact zero _ (by omega) hx
  · rw [smul_zero,←mul_smul] at hx
    exact zero _ (by omega) hx
  · rw [←mul_smul,←mul_smul] at hx
    have := inj hx;omega

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {b c : K}

theorem family_far (h : Nice b c) {r s : K} (hf : Quad b c (fa b c) r s) :
    ∃ F : (E b c).Point, At F (X b c (fa b c) r s) (Y b c (fa b c) r s) ∧
      Far (base h.toGood) F := by
  have hr := sq_eq_sq_iff_eq_or_eq_neg.mp (hf.1.trans h.family.1.symm)
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (hf.2.trans h.family.2.symm)
  rcases hr with hr|hr <;> rcases hs with hs|hs <;> subst r s
  · exact ⟨_,h.identify,Or.inl (by rw [smul_neg,←mul_smul];rfl)⟩
  · rw [h.mapPM.1,h.mapPM.2]
    exact ⟨_,h.xyPM,Or.inr (by rw [smul_add,h.toGood.four_Q,add_zero,←mul_smul];rfl)⟩
  · rw [h.mapMP.1,h.mapMP.2]
    exact ⟨_,h.xyMP,Or.inr (by rw [smul_add,smul_neg,h.toGood.four_Q,neg_zero,add_zero,←mul_smul];rfl)⟩
  · rw [h.mapMM.1,h.mapMM.2]
    have hz : (4:ℕ) • Z h.toGood = 0 := by
      rw [show (4:ℕ)=2*2 by rfl,mul_smul,h.toGood.double_Z,smul_zero]
    exact ⟨_,h.xyMM,Or.inl (by rw [smul_add,smul_neg,hz,add_zero,←mul_smul];rfl)⟩

theorem zero_near (h : Good b c) {r s : K} (hz : Quad b c 0 r s) :
    ∃ D : (E b c).Point, At D (X b c 0 r s) (Y b c 0 r s) ∧ Near (base h) D := by
  have hr := sq_eq_sq_iff_eq_or_eq_neg.mp (show r^2=b^2 by simpa using hz.1)
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2=c^2 by simpa using hz.2)
  rcases hr with hr|hr <;> rcases hs with hs|hs <;> subst r s
  · have hb := h.left
    have hc := h.right
    have hp := add_Z h h.base_xy.neg (mul_ne_zero hb hc)
    have hx : X b c 0 b c = (bc b c)^2/(b*c) := by unfold X lin bc;field_simp;ring
    have hy : Y b c 0 b c = -((bc b c)^2* -(2*b*c*(b+c))/(b*c)^2) := by
      unfold Y X lin bc;field_simp;ring
    have ht : (4:ℕ) • Z h = 0 := by
      rw [show (4:ℕ)=2*2 by rfl,mul_smul,h.double_Z,smul_zero]
    rw [hx,hy]
    exact ⟨_,hp,Or.inl (by rw [smul_add,smul_neg,ht,add_zero])⟩
  · rw [show X b c 0 b (-c) = -3*b*c by unfold X lin;ring,
        show Y b c 0 b (-c) = -(6*b*c*(b-c)) by unfold Y X lin;ring]
    exact ⟨_,h.Q_xy.neg,Or.inr (Or.inl (by rw [smul_neg,h.four_Q,neg_zero]))⟩
  · rw [show X b c 0 (-b) c = -3*b*c by unfold X lin;ring,
        show Y b c 0 (-b) c = 6*b*c*(b-c) by unfold Y X lin;ring]
    exact ⟨_,h.Q_xy,Or.inr (Or.inl h.four_Q)⟩
  · rw [show X b c 0 (-b) (-c) = b*c by unfold X lin;ring,
        show Y b c 0 (-b) (-c) = -(2*b*c*(b+c)) by unfold Y X lin;ring]
    exact ⟨_,h.base_xy.neg,Or.inl (smul_neg _ _)⟩

def Relative (b c r s a t u : K) : Prop :=
  ∃ F D : (E b c).Point,
    At F (X b c (fa b c) r s) (Y b c (fa b c) r s) ∧
    At D (X b c a t u) (Y b c a t u) ∧
    ∀ n : ℕ, 0 < n → n • (F-D) ≠ 0

theorem at_zero_origin (h : Nice b c) (hn : ¬ IsOfFinAddOrder (base h.toGood))
    {r s t u : K} (hf : Quad b c (fa b c) r s) (hz : Quad b c 0 t u) :
    Relative b c r s 0 t u := by
  obtain ⟨F,hF,hf'⟩ := family_far h hf
  obtain ⟨D,hD,hz'⟩ := zero_near h.toGood hz
  exact ⟨F,D,hF,hD,relative_no_multiple hn hf' hz'⟩

#print axioms relative_no_multiple
#print axioms family_far
#print axioms zero_near
#print axioms at_zero_origin
end Eis

/-!
# Any point above a = −(b+c) can also be chosen as origin
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Eis
open WeierstrassCurve Affine
variable {K : Type*} [Field K] {b c r s : K}

theorem same_absc {P R : (E b c).Point} (h : absc P = absc R)
    (hn : absc R ≠ 0) : P = R ∨ P = -R := by
  cases P with
  | zero => exact (hn h.symm).elim
  | some x y hp =>
    cases R with
    | zero => exact (hn rfl).elim
    | some u v hr =>
      change x = u at h;subst u
      have hv := sq_eq_sq_iff_eq_or_eq_neg.mp
        ((equation.mp hp.1).trans (equation.mp hr.1).symm)
      have ht : At (.some _ _ hr) x v := ⟨hr,rfl⟩
      have hs : At (.some _ _ hp) x y := ⟨hp,rfl⟩
      rcases hv with hv|hv
      · left;subst y;exact hs.eq ht
      · right;subst y;exact hs.eq ht.neg

variable [CharZero K] [DecidableEq K]

theorem Good.twice_plus_Z (h : Good b c) :
    absc ((2:ℕ) • base h + Z h) = 9*(b+c)^2/4 := by
  have hb := h.left
  have hc := h.right
  have hs := h.plus
  have h2 : x₂ b c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))
      (pow_ne_zero 2 hc)) (pow_ne_zero 2 hs)
  rw [(add_Z h h.two_xy h2).x,bc,x₂]
  field_simp;norm_num

theorem near_via_double (h : Good b c) {D : (E b c).Point}
    (hd : absc ((2:ℕ) • D) = 9*(b+c)^2/4) : Near (base h) D := by
  have hx : absc ((2:ℕ) • D) = absc ((2:ℕ) • base h + Z h) :=
    hd.trans h.twice_plus_Z.symm
  have hn : absc ((2:ℕ) • base h + Z h) ≠ 0 := by
    rw [h.twice_plus_Z]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.plus)) (by norm_num)
  have he : (2:ℕ) • ((2:ℕ) • base h + Z h) = (4:ℕ) • base h := by
    rw [smul_add,h.double_Z,add_zero,←mul_smul];rfl
  have hm : (4:ℕ) • D = (2:ℕ) • ((2:ℕ) • D) := by rw [←mul_smul];rfl
  rcases same_absc hx hn with h₁|h₁
  · exact Or.inr (Or.inr (by rw [hm,h₁,he]))
  · exact Or.inl (by rw [hm,h₁,smul_neg,he])

theorem minus_near (h : Good b c) (hz : Quad b c (-(b+c)) r s) :
    ∃ D : (E b c).Point, At D (X b c (-(b+c)) r s) (Y b c (-(b+c)) r s) ∧
      Near (base h) D := by
  have hr : r^2 = b^2+b*c+c^2 := by rw [hz.1];ring
  have hs : s^2 = b^2+b*c+c^2 := by rw [hz.2];ring
  have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hr.symm)
  have hpt := (equation_iff_nonsingular_of_Δ_ne_zero h.smooth).mp (forward hz)
  refine ⟨.some _ _ hpt,⟨hpt,rfl⟩,?_⟩
  rcases he with he|he <;> subst s
  · apply near_via_double h
    have ht : b+c-r ≠ 0 := by
      intro e
      have hc : b*c = 0 := by rw [←sub_eq_zero.mp e] at hr;linear_combination hr
      exact mul_ne_zero h.left h.right hc
    have hr0 : r ≠ 0 := fun e => h.norm (by rw [←hr,e];ring)
    have hy : Y b c (-(b+c)) r r = 12*r*(b+c-r)^2 := by
      unfold Y X lin;linear_combination (4*b+8*c-4*r)*hr
    have hn : Y b c (-(b+c)) r r ≠ 0 := hy.symm ▸
      mul_ne_zero (mul_ne_zero (by norm_num) hr0) (pow_ne_zero _ ht)
    have hx : (X b c (-(b+c)) r r)^2-(bc b c)^2 =
        -3*(b+c)*Y b c (-(b+c)) r r := by
      unfold Y X lin bc
      linear_combination (8*b^2+20*b*c+20*c^2+16*r^2+r*(-24*b-24*c))*hr
    rw [double_X,absc,dbl,mul_assoc (4:K),←equation.mp hpt.1,hx]
    field_simp;ring
  · have hy : Y b c (-(b+c)) r (-r) = 0 := by
      unfold Y X lin;linear_combination (4*b+8*c-8*r)*hr
    have hv : Y b c (-(b+c)) r (-r) =
        (E b c).negY (X b c (-(b+c)) r (-r)) (Y b c (-(b+c)) r (-r)) := by
      rw [hy];simp [negY,E,cubic]
    refine Or.inr (Or.inl ?_)
    rw [show (4:ℕ)=2*2 by rfl,mul_smul,two_nsmul (Point.some _ _ _),Point.add_of_Y_eq rfl hv]
    rfl

theorem at_negative_origin (h : Nice b c) (hn : ¬ IsOfFinAddOrder (base h.toGood))
    {t u : K} (hf : Quad b c (fa b c) r s) (hz : Quad b c (-(b+c)) t u) :
    Relative b c r s (-(b+c)) t u := by
  obtain ⟨F,hF,hf'⟩ := family_far h hf
  obtain ⟨D,hD,hz'⟩ := minus_near h.toGood hz
  exact ⟨F,D,hF,hD,relative_no_multiple hn hf' hz'⟩

#print axioms minus_near
#print axioms at_negative_origin
end Eis

/-!
# Rational-point inverse, including exceptional abscissae
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Eis
open WeierstrassCurve Affine
variable {K : Type*} [Field K] [CharZero K]
variable {a a' b c r r' s s' x y v w : K}

theorem one_denominator (h : Good b c) (x : K) :
    x+3*b^2 ≠ 0 ∨ x+3*c^2 ≠ 0 := by
  by_cases hn : x+3*b^2 = 0
  · right;intro hm
    exact mul_ne_zero (by norm_num : (3:K) ≠ 0) (mul_ne_zero h.diff h.plus)
      (by linear_combination hn-hm)
  · exact Or.inl hn

omit [CharZero K] in
theorem Y_left (b c a r s : K) :
    lin b a r * (X b c a r s+3*c^2) = Y b c a r s + (b-c)*X b c a r s :=
  (sub_add_cancel _ _).symm

omit [CharZero K] in
theorem Y_alt (h : Quad b c a r s) :
    lin c a s * (X b c a r s+3*b^2) = Y b c a r s - (b-c)*X b c a r s :=
  by rw [Y_right h,add_sub_cancel_right]

theorem affine_injective (h : Good b c)
    (hq : Quad b c a r s) (hq' : Quad b c a' r' s')
    (hx : X b c a r s = X b c a' r' s') (hy : Y b c a r s = Y b c a' r' s') :
    a = a' ∧ r = r' ∧ s = s' := by
  have hv := (form_of_quad hq.1).nonzero h.left
  have hw := (form_of_quad hq.2).nonzero h.right
  have he : lin b a r = lin b a' r' ∧ lin c a s = lin c a' s' := by
    rcases one_denominator h (X b c a' r' s') with h1|h2
    · have eq := Y_alt hq
      rw [hx,hy,←Y_alt hq'] at eq
      have hw' := mul_right_cancel₀ h1 eq
      change lin b a r * lin c a s = lin b a' r' * lin c a' s' at hx
      rw [←hw'] at hx
      exact ⟨mul_right_cancel₀ hw hx,hw'⟩
    · have eq := Y_left b c a r s
      rw [hx,hy,←Y_left] at eq
      have hv' := mul_right_cancel₀ h2 eq
      change lin b a r * lin c a s = lin b a' r' * lin c a' s' at hx
      rw [←hv'] at hx
      exact ⟨hv',mul_left_cancel₀ hv hx⟩
  have ha : a = a' := by
    have a1 := (pullA_eq hv).mp (form_of_quad hq.1)
    have a2 := (pullA_eq ((form_of_quad hq'.1).nonzero h.left)).mp (form_of_quad hq'.1)
    rw [he.1,a2] at a1
    exact a1.symm
  subst a'
  obtain ⟨e1,e2⟩ := he
  unfold lin at e1 e2
  exact ⟨rfl,by linear_combination e1/2,by linear_combination e2/2⟩

def IsAffineImage (b c x y : K) : Prop :=
  ∃ a r s, Quad b c a r s ∧ X b c a r s = x ∧ Y b c a r s = y

theorem recover (hp : v*w = x) (hx : x ≠ 0)
    (hv : v*(x+3*c^2) = y+(b-c)*x) (hw : w*(x+3*b^2) = y-(b-c)*x) :
    IsAffineImage b c x y := by
  have hn : v ≠ 0 := fun hz => hx (by rw [←hp,hz,zero_mul])
  have hf : Form b (pullA b v) v := (pullA_eq hn).mpr rfl
  have hg : Form c (pullA b v) w := recover_form hf hn (by rw [hp,hv,hw];ring)
  refine ⟨_,_,_,⟨pullR_eq hf,pullR_eq hg⟩,?_,?_⟩
  · rw [X,pull_lin,pull_lin,hp]
  · unfold Y X;rw [pull_lin,pull_lin,hp,hv,add_sub_cancel_right]

theorem recover_V (he : (E b c).Equation x y) (hx : x ≠ 0)
    (h2 : x+3*c^2 ≠ 0) (hy : y+(b-c)*x ≠ 0) :
    IsAffineImage b c x y := by
  let v := pullV b c x y
  have hn : v ≠ 0 := div_ne_zero hy h2
  have hv : v*(x+3*c^2) = y+(b-c)*x := div_mul_cancel₀ _ h2
  refine recover (v:=v) (w:=x/v) (mul_div_cancel₀ x hn) hx hv ?_
  apply mul_left_cancel₀ hy
  rw [cubic_product.mp he,←hv]
  field_simp

theorem recover_W (he : (E b c).Equation x y) (hx : x ≠ 0)
    (h1 : x+3*b^2 ≠ 0) (hy : y-(b-c)*x ≠ 0) :
    IsAffineImage b c x y := by
  let w := pullW b c x y
  have hn : w ≠ 0 := div_ne_zero hy h1
  have hw : w*(x+3*b^2) = y-(b-c)*x := div_mul_cancel₀ _ h1
  refine recover (v:=x/w) (w:=w) (div_mul_cancel₀ x hn) hx ?_ hw
  apply mul_right_cancel₀ hy
  rw [cubic_product.mp he,←hw]
  field_simp

theorem image_cases (h : Good b c) (he : (E b c).Equation x y) :
    IsAffineImage b c x y ∨
    (x = 0 ∧ y = 0) ∨
    (x = -3*b^2 ∧ y = -(b-c)*x) ∨
    (x = -3*c^2 ∧ y = (b-c)*x) := by
  by_cases hx : x = 0
  · right;left;exact ⟨hx,sq_eq_zero_iff.mp (by rw [equation.mp he,hx,zero_mul])⟩
  have hp := cubic_product.mp he
  rcases one_denominator h x with h1|h2
  · by_cases hy : y-(b-c)*x = 0
    · rw [hy,mul_zero] at hp
      have hh := (mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero hx h1)
      right;right;right;exact ⟨by linear_combination hh,sub_eq_zero.mp hy⟩
    exact Or.inl (recover_W he hx h1 hy)
  · by_cases hy : y+(b-c)*x = 0
    · rw [hy,zero_mul] at hp
      have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_right h2)).resolve_left hx
      right;right;left;exact ⟨by linear_combination hh,by linear_combination hy⟩
    exact Or.inl (recover_V he hx h2 hy)

#print axioms affine_injective
#print axioms image_cases
end Eis

/-!
# The normalized projective curve and its rational point group
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2200000
namespace Eis
open WeierstrassCurve Affine

variable {K : Type*} [Field K] {b c : K}

/-- Normalized projective points: the finite chart z=1 and the
four sign choices at z=0, a=1. -/
inductive C (h : Good b c) where
  | affine (a r s : K) (proof : Quad b c a r s)
  | pp
  | pm
  | mp
  | mm

variable [CharZero K]

theorem Good.reg_pm (h : Good b c) :
    (E b c).Nonsingular (-3*c^2) ((b-c)*(-3*c^2)) := by
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h.smooth,cubic_product];ring

theorem Good.reg_mp (h : Good b c) :
    (E b c).Nonsingular (-3*b^2) (-(b-c)*(-3*b^2)) := by
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h.smooth,cubic_product];ring

theorem Good.reg_aff (h : Good b c) {a r s : K} (q : Quad b c a r s) :
    (E b c).Nonsingular (X b c a r s) (Y b c a r s) :=
  (equation_iff_nonsingular_of_Δ_ne_zero h.smooth).mp (forward q)

variable {h : Good b c}

def model : C h → (E b c).Point
  | .affine _ _ _ q => .some _ _ (h.reg_aff q)
  | .pp => .zero
  | .pm => .some _ _ h.reg_pm
  | .mp => .some _ _ h.reg_mp
  | .mm => .some _ _ h.oz

theorem model_surjective (h : Good b c) : Function.Surjective (model (h:=h)) := by
  intro P
  cases P with
  | zero => exact ⟨.pp,rfl⟩
  | some x y hp =>
    rcases image_cases h hp.1 with ⟨a,r,s,hq,hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
    · subst x y;exact ⟨.affine a r s hq,rfl⟩
    · subst x y;exact ⟨.mm,rfl⟩
    · subst x y;exact ⟨.mp,rfl⟩
    · subst x y;exact ⟨.pm,rfl⟩

theorem Good.distinct3 (h : Good b c) : -3*b^2 ≠ -3*c^2 := by
  intro he
  exact mul_ne_zero (by norm_num : (3:K) ≠ 0) (mul_ne_zero h.diff h.plus)
    (by linear_combination -he)

theorem no_pm (h : Good b c) {a r s : K} (q : Quad b c a r s) :
    ¬(X b c a r s = -3*c^2 ∧ Y b c a r s = (b-c)*(-3*c^2)) := by
  rintro ⟨hx,hy⟩
  have he := Y_alt q
  rw [hx,hy,sub_self] at he
  have hn : -3*c^2+3*b^2 ≠ 0 := fun hh => h.distinct3 (by linear_combination -hh)
  exact mul_ne_zero ((form_of_quad q.2).nonzero h.right) hn he

theorem no_mp (h : Good b c) {a r s : K} (q : Quad b c a r s) :
    ¬(X b c a r s = -3*b^2 ∧ Y b c a r s = -(b-c)*(-3*b^2)) := by
  rintro ⟨hx,hy⟩
  have he := Y_left b c a r s
  rw [hx,hy,neg_mul (b-c),neg_add_cancel] at he
  have hn : -3*b^2+3*c^2 ≠ 0 := fun hh => h.distinct3 (by linear_combination hh)
  exact mul_ne_zero ((form_of_quad q.1).nonzero h.left) hn he

theorem model_injective (h : Good b c) : Function.Injective (model (h:=h)) := by
  have h1 : -3*b^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h.left)
  have h2 : -3*c^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h.right)
  intro p q e
  cases p <;> cases q <;> simp only [model,Point.some.injEq] at e
  all_goals try contradiction
  all_goals try rfl
  all_goals try exact (no_pm h ‹_› e).elim
  all_goals try exact (no_mp h ‹_› e).elim
  all_goals try exact (no_pm h ‹_› ⟨e.1.symm,e.2.symm⟩).elim
  all_goals try exact (no_mp h ‹_› ⟨e.1.symm,e.2.symm⟩).elim
  all_goals try exact (X_nonzero h.left h.right ‹_› e.1).elim
  all_goals try exact (X_nonzero h.left h.right ‹_› e.1.symm).elim
  all_goals try exact (h.distinct3 e.1).elim
  all_goals try exact (h.distinct3 e.1.symm).elim
  all_goals try exact (h1 e.1).elim
  all_goals try exact (h2 e.1).elim
  all_goals try exact (h1 e.1.symm).elim
  all_goals try exact (h2 e.1.symm).elim
  case affine.affine a r s hq a' r' s' hq' =>
    obtain ⟨ha,hr,hs⟩ := affine_injective h hq hq' e.1 e.2
    subst a' r' s';rfl

noncomputable def modelEquiv (h : Good b c) : C h ≃ (E b c).Point :=
  Equiv.ofBijective model ⟨model_injective h,model_surjective h⟩

variable [DecidableEq K]

noncomputable instance pointGroup (h : Good b c) : AddCommGroup (C h) :=
  (modelEquiv h).addCommGroup

noncomputable def modelAddEquiv (h : Good b c) : C h ≃+ (E b c).Point :=
  (modelEquiv h).addEquiv

theorem C.origin_eq_zero (h : Good b c) : (C.pp : C h) = 0 := by
  apply (modelAddEquiv h).injective
  rw [map_zero];rfl

theorem C.nsmul_model (p : C h) (n : ℕ) : model (n • p) = n • model p :=
  map_nsmul (modelAddEquiv h) n p

#print axioms model_injective
#print axioms model_surjective
#print axioms C.origin_eq_zero
#print axioms C.nsmul_model
end Eis

/-!
# Normalization of every homogeneous rational point
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Eis
variable {K : Type*} [Field K] {b c a r s z : K} {h : Good b c}

def reps : C h → K × K × K × K
  | .affine a r s _ => (a,r,s,1)
  | .pp => (1,1,1,0)
  | .pm => (1,1,-1,0)
  | .mp => (1,-1,1,0)
  | .mm => (1,-1,-1,0)

def ProjectivePoint (b c a r s z : K) : Prop :=
  HomQuad b c a r s z ∧ (a ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0 ∨ z ≠ 0)

theorem reps_good (p : C h) :
    let t := reps p
    ProjectivePoint b c t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  cases p with
  | affine i j k q => simpa [reps,ProjectivePoint,HomQuad,Quad] using q
  | _ => simp [reps,ProjectivePoint,HomQuad]

theorem normalize (h : Good b c) (hp : ProjectivePoint b c a r s z) :
    ∃ p : C h, ∃ k : K, k ≠ 0 ∧
     (a,r,s,z) = (k*(reps p).1,k*(reps p).2.1,k*(reps p).2.2.1,k*(reps p).2.2.2) := by
  by_cases hz : z = 0
  · subst z
    have hr : r^2 = a^2 := by simpa using hp.1.1
    have hs : s^2 = a^2 := by simpa using hp.1.2
    have ha : a ≠ 0 := by
      intro he
      have hr' : r = 0 := sq_eq_zero_iff.mp (by rw [hr,he];ring)
      have hs' : s = 0 := sq_eq_zero_iff.mp (by rw [hs,he];ring)
      simpa [he,hr',hs'] using hp.2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with er|er <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with es|es <;> subst r s
    · exact ⟨.pp,a,ha,by simp [reps]⟩
    · exact ⟨.pm,a,ha,by simp [reps]⟩
    · exact ⟨.mp,a,ha,by simp [reps]⟩
    · exact ⟨.mm,a,ha,by simp [reps]⟩
  · exact ⟨.affine _ _ _ (normalization hz hp.1),z,hz,by simp [reps,mul_div_cancel₀ _ hz]⟩

variable [CharZero K]

theorem reps_injective (h : Good b c) : Function.Injective (reps (h:=h)) := by
  have hone : (1:K) ≠ -1 := by norm_num
  have hneg := Ne.symm hone
  intro p q hp
  cases p <;> cases q <;> simp [reps,hone,hneg] at hp ⊢
  exact hp

theorem normalized_unique {p q : C h} (k : K)
    (he : reps p = (k*(reps q).1,k*(reps q).2.1,k*(reps q).2.2.1,k*(reps q).2.2.2)) :
    p = q := by
  have hk : k = 1 := by
    have h₁ := congrArg (fun x : K × K × K × K => x.1) he
    have h₂ := congrArg (fun x : K × K × K × K => x.2.2.2) he
    cases p <;> cases q <;> simp [reps] at h₁ h₂ <;> first | exact h₁.symm | exact h₂.symm | (rw [←h₂,zero_mul] at h₁;exact (one_ne_zero h₁).elim)
  apply reps_injective h
  simpa [hk] using he

#print axioms reps_good
#print axioms normalize
#print axioms normalized_unique
end Eis

/-!
# The three missing projective charts extend the same rational map

In the chart at (−,+) replace V by 3b²z²/V', and similarly at (+,−)
for W or at (−,−) for both. All displayed denominators at the centers
of their respective charts are nonzero in characteristic zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000
namespace Eis

variable {K : Type*} [Field K] {b c a r s z : K}
def rev (b a r z : K) := 2*r-2*a-b*z
def recip (b a r z : K) := 3*b^2*z / rev b a r z
def mixed (b c a r s z : K) := 3*b^2*lin (c*z) a s/rev b a r z
def both (b c a r s z : K) := recip b a r z * recip c a s z
def yleft (b c a r z t : K) := recip b a r z * (t+3*c^2) - (b-c)*t
def yright (b c a s z t : K) := recip c a s z * (t+3*b^2) + (b-c)*t

theorem factor_lin (h : r^2 = a^2+a*(b*z)+(b*z)^2) :
    lin (b*z) a r * rev b a r z = 3*b^2*z^2 := by
  unfold lin rev
  linear_combination 4*h

variable [CharZero K]

theorem rev_ne (hb : b ≠ 0) (hz : z ≠ 0) (h : r^2 = a^2+a*(b*z)+(b*z)^2) :
    rev b a r z ≠ 0 := by
  intro he
  have hh := factor_lin h
  rw [he,mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) (pow_ne_zero 2 hz) hh.symm

theorem recip_eq (hb : b ≠ 0) (hz : z ≠ 0) (h : r^2 = a^2+a*(b*z)+(b*z)^2) :
    recip b a r z = lin b (a/z) (r/z) := by
  have hn := rev_ne hb hz h
  have hi := factor_lin h
  rw [recip,div_eq_iff hn]
  unfold lin at *
  field_simp
  linear_combination -hi

theorem mixed_eq (hb : b ≠ 0) (hz : z ≠ 0) (h : r^2 = a^2+a*(b*z)+(b*z)^2) (c s : K) :
    mixed b c a r s z = X b c (a/z) (r/z) (s/z) := by
  have hn := rev_ne hb hz h
  rw [X,←recip_eq hb hz h,mixed,recip]
  unfold lin;field_simp

theorem all_chart_eq (hb : b ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0)
    (h : HomQuad b c a r s z) :
    let x := X b c (a/z) (r/z) (s/z)
    let y := Y b c (a/z) (r/z) (s/z)
    mixed b c a r s z = x ∧ yleft b c a r z x = y ∧
    mixed c b a s r z = x ∧ yright b c a s z x = y ∧
    both b c a r s z = x := by
  refine ⟨mixed_eq hb hz h.1 c s,?_,?_,?_,?_⟩
  · rw [yleft,recip_eq hb hz h.1,Y]
  · rw [mixed_eq hc hz h.2 b r,X,X,mul_comm]
  · rw [yright,recip_eq hc hz h.2,Y_right (normalization hz h)]
  · rw [both,recip_eq hb hz h.1,recip_eq hc hz h.2,X]

theorem at_infinity (b c : K) :
    rev b 1 (-1) 0 ≠ 0 ∧ rev c 1 (-1) 0 ≠ 0 ∧
    project b c 1 1 1 0 = (0,64,0) ∧ (64:K) ≠ 0 ∧
    mixed b c 1 (-1) 1 0 = -3*b^2 ∧
    yleft b c 1 (-1) 0 (-3*b^2) = -(b-c)*(-3*b^2) ∧
    mixed c b 1 (-1) 1 0 = -3*c^2 ∧
    yright b c 1 (-1) 0 (-3*c^2) = (b-c)*(-3*c^2) ∧
    both b c 1 (-1) (-1) 0 = 0 ∧ yleft b c 1 (-1) 0 0 = 0 := by
  refine ⟨?_,?_,(origin b c).2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [mixed,both,yleft,yright,recip,rev,lin] <;> ring

#print axioms all_chart_eq
#print axioms at_infinity
end Eis

/-!
# The original projective quartic, not just its Weierstrass model

Any family point above a=A/D has infinite order for every one of the
obvious choices of origin: at infinity, above 0, or above −(b+c).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace Eis
open WeierstrassCurve Affine
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {b c : K}

theorem infinity_mp (h : Good b c) : model (C.mp : C h) = -(base h + Q h) := by
  have hb := h.left
  have hc := h.right
  have dx : b*c - -3*b*c = 4*b*c := by ring
  have hn : b*c ≠ -3*b*c := sub_ne_zero.mp (dx.symm ▸
    mul_ne_zero (mul_ne_zero (by norm_num : (4:K) ≠ 0) hb) hc)
  have hh : At (base h+Q h) (-3*b^2) ((b-c)*(-3*b^2)) := by
    refine h.base_xy.chord h.Q_xy hn (l := -b+2*c) ?_ ?_ ?_
    · rw [dx];field_simp;ring
    · unfold ac;ring
    · ring
  have ht := hh.neg
  rw [←neg_mul] at ht
  exact At.eq ⟨_,rfl⟩ ht

theorem infinity_pm (h : Good b c) : model (C.pm : C h) = -(base h + -Q h) := by
  have hb := h.left
  have hc := h.right
  have dx : b*c - -3*b*c = 4*b*c := by ring
  have hn : b*c ≠ -3*b*c := sub_ne_zero.mp (dx.symm ▸
    mul_ne_zero (mul_ne_zero (by norm_num : (4:K) ≠ 0) hb) hc)
  have hh : At (base h + -Q h) (-3*c^2) (-((b-c)*(-3*c^2))) := by
    refine h.base_xy.chord h.Q_xy.neg hn (l := 2*b-c) ?_ ?_ ?_
    · rw [dx];field_simp;ring
    · unfold ac;ring
    · ring
  have ht := hh.neg
  rw [neg_neg] at ht
  exact At.eq ⟨_,rfl⟩ ht

def Obvious {h : Good b c} : C h → Prop
  | .affine a _ _ _ => a = 0 ∨ a = -(b+c)
  | _ => True

theorem obvious_near {h : Good b c} {p : C h} (hp : Obvious p) :
    Near (base h) (model p) := by
  cases p with
  | affine a r s q =>
    change a = 0 ∨ a = -(b+c) at hp
    rcases hp with he|he <;> subst a
    · obtain ⟨D,hD,hz⟩ := zero_near h q
      have eq : model (C.affine _ _ _ q : C h) = D := At.eq ⟨_,rfl⟩ hD
      rwa [eq]
    · obtain ⟨D,hD,hz⟩ := minus_near h q
      have eq : model (C.affine _ _ _ q : C h) = D := At.eq ⟨_,rfl⟩ hD
      rwa [eq]
  | pp =>
    change Near (base h) 0
    exact Or.inr (Or.inl (smul_zero 4))
  | mp => rw [infinity_mp];left;rw [smul_neg,smul_add,h.four_Q,add_zero]
  | pm => rw [infinity_pm];left;rw [smul_neg,smul_add,smul_neg,h.four_Q,neg_zero,add_zero]
  | mm =>
    change Near (base h) (Z h)
    right;left
    rw [show (4:ℕ)=2*2 by rfl,mul_smul,h.double_Z,smul_zero]

theorem projective_relative (h : Nice b c) (hn : ¬ IsOfFinAddOrder (base h.toGood))
    {r s : K} (q : Quad b c (fa b c) r s)
    (p : C h.toGood) (hp : Obvious p) (n : ℕ) (hn' : 0 < n) :
    n • ((C.affine _ _ _ q : C h.toGood) - p) ≠ 0 := by
  obtain ⟨F,hF,hf⟩ := family_far h q
  have he : model (C.affine _ _ _ q : C h.toGood) = F := At.eq ⟨_,rfl⟩ hF
  intro hz
  have hz' := congrArg (modelAddEquiv h.toGood) hz
  rw [map_nsmul,map_sub,map_zero] at hz'
  apply relative_no_multiple hn hf (obvious_near hp) n hn'
  rw [←he]
  exact hz'

def familyPoint (h : Nice b c) : C h.toGood := .affine _ _ _ h.family

theorem projective_family_order (h : Nice b c) (hn : ¬ IsOfFinAddOrder (base h.toGood))
    (n : ℕ) (hn' : 0 < n) : n • familyPoint h ≠ 0 := by
  have hh := projective_relative h hn h.family .pp trivial n hn'
  rw [C.origin_eq_zero,sub_zero] at hh
  exact hh

theorem rational_projective_order {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (n : ℕ) (hn : 0 < n) : n • familyPoint (rational_nice hu hv hne) ≠ 0 :=
  projective_family_order _ (rational_base hu hv hne) n hn

namespace Generic
open scoped Classical
theorem projective_order (n : ℕ) (hn : 0 < n) : n • familyPoint good ≠ 0 :=
  projective_family_order good base_infinite n hn
end Generic

#print axioms infinity_mp
#print axioms infinity_pm
#print axioms obvious_near
#print axioms projective_relative
#print axioms rational_projective_order
#print axioms Generic.projective_order
end Eis

/-!
# Positive abscissae of nonzero even multiples over the rationals
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000
namespace Eis
open WeierstrassCurve Affine

variable {b c : ℚ} {P : (E b c).Point} {x y : ℚ}

theorem on_affine (hne : P ≠ 0) : ∃ u v, At P u v := by
  cases P with
  | zero => exact (hne rfl).elim
  | some u v h => exact ⟨u,v,h,rfl⟩

theorem ordinate_ne (h : At P x y) (hn : (2:ℕ) • P ≠ 0) : y ≠ 0 := by
  obtain ⟨hh,rfl⟩ := h
  intro hz
  subst y
  have he : (0:ℚ) = (E b c).negY x 0 := by simp [negY,E,cubic]
  apply hn
  rw [two_nsmul,Point.add_of_Y_eq rfl he]

theorem double_positive (hd : (2:ℕ) • P ≠ 0) (he : (2:ℕ) • ((2:ℕ) • P) ≠ 0) :
    0 < absc ((2:ℕ) • P) := by
  have hn : P ≠ 0 := fun h => hd (by rw [two_nsmul,h,zero_add])
  obtain ⟨x,y,h⟩ := on_affine hn
  obtain ⟨u,v,hu⟩ := on_affine hd
  have hv := ordinate_ne hu he
  have hne : absc ((2:ℕ) • P) ≠ 0 := by
    rw [hu.x]
    intro hz
    have hz' := hu.on
    rw [hz,zero_mul] at hz'
    exact hv (sq_eq_zero_iff.mp hz')
  refine lt_of_le_of_ne ?_ hne.symm
  rw [double_X,h.x,dbl,mul_assoc (4:ℚ),← h.on]
  positivity

theorem no_repeat (hn : ¬ IsOfFinAddOrder P) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (he : absc (i • P) = absc (j • P)) : i=j := by
  have nz (n : ℕ) (hp : 0 < n) : n • P ≠ 0 :=
    fun hz => hn (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hp,hz⟩)
  have inj := injective_nsmul_iff_not_isOfFinAddOrder.mpr hn
  obtain ⟨u,v,h⟩ := on_affine (nz i hi)
  obtain ⟨w,t,g⟩ := on_affine (nz j hj)
  rw [h.x,g.x] at he
  subst w
  have hh := sq_eq_sq_iff_eq_or_eq_neg.mp (h.on.trans g.on.symm)
  rcases hh with rfl|rfl
  · exact inj (h.eq g)
  · have e := h.eq g.neg
    exact (nz (i+j) (by omega) (by rw [add_smul,e,neg_add_cancel])).elim

theorem sequence (hn : ¬ IsOfFinAddOrder P) :
    ∃ f : ℕ → ℚ, Function.Injective f ∧
    ∀ i, 0 < f i ∧ ∃ y : ℚ, 0 ≤ y ∧ (E b c).Equation (f i) y := by
  have nz (n : ℕ) (hp : 0 < n) : n • P ≠ 0 :=
    fun hz => hn (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hp,hz⟩)
  let f (i : ℕ) := absc ((2*(i+1):ℕ) • P)
  refine ⟨f,?_,?_⟩
  · intro i j he
    have e := no_repeat (i:=2*(i+1)) (j:=2*(j+1)) hn (by omega) (by omega) he
    omega
  intro i
  have hd := nz (2*(i+1)) (by omega)
  have he := nz (2*(2*(i+1))) (by omega)
  obtain ⟨x,y,hxy⟩ := on_affine hd
  constructor
  · unfold f
    rw [mul_smul] at hd ⊢
    rw [mul_smul,mul_smul] at he
    exact double_positive hd he
  · refine ⟨|y|,abs_nonneg _,?_⟩
    unfold f;rw [hxy.x,equation,sq_abs];exact hxy.on

#print axioms double_positive
#print axioms no_repeat
#print axioms sequence
end Eis

/-!
# An Archimedean separation argument avoiding elliptic-curve topology
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
namespace Eis
open WeierstrassCurve Affine

variable {b c M x y u v : ℚ}

theorem ac_pos (hb : 0 < b) (hc : 0 < c) : 0 < ac b c := by
  rw [show ac b c = 3*b^2+3*c^2+(b-c)^2 by unfold ac;ring]
  positivity

theorem bc_pos (hb : 0 < b) (hc : 0 < c) : 0 < bc b c := by
  unfold bc;positivity

theorem exists_point (h : Good b c) (he : (E b c).Equation x y) :
    ∃ P : (E b c).Point, At P x y := by
  have hr := (equation_iff_nonsingular_of_Δ_ne_zero h.smooth).mp he
  exact ⟨.some x y hr,hr,rfl⟩

theorem under_bound (hM : 0 < M) (cap : ∀ w z, (E b c).Equation w z → w ≤ M)
    (P : (E b c).Point) : absc P ≤ M := by
  cases P with
  | zero => exact hM.le
  | some x y h => exact cap x y h.1

theorem lower_y (h : Good b c) (ha : 0 < ac b c) (hb : 0 < bc b c)
    (hM : 0 < M) (cap : ∀ w z, (E b c).Equation w z → w ≤ M)
    (hx : 0 < x) (he : (E b c).Equation x y) :
    (bc b c)^4 ≤ 6*M*y^2 := by
  obtain ⟨P,hp⟩ := exists_point h he
  have hd := under_bound hM cap ((2:ℕ) • P)
  have h₁ := equation.mp he
  have h₂ : 0 < y^2 := by rw [h₁];positivity
  rw [double_X,hp.x,dbl,mul_assoc (4:ℚ),←h₁] at hd
  have h₃ := (div_le_iff₀ (show 0 < 4*y^2 by positivity)).mp hd
  have h₄ : (bc b c)^2*x ≤ y^2 := by
    rw [h₁];nlinarith [show 0 ≤ x^3 by positivity,show 0 ≤ ac b c*x^2 by positivity]
  have h₅ := (mul_le_mul_of_nonneg_right h₄ hx.le).trans
    (mul_le_mul_of_nonneg_left (cap x y he) h₂.le)
  nlinarith only [h₃,h₅,show 0 ≤ x^4 by positivity]

theorem upper_y (h : Good b c) (cap : ∀ w z, (E b c).Equation w z → w ≤ M)
    (hx : x ≠ u) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (he : (E b c).Equation x y) (hf : (E b c).Equation u v) :
    y^2 ≤ (3*M+ac b c)*(x-u)^2 := by
  obtain ⟨P,hp⟩ := exists_point h he
  obtain ⟨R,hr⟩ := exists_point h hf
  let l := (y+v)/(x-u)
  let t := l^2-ac b c-x-u
  have ht := hp.chord hr.neg hx (l:=l) (z:=t) (w:=l*(x-t)-y) (by rw [sub_neg_eq_add]) rfl rfl
  have ht' : t ≤ M := cap _ _ (equation.mpr ht.on)
  have hl : l^2 ≤ 3*M+ac b c := by
    unfold t at ht'
    linarith [cap x y he,cap u v hf]
  calc
    y^2 ≤ (y+v)^2 := by nlinarith
    _ = l^2*(x-u)^2 := by rw [←mul_pow];unfold l;rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (sq_nonneg _)

theorem gap (h : Good b c) (ha : 0 < ac b c) (hb : 0 < bc b c)
    (hM : 0 < M) (cap : ∀ w z, (E b c).Equation w z → w ≤ M)
    (h₀ : 0 < x) (hx : x ≠ u) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (he : (E b c).Equation x y) (hf : (E b c).Equation u v) :
    (bc b c)^4 ≤ (6*M*(3*M+ac b c))*(x-u)^2 := by
  rw [mul_assoc (6*M)]
  exact (lower_y h ha hb hM cap h₀ he).trans
    (mul_le_mul_of_nonneg_left (upper_y h cap hx hy hv he hf) (by positivity))

#print axioms lower_y
#print axioms upper_y
#print axioms gap
end Eis

/-!
# A finite pigeonhole proves unbounded positive rational abscissae
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace Eis
open WeierstrassCurve Affine

theorem close_pair {M N : ℚ} (hN : 0 < N)
    {f : ℕ → ℚ} (h0 : ∀ i, 0 < f i) (hm : ∀ i, f i ≤ M) :
    ∃ i j, i ≠ j ∧ N^2*(f i-f j)^2 < 1 := by
  let cell (i : ℕ) : Fin (⌊N*M⌋₊ + 1) :=
    ⟨⌊N*f i⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left (hm i) hN.le))⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite cell
  have hh : ⌊N*f i⌋₊ = ⌊N*f j⌋₊ := congrArg Fin.val he
  have hi := Nat.floor_le (mul_pos hN (h0 i)).le
  have hj := Nat.floor_le (mul_pos hN (h0 j)).le
  have hi' := Nat.lt_floor_add_one (N*f i)
  have hj' := Nat.lt_floor_add_one (N*f j)
  rw [hh] at hi hi'
  have h1 : 0 < 1-N*(f i-f j) := by linarith
  have h2 : 0 < 1+N*(f i-f j) := by linarith
  exact ⟨i,j,hij,by nlinarith only [mul_pos h1 h2]⟩

theorem no_gap {M d t : ℚ} (hd : 0 < d) (ht : 0 < t)
    {f : ℕ → ℚ} (h0 : ∀ i, 0 < f i) (hm : ∀ i, f i ≤ M)
    (hg : ∀ i j, i ≠ j → d ≤ t*(f i-f j)^2) : False := by
  let N := t/d+1
  have hp : 0 < t/d := div_pos ht hd
  have hN : 0 < N := by unfold N;positivity
  have he : t < N^2*d := by
    rw [← div_lt_iff₀ hd]
    unfold N
    nlinarith [sq_nonneg (t/d)]
  obtain ⟨i,j,hij,hc⟩ := close_pair hN h0 hm
  have h₁ := mul_le_mul_of_nonneg_left (hg i j hij) (sq_nonneg N)
  have h₂ := mul_lt_mul_of_pos_left hc ht
  linarith only [he,h₁,h₂]

theorem unbounded_x {b c : ℚ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (M : ℚ) (hM : 0 < M) : ∃ x y : ℚ, M < x ∧ (E b c).Equation x y := by
  by_contra hn
  have cap (x y : ℚ) (he : (E b c).Equation x y) : x ≤ M :=
    le_of_not_gt (fun hx => hn ⟨x,y,hx,he⟩)
  have h := (rational_nice hb hc hne).toGood
  have ha := ac_pos hb hc
  have hB := bc_pos hb hc
  obtain ⟨f,hf,hseq⟩ := sequence (rational_base hb hc hne)
  have pos (i) : 0 < f i := (hseq i).1
  have ub (i) : f i ≤ M := by obtain ⟨y,_,he⟩ := (hseq i).2;exact cap _ _ he
  apply no_gap (d:=(bc b c)^4) (t:=6*M*(3*M+ac b c)) (by positivity) (by positivity) pos ub
  intro i j hij
  obtain ⟨y,hy,he⟩ := (hseq i).2
  obtain ⟨v,hv,hv'⟩ := (hseq j).2
  exact gap h ha hB hM cap (pos i) (fun e => hij (hf e)) hy hv he hv'

#print axioms close_pair
#print axioms no_gap
#print axioms unbounded_x
end Eis

/-!
# Unbounded positive simultaneous Eisenstein edges for each positive rational ratio
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Eis
open WeierstrassCurve Affine
variable {b c a r s x y M : ℚ}

theorem lin_upper (hb : 0 < b) (hM : 0 ≤ M) (ha : a ≤ M)
    (hr : r^2 = a^2+a*b+b^2) : lin b a r ≤ 4*M+3*b := by
  let v := lin b a r
  by_contra hn
  have hu : 4*M+3*b < v := lt_of_not_ge hn
  have hv : b < v := by linarith
  have hd : b < v-4*a-2*b := by linarith
  have hp : 3*b < v := by linarith
  have hw : 3*b^2 < v*(v-4*a-2*b) := by
    calc
      _ = 3*b*b := by ring
      _ < _ := mul_lt_mul_of_pos_right hp hb
      _ < _ := mul_lt_mul_of_pos_left hd (by linarith)
  exact hw.ne (form_of_quad hr).symm

theorem large_point (hb : 0 < b) (hc : 0 < c) (hM : 0 ≤ M)
    (hx : (4*M+3*b)*(4*M+3*c) < x) (he : (E b c).Equation x y) :
    ∃ a r s : ℚ, M < a ∧ Quad b c a r s := by
  have h0 : 0 < x := lt_trans (by positivity) hx
  have h1 : 0 < x+3*b^2 := by positivity
  have h2 : 0 < x+3*c^2 := by positivity
  have h3 : (E b c).Equation x |y| := by rw [equation,sq_abs];exact equation.mp he
  have hp := cubic_product.mp h3
  have hpos : 0 < (|y|+(b-c)*x)*(|y|-(b-c)*x) := by rw [hp];positivity
  have hg : 0 < |y|+(b-c)*x ∧ 0 < |y|-(b-c)*x := by
    rcases mul_pos_iff.mp hpos with hh|hh
    · exact hh
    · exfalso;linarith [hh.1,hh.2,abs_nonneg y]
  let v := pullV b c x |y|
  let w := pullW b c x |y|
  let z := pullA b v
  let r := pullR b z v
  let s := pullR c z w
  have hw : 0 < w := div_pos hg.2 h1
  have ff : Quad b c z r s ∧ X b c z r s = x ∧ Y b c z r s = |y| :=
    right_inv h3 h0.ne' h1.ne' h2.ne'
  refine ⟨z,r,s,?_,ff.1⟩
  by_contra hn
  have hl := lin_upper hb hM (le_of_not_gt hn) ff.1.1
  have hr := lin_upper hc hM (le_of_not_gt hn) ff.1.2
  have hs : 0 < lin c z s := by unfold s;rw [pull_lin];exact hw
  exact hx.not_ge (by rw [←ff.2.1,X];exact mul_le_mul hl hr hs.le (by positivity))

theorem arbitrarily_large_edge (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) (M : ℚ) :
    ∃ a r s : ℚ, M < a ∧ 0 < a ∧ 0 < r ∧ 0 < s ∧ Quad b c a r s := by
  let U := max M 0
  have hu : 0 ≤ U := le_max_right _ _
  obtain ⟨x,y,hx,he⟩ := unbounded_x hb hc hne ((4*U+3*b)*(4*U+3*c)) (by positivity)
  obtain ⟨a,r,s,ha,hq⟩ := large_point hb hc hu hx he
  have h0 : 0 < a := hu.trans_lt ha
  have hr : 0 < r^2 := by rw [hq.1];positivity
  have hs : 0 < s^2 := by rw [hq.2];positivity
  have hr' : r ≠ 0 := fun e => hr.ne' (by rw [e];norm_num)
  have hs' : s ≠ 0 := fun e => hs.ne' (by rw [e];norm_num)
  exact ⟨a,|r|,|s|,(le_max_left _ _).trans_lt ha,h0,abs_pos.mpr hr',abs_pos.mpr hs',
    by rw [sq_abs,hq.1],by rw [sq_abs,hq.2]⟩

theorem infinitely_many_edges (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) :
    Set.Infinite {a : ℚ | 0 < a ∧ ∃ r s, 0 < r ∧ 0 < s ∧ Quad b c a r s} := by
  intro hfin
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨a,r,s,hma,ha,hr,hs,hq⟩ := arbitrarily_large_edge hb hc hne M
  exact hma.not_ge (hM (show a ∈ {a : ℚ | 0 < a ∧ ∃ r s, 0 < r ∧ 0 < s ∧ Quad b c a r s}
    from ⟨ha,r,s,hr,hs,hq⟩))

#print axioms large_point
#print axioms arbitrarily_large_edge
#print axioms infinitely_many_edges
end Eis
