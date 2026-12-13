import Density

/-! A kernel-checked short interval obstruction. This is a necessary
predicate on s and c, not a search through cuboids. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace PowerBound
namespace Wedge
variable {n r s t u c : ℕ}

def inadmissible (s c : ℕ) : Bool :=
  let t := (s^2-1-c^2)/(2*c)
  let u := t+c
  if 4≤s ∧ 0<c ∧ s≤t ∧ s^2+t^2=u^2+1 then
    let A := (s*t*u)^2+s^2*t^2-((t*u)^2+s^2*u^2)
    decide ((Nat.sqrt A)^2 ≠ A)
  else true

theorem passes (w : Wedge n r s t u) (g : t+c=u) :
    inadmissible s c = false := by
  have cp : 0<c := by have := w.tu;omega
  have m : s^2-1-c^2=2*c*t := by
    have e := w.eq
    rw [←g] at e
    have d : s^2=2*c*t+c^2+1 := by nlinarith only [e]
    omega
  have f := Nat.div_eq_of_eq_mul_right (show 0<2*c by omega) m
  obtain ⟨R,hR⟩ := w.sq
  have hh : (s*t*u)^2+s^2*t^2-((t*u)^2+s^2*u^2)=R^2 := by omega
  simp only [inadmissible,f,g,hh,Nat.sqrt_eq']
  simp
  exact ⟨w.sides,cp,w.st,w.eq⟩

def exclude (a b : ℕ) : Bool :=
  (List.range (b-a)).all fun i =>
    (List.range ((a+i)/2+1)).all (inadmissible (a+i))

theorem outside (w : Wedge n r s t u) {a b : ℕ} (sa : a≤s)
    (h : exclude a b = true) : b ≤ s := by
  by_contra! bad
  obtain ⟨c,g⟩ := Nat.exists_eq_add_of_le w.tu.le
  have e := w.eq
  rw [g] at e
  have sm : 2*c < s := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    nlinarith only [e,Nat.mul_le_mul_right c w.st,Nat.zero_le (c^2)]
  unfold exclude at h
  have hx := List.all_eq_true.mp h (s-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le sa] at hx
  have hy := List.all_eq_true.mp hx c (List.mem_range.mpr (by omega))
  rw [w.passes g.symm] at hy
  contradiction

theorem upto_32 : exclude 4 32 = true := by decide +kernel
theorem coarse (w : Wedge n r s t u) : 32 ≤ s :=
  w.outside w.sides upto_32

theorem upto_128 : exclude 32 128 = true := by decide +kernel
theorem base (w : Wedge n r s t u) : 128 ≤ s :=
  w.outside w.coarse upto_128

theorem upto_512 : exclude 128 512 = true := by decide +kernel
theorem level (w : Wedge n r s t u) : 512 ≤ s :=
  w.outside w.base upto_512

#print axioms level
#print axioms base
#print axioms coarse
end Wedge
end PowerBound
