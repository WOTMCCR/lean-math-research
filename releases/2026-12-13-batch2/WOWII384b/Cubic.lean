module
public import TriangleBound
@[expose] public section

/-! A power bound without real exponents, uniform also for small spectra. -/
open Finset SimpleGraph
namespace TriangleSpectrum
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma cube_bracket (t : ℕ) (ht : 125 ≤ t) :
    ∃ r : ℕ, 5 ≤ r ∧ r^3 ≤ t ∧ t < (r+1)^3 := by
  let P := fun r : ℕ => r^3 ≤ t
  let r := Nat.findGreatest P t
  have h₀ : P 5 := ht
  have h₁ : 5 ≤ r := Nat.le_findGreatest (by omega : 5 ≤ t) h₀
  have h₂ : r^3 ≤ t := Nat.findGreatest_spec (by omega : 5 ≤ t) h₀
  refine ⟨r,h₁,h₂,?_⟩
  by_contra! h
  have h₃ : r+1 ≤ t := by nlinarith [Nat.zero_le (r^3)]
  exact Nat.findGreatest_is_greatest (P := P) (n := t) (k := r+1)
    (Nat.lt_succ_self r) h₃ h

lemma defect_numerics (n k t : ℕ) (hk : k ≤ n)
    (h : ∀ r : ℕ, 2 ≤ r → r * (k + t) ≤ r * n + t + 3*r^3) :
    (k+t-n)^3 ≤ 125*t^2 := by
  by_cases ht : t ≤ 125
  · apply (Nat.pow_le_pow_left (show k+t-n ≤ t by omega) 3).trans
    rw [show t^3 = t*t^2 by ring]
    exact Nat.mul_le_mul_right _ ht
  obtain ⟨r,hr,hlo,hhi⟩ := cube_bracket t (by omega)
  have h₂ : (r+1)^3 ≤ 2*r^3 := by
    have h₃ := Nat.mul_le_mul_right (r^2) hr
    have h₄ := Nat.mul_le_mul_right r hr
    nlinarith
  have hu : k + t ≤ n + 5*r^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    nlinarith [h r (by omega)]
  have hd : k+t-n ≤ 5*r^2 := by omega
  calc
    (k+t-n)^3 ≤ (5*r^2)^3 := Nat.pow_le_pow_left hd _
    _ = 125*(r^3)^2 := by ring
    _ ≤ 125*t^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)

/-- Cubic inequality upper-bounding the positive defect. -/
theorem defect_cube :
    (G.kDominationNumber 2 + (univ.image G.numTrianglesAtVertex).card - Fintype.card V)^3 ≤
      125*(univ.image G.numTrianglesAtVertex).card^2 := by
  have hk : G.kDominationNumber 2 ≤ Fintype.card V :=
    Nat.sInf_le ⟨univ, fun v hv => (hv (mem_univ v)).elim,card_univ⟩
  exact defect_numerics _ _ _ hk (parametric_defect G)

theorem triangle_distinct_upper (hi : Function.Injective G.numTrianglesAtVertex) :
    (G.kDominationNumber 2)^3 ≤ 125*(Fintype.card V)^2 := by
  have h := defect_cube G
  rw [card_image_of_injective _ hi,card_univ,Nat.add_sub_cancel] at h
  exact h

end TriangleSpectrum
