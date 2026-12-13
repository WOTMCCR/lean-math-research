import TwoRoot
/-!
Homogenized substitution (X:Y) ↦ (Y+rX:X). The degree cap D is common
to every edge; applying the ordinary reverse to each separately would be wrong.
-/
open Polynomial
namespace PerfectCuboid.Projective
open PolyCharP PolyQuadraticEdge
variable {K : Type*} [Field K] {a b c : K[X]} {D : ℕ}

lemma translated (h : IsNondegCuboid a b c) (r : K) :
    IsNondegCuboid (a.comp (X + C r)) (b.comp (X + C r)) (c.comp (X + C r)) := by
  have hn : ∀ p : K[X], p ≠ 0 → p.comp (X + C r) ≠ 0 := by
    intro p hp h0
    have e := comp_linear_comp_inv p (one_ne_zero (α:=K)) r
    rw [C_1, one_mul, h0, zero_comp] at e
    exact hp e.symm
  have hc := isCuboid_comp_linear h.toIsCuboid (r:=r) (one_ne_zero (α:=K))
  rw [C_1, one_mul] at hc
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · simpa only [add_comp, pow_comp] using hn _ h.ne_ab
  · simpa only [add_comp, pow_comp] using hn _ h.ne_ac
  · simpa only [add_comp, pow_comp] using hn _ h.ne_bc
  · simpa only [add_comp, pow_comp] using hn _ h.ne_abc

lemma translated_prop (r : K) (hp :
    Proportional (a.comp (X + C r)) (b.comp (X + C r)) (c.comp (X + C r))) :
    Proportional a b c := by
  apply (proportional_comp_linear_iff (r:=r) (one_ne_zero (α:=K))).mp
  simpa only [C_1, one_mul] using hp

lemma squared_bound (h : a.natDegree ≤ D) : (a^2).natDegree ≤ D + D := by
  rw [natDegree_pow]; omega

lemma bound_of_sq {p f : K[X]} (hp : p.natDegree ≤ D + D) (hf : p = f^2) :
    f.natDegree ≤ D := by
  rw [hf, natDegree_pow] at hp
  omega

lemma reflect_square {p : K[X]} (hs : IsSquare p) (hd : p.natDegree ≤ D + D) :
    IsSquare (reflect (D+D) p) := by
  obtain ⟨q,h⟩ := hs
  have hl := bound_of_sq hd (f:=q) (by rw [h, sq])
  exact ⟨reflect D q, by rw [h, reflect_mul q q hl hl]⟩

lemma reflect_sq (ha : a.natDegree ≤ D) : reflect (D+D) (a^2) = (reflect D a)^2 := by
  rw [sq, sq, reflect_mul _ _ ha ha]

theorem reflected (h : IsNondegCuboid a b c)
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (hc : c.natDegree ≤ D) :
    IsNondegCuboid (reflect D a) (reflect D b) (reflect D c) := by
  have ab := natDegree_add_le_of_degree_le (squared_bound ha) (squared_bound hb)
  have ac := natDegree_add_le_of_degree_le (squared_bound ha) (squared_bound hc)
  have bc := natDegree_add_le_of_degree_le (squared_bound hb) (squared_bound hc)
  have abc := natDegree_add_le_of_degree_le ab (squared_bound hc)
  have eab : reflect (D+D) (a^2 + b^2) = (reflect D a)^2 + (reflect D b)^2 :=
    by rw [reflect_add, reflect_sq ha, reflect_sq hb]
  have eac : reflect (D+D) (a^2 + c^2) = (reflect D a)^2 + (reflect D c)^2 :=
    by rw [reflect_add, reflect_sq ha, reflect_sq hc]
  have ebc : reflect (D+D) (b^2 + c^2) = (reflect D b)^2 + (reflect D c)^2 :=
    by rw [reflect_add, reflect_sq hb, reflect_sq hc]
  have eabc : reflect (D+D) (a^2 + b^2 + c^2) =
      (reflect D a)^2 + (reflect D b)^2 + (reflect D c)^2 :=
    by rw [reflect_add, eab, reflect_sq hc]
  exact
    { ne_a := mt reflect_eq_zero_iff.mp h.ne_a,
      ne_b := mt reflect_eq_zero_iff.mp h.ne_b,
      ne_c := mt reflect_eq_zero_iff.mp h.ne_c,
      sq_ab := eab ▸ reflect_square h.sq_ab ab, sq_ac := eac ▸ reflect_square h.sq_ac ac,
      sq_bc := ebc ▸ reflect_square h.sq_bc bc, sq_abc := eabc ▸ reflect_square h.sq_abc abc,
      ne_ab := by rw [← eab]; exact mt reflect_eq_zero_iff.mp h.ne_ab,
      ne_ac := by rw [← eac]; exact mt reflect_eq_zero_iff.mp h.ne_ac,
      ne_bc := by rw [← ebc]; exact mt reflect_eq_zero_iff.mp h.ne_bc,
      ne_abc := by rw [← eabc]; exact mt reflect_eq_zero_iff.mp h.ne_abc }

lemma reflected_prop (hp : Proportional (reflect D a) (reflect D b) (reflect D c)) :
    Proportional a b c := by
  obtain ⟨q,α,β,γ,ha,hb,hc⟩ := hp
  refine ⟨reflect D q,α,β,γ,?_,?_,?_⟩
  · rw [← reflect_C_mul, ← ha, reflect_reflect]
  · rw [← reflect_C_mul, ← hb, reflect_reflect]
  · rw [← reflect_C_mul, ← hc, reflect_reflect]

lemma translated_degree (a : K[X]) (r : K) : (a.comp (X + C r)).natDegree = a.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

lemma roots_bound [DecidableEq K] (ha : a ≠ 0) (hd : a.natDegree = D)
    {r : K} (hr : r ∈ a.roots.toFinset) :
    (reflect D (a.comp (X + C r))).roots.toFinset.card + 1 ≤ a.roots.toFinset.card := by
  have he : (a.comp (X + C r)).natDegree = D := (translated_degree a r).trans hd
  have hn : a.comp (X + C r) ≠ 0 := by
    intro h0
    have e := comp_linear_comp_inv a (one_ne_zero (α:=K)) r
    rw [C_1, one_mul, h0, zero_comp] at e
    exact ha e.symm
  have hn' : reflect D (a.comp (X + C r)) ≠ 0 := mt reflect_eq_zero_iff.mp hn
  rw [← Finset.card_erase_add_one hr]
  apply Nat.add_le_add_right
  apply Finset.card_le_card_of_injOn (fun u : K => u⁻¹ + r)
  · intro u hu
    have hz := (mem_roots hn').mp (Multiset.mem_toFinset.mp hu)
    rw [IsRoot.def] at hz
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [← he, ← coeff_zero_eq_eval_zero, ← reverse, coeff_zero_reverse] at hz
      exact leadingCoeff_ne_zero.mpr hn hz
    let _ := invertibleOfNonzero (inv_ne_zero hu0)
    have eg := eval₂_reflect_eq_zero_iff (RingHom.id K) u⁻¹ D (a.comp (X + C r)) he.le
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, eval_comp, eval_add, eval_X, eval_C] at eg
    exact Finset.mem_erase.mpr ⟨by simpa only [ne_eq, add_eq_right] using inv_ne_zero hu0,
      Multiset.mem_toFinset.mpr ((mem_roots ha).mpr (IsRoot.def.mpr (eg.mp hz)))⟩
  · intro u _ v _ huv
    exact inv_injective (add_right_cancel huv)

#print axioms reflected
#print axioms roots_bound
end PerfectCuboid.Projective
