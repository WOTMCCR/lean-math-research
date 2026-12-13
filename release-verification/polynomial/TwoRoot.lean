import Sparse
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

theorem no_relation_odd (h2 : (2:K) ≠ 0) {j k : ℕ} {K4 d : K} (hK4 : K4 ≠ 0) (hd : d ≠ 0)
    {w₁ w₂ w₃ : K} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) (h₃ : w₃ ≠ 0) {P₁ P₂ P₃ : ℕ × ℕ}
    (hl₁ : Lower j k P₁) (hl₂ : Lower j k P₂) (hl₃ : Lower j k P₃)
    (hb₁ : P₁.2 ≤ 2 * k) (hb₂ : P₂.2 ≤ 2 * k) (hb₃ : P₃.2 ≤ 2 * k)
    (hrel : legTerm j k K4 w₁ P₁ + legTerm j k K4 w₂ P₂ - legTerm j k K4 w₃ P₃ -
      C d * B (j, k) = 0) : False := by
  let _ : DecidableEq K := Classical.decEq K
  set cf := coef j k K4 d w₁ w₂ w₃ P₁ P₂ P₃ with hcf
  set T₀ : Finset (ℕ × ℕ) := {P₁, P₂, P₃, mir j k P₁, mir j k P₂, mir j k P₃, (j, k)} with hT₀
  have hsum0 : ∑ s ∈ T₀, C (cf s) * (B s : K[X]) = 0 := by
    rw [← hrel]
    simp only [hcf, coef, legTerm, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      hT₀, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ite_true]
    ring
  set S := T₀.filter (fun s => cf s ≠ 0) with hS
  have hc : ∀ s ∈ S, cf s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have hrelS : ∑ s ∈ S, C (cf s) * (B s : K[X]) = 0 := by
    rw [hS, Finset.sum_filter_of_ne]
    · exact hsum0
    · intro x _ hx h0; rw [h0, map_zero, zero_mul] at hx; exact hx rfl
  -- evaluation of the coefficient
  have hbx₁ := hl₁.box hb₁
  have hbx₂ := hl₂.box hb₂
  have hbx₃ := hl₃.box hb₃
  have hcz : cf (j, k) = -d := by
    simp only [hcf, coef, hl₁.ne_center.symm, hl₂.ne_center.symm, hl₃.ne_center.symm,
      (hl₁.mir_ne_center hb₁).symm, (hl₂.mir_ne_center hb₂).symm, (hl₃.mir_ne_center hb₃).symm,
      ite_true, ite_false]
    ring
  have hzS : (j, k) ∈ S := Finset.mem_filter.2 ⟨by simp [hT₀], by rw [hcz]; exact neg_ne_zero.2 hd⟩
  have hT₀box : ∀ s ∈ T₀, s.1 ≤ 2 * j ∧ s.2 ≤ 2 * k := by
    intro s hs
    simp only [hT₀, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact mir_box _ | omega
  have hcard : S.card ≤ 7 := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [hT₀]
    iterate 6 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hbox : ∀ s ∈ S, s.1 ≤ 2 * j ∧ s.2 ≤ 2 * k :=
    fun s hs => hT₀box s (Finset.mem_filter.1 hs).1
  by_cases h3 : P₁ = P₂ ∧ P₂ = P₃
  · -- all three legs coincide: the support lies in `{P₁, mir P₁, (j, k)}`
    obtain ⟨rfl, rfl⟩ := h3
    have hsub : S ⊆ {P₁, mir j k P₁, (j, k)} := by
      intro s hs
      have := (Finset.mem_filter.1 hs).1
      simp only [hT₀, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
    have hb := hl₁.box hb₁
    have hh : ∑ s ∈ S, C (cf s) * Hexagon.tile s = 0 := hrelS
    rcases hl₁ with hl|hl
    · apply Hexagon.no_thin hzS hsub (f:=Prod.fst) _ _ _ (Hexagon.low_first hc hh)
      all_goals simp only [mir];omega
    · apply Hexagon.no_thin hzS hsub (f:=Prod.snd) _ _ _ (Hexagon.low_second hc hh)
      all_goals simp only [mir];omega
  -- evaluation at a lower point and at its mirror
  have hlow : ∀ s, Lower j k s → s.2 ≤ 2 * k →
      cf s = (if s = P₁ then w₁ else 0) + (if s = P₂ then w₂ else 0) -
        (if s = P₃ then w₃ else 0) ∧
      cf (mir j k s) = (if s = P₁ then K4 / w₁ else 0) + (if s = P₂ then K4 / w₂ else 0) -
        (if s = P₃ then K4 / w₃ else 0) := by
    intro s hs hsb
    have hsbx := hs.box hsb
    constructor
    · simp only [hcf, coef, hs.ne_mir hl₁ hb₁, hs.ne_mir hl₂ hb₂, hs.ne_mir hl₃ hb₃,
        hs.ne_center, ite_false]
      ring
    · have n₁ : mir j k s ≠ P₁ := fun e => hl₁.ne_mir hs hsb e.symm
      have n₂ : mir j k s ≠ P₂ := fun e => hl₂.ne_mir hs hsb e.symm
      have n₃ : mir j k s ≠ P₃ := fun e => hl₃.ne_mir hs hsb e.symm
      simp only [hcf, coef, n₁, n₂, n₃, hs.mir_ne_center hsb, mir_inj hsbx hbx₁,
        mir_inj hsbx hbx₂, mir_inj hsbx hbx₃, ite_false]
      ring
  have hpair : ∀ s, Lower j k s → s.2 ≤ 2 * k → (cf s ≠ 0 ↔ cf (mir j k s) ≠ 0) := by
    intro s hs hsb
    obtain ⟨e1, e2⟩ := hlow s hs hsb
    rw [e1, e2, Ne, Ne, pair_iff hK4 h₁ h₂ h₃ (s = P₁) (s = P₂) (s = P₃)]
    rintro ⟨rfl, rfl, rfl⟩; exact h3 ⟨rfl, rfl⟩
  have hmirS : ∀ s ∈ S, mir j k s ∈ S := by
    intro s hs
    have hs' := Finset.mem_filter.1 hs
    have hmem := hs'.1
    simp only [hT₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨by simp [hT₀], (hpair _ hl₁ hb₁).1 hs'.2⟩
    · exact Finset.mem_filter.2 ⟨by simp [hT₀], (hpair _ hl₂ hb₂).1 hs'.2⟩
    · exact Finset.mem_filter.2 ⟨by simp [hT₀], (hpair _ hl₃ hb₃).1 hs'.2⟩
    · rw [mir_mir hbx₁]; exact Finset.mem_filter.2 ⟨by simp [hT₀], (hpair _ hl₁ hb₁).2 hs'.2⟩
    · rw [mir_mir hbx₂]; exact Finset.mem_filter.2 ⟨by simp [hT₀], (hpair _ hl₂ hb₂).2 hs'.2⟩
    · rw [mir_mir hbx₃]; exact Finset.mem_filter.2 ⟨by simp [hT₀], (hpair _ hl₃ hb₃).2 hs'.2⟩
    · have : mir j k (j, k) = (j, k) := by simp only [mir]; ext <;> simp <;> omega
      rw [this]; exact hs
  have symm : Hexagon.Mirror S j k := by
    intro x hx
    have hb := hbox x hx
    exact ⟨_,hmirS _ hx,by simp only [mir];omega,by simp only [mir];omega⟩
  exact Hexagon.sparse h2 symm hcard hzS hc hrelS

theorem exists_parallel_of_edge_X_pow_mul_X_sub_one_pow_odd (h2 : (2:K) ≠ 0) {κ : K} (hκ : κ ≠ 0)
    {j k : ℕ} {b c f : K[X]} (h : IsCuboid (C κ * (X ^ j * (X - 1) ^ k)) b c)
    (hf : b ^ 2 + c ^ 2 = f ^ 2) :
    (∃ β : K, b = C β * (C κ * (X ^ j * (X - 1) ^ k))) ∨
      (∃ γ : K, c = C γ * (C κ * (X ^ j * (X - 1) ^ k))) ∨
      (∃ φ : K, f = C φ * (C κ * (X ^ j * (X - 1) ^ k))) := by
  set a := C κ * (X ^ j * (X - 1) ^ k) with ha
  obtain ⟨d, hd⟩ := h.sq_ab
  obtain ⟨e, he⟩ := h.sq_ac
  obtain ⟨g, hg⟩ := h.sq_abc
  rw [← sq] at hd he hg
  have hg' : a ^ 2 + f ^ 2 = g ^ 2 := by rw [← hg, ← hf]; ring
  rcases leg_shape h2 hκ hd with hb | ⟨w₁, hw₁, P₁, hl₁, hb₁, hB⟩
  · exact Or.inl hb
  rcases leg_shape h2 hκ he with hc | ⟨w₂, hw₂, P₂, hl₂, hb₂, hC⟩
  · exact Or.inr (Or.inl hc)
  rcases leg_shape h2 hκ hg' with hF | ⟨w₃, hw₃, P₃, hl₃, hb₃, hF⟩
  · exact Or.inr (Or.inr hF)
  exfalso
  have hA : 2 * a ^ 2 = C (2 * κ ^ 2) * B (j, k) := by
    rw [ha]; simp only [B, C_mul, C_pow]
    rw [show (C 2 : K[X]) = 2 from map_ofNat C 2]; ring
  refine no_relation_odd h2 (pow_ne_zero 4 hκ) (mul_ne_zero h2 (pow_ne_zero 2 hκ)) hw₁ hw₂ hw₃
    hl₁ hl₂ hl₃ hb₁ hb₂ hb₃ ?_
  linear_combination -hB - hC + hF + 4 * hf + hA

theorem exists_parallel_of_two_root_edge_odd (h2 : (2:K) ≠ 0) {α r s : K} (hα : α ≠ 0) (hrs : r ≠ s)
    {j k : ℕ} {b c f : K[X]} (h : IsCuboid (C α * ((X - C r) ^ j * (X - C s) ^ k)) b c)
    (hf : b ^ 2 + c ^ 2 = f ^ 2) :
    (∃ β : K, b = C β * (C α * ((X - C r) ^ j * (X - C s) ^ k))) ∨
      (∃ γ : K, c = C γ * (C α * ((X - C r) ^ j * (X - C s) ^ k))) ∨
      (∃ φ : K, f = C φ * (C α * ((X - C r) ^ j * (X - C s) ^ k))) := by
  have hl : s - r ≠ 0 := sub_ne_zero.2 (Ne.symm hrs)
  have ha' := two_root_comp α r s j k
  have h' := isCuboid_comp_linear h (r := r) hl
  rw [ha'] at h'
  have hfc : (b.comp (C (s - r) * X + C r)) ^ 2 + (c.comp (C (s - r) * X + C r)) ^ 2 =
      (f.comp (C (s - r) * X + C r)) ^ 2 := by
    rw [← pow_comp, ← pow_comp, ← add_comp, hf, pow_comp]
  exact parallel_of_comp hl ha'
    (exists_parallel_of_edge_X_pow_mul_X_sub_one_pow_odd h2 (mul_ne_zero hα (pow_ne_zero _ hl)) h' hfc)

theorem _root_.PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_two_root_edge_odd (h2 : (2:K) ≠ 0)
    {α r s : K} (hα : α ≠ 0) (hrs : r ≠ s) {j k : ℕ} {b c : K[X]}
    (h : IsNondegCuboid (C α * ((X - C r) ^ j * (X - C s) ^ k)) b c) :
    Proportional (C α * ((X - C r) ^ j * (X - C s) ^ k)) b c := by
  obtain ⟨f, hf⟩ := h.sq_bc
  rw [← sq] at hf
  exact proportional_of_parallel h2 h hf
    (exists_parallel_of_two_root_edge_odd h2 hα hrs h.toIsCuboid hf)

theorem _root_.PerfectCuboid.PolyCharP.IsCuboid.proportional_of_two_root_edge_odd (h2 : (2:K) ≠ 0)
    (hK : ¬ IsSquare (-1 : K)) {α r s : K} (hα : α ≠ 0) (hrs : r ≠ s) {j k : ℕ} {b c : K[X]}
    (h : IsCuboid (C α * ((X - C r) ^ j * (X - C s) ^ k)) b c) :
    Proportional (C α * ((X - C r) ^ j * (X - C s) ^ k)) b c :=
  (h.isNondegCuboid hK).proportional_of_two_root_edge_odd h2 hα hrs

theorem _root_.PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_splits_roots_card_le_two_odd
    (h2 : (2:K) ≠ 0) [DecidableEq K] {a b c : K[X]} (h : IsNondegCuboid a b c) (hs : a.Splits)
    (ha : a.roots.toFinset.card ≤ 2) : Proportional a b c := by
  obtain ⟨α, r, s, hα, hrs, j, k, rfl⟩ := exists_two_root_form h.ne_a hs ha
  exact h.proportional_of_two_root_edge_odd h2 hα hrs

theorem _root_.PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_roots_card_le_two_odd
    [IsAlgClosed K] (h2 : (2:K) ≠ 0) [DecidableEq K] {a b c : K[X]} (h : IsNondegCuboid a b c)
    (ha : a.roots.toFinset.card ≤ 2) : Proportional a b c :=
  h.proportional_of_splits_roots_card_le_two_odd h2 (IsAlgClosed.splits a) ha

theorem _root_.PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_two_root_space_diag_odd
    (h2 : (2:K) ≠ 0) {α r s : K} (hα : α ≠ 0) (hrs : r ≠ s) {j k : ℕ} {a b c : K[X]}
    (h : IsNondegCuboid a b c)
    (hg : a ^ 2 + b ^ 2 + c ^ 2 = (C α * ((X - C r) ^ j * (X - C s) ^ k)) ^ 2) :
    Proportional a b c := by
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  have hφ : Function.Injective φ := φ.injective
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) two_pos
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  set g := C α * ((X - C r) ^ j * (X - C s) ^ k) with hgdef
  have hL := isNondegCuboid_map φ h
  have hgL : (a.map φ) ^ 2 + (b.map φ) ^ 2 + (c.map φ) ^ 2 = (g.map φ) ^ 2 := by
    have := congrArg (Polynomial.map φ) hg
    simpa only [Polynomial.map_add, Polynomial.map_pow] using this
  have hsw := PolyPythagoras.isNondegCuboid_space_swap hi hL hgL
  have hG : g.map φ = C (φ α) * ((X - C (φ r)) ^ j * (X - C (φ s)) ^ k) := by
    simp only [hgdef, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rw [hG] at hsw
  have h2L : (2:L) ≠ 0 := by rw [← map_ofNat φ 2];exact (map_ne_zero φ).2 h2
  have hprop := hsw.proportional_of_two_root_edge_odd h2L ((map_ne_zero φ).2 hα)
    (fun e => hrs (hφ e))
  rw [← hG] at hprop
  obtain ⟨q, γ₀, β₀, δ₀, hg0, hb0, hc0⟩ := hprop
  have hgne : g.map φ ≠ 0 := by rw [hG]; exact hsw.ne_a
  have hq : q ≠ 0 := by rintro rfl; rw [mul_zero] at hg0; exact hgne hg0
  have hCi : (C i⁻¹ : L[X]) * C i = 1 := by rw [← C_mul, inv_mul_cancel₀ hi0, C_1]
  have hb' : b.map φ = C (i⁻¹ * β₀) * q := by
    rw [C_mul, mul_assoc, ← hb0, ← mul_assoc, hCi, one_mul]
  have hc' : c.map φ = C (i⁻¹ * δ₀) * q := by
    rw [C_mul, mul_assoc, ← hc0, ← mul_assoc, hCi, one_mul]
  have hsq : (a.map φ) ^ 2 = C (γ₀ ^ 2 - (i⁻¹ * β₀) ^ 2 - (i⁻¹ * δ₀) ^ 2) * q ^ 2 := by
    rw [hb', hc', hg0] at hgL
    simp only [C_sub, C_pow]
    linear_combination hgL
  obtain ⟨μ, ha'⟩ := PolyGenusOne.exists_C_mul_of_sq_eq hq hsq
  have hμ : μ ≠ 0 := by
    rintro rfl; rw [C_0, zero_mul] at ha'
    exact (Polynomial.map_ne_zero_iff hφ).mpr h.ne_a ha'
  have hq' : q = C μ⁻¹ * a.map φ := by
    rw [ha', ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ, C_1, one_mul]
  obtain ⟨β', hβ⟩ := exists_C_mul_of_map φ h.ne_a (μ := i⁻¹ * β₀ * μ⁻¹)
    (by rw [hb', hq', ← mul_assoc, ← C_mul])
  obtain ⟨γ', hγ⟩ := exists_C_mul_of_map φ h.ne_a (μ := i⁻¹ * δ₀ * μ⁻¹)
    (by rw [hc', hq', ← mul_assoc, ← C_mul])
  exact ⟨a, 1, β', γ', by rw [C_1, one_mul], hβ, hγ⟩

#print axioms no_relation_odd
#print axioms exists_parallel_of_edge_X_pow_mul_X_sub_one_pow_odd
#print axioms exists_parallel_of_two_root_edge_odd
end PerfectCuboid.PolyTwoRootGeneral
#print axioms PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_two_root_edge_odd
#print axioms PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_splits_roots_card_le_two_odd
#print axioms PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_roots_card_le_two_odd
#print axioms PerfectCuboid.PolyCharP.IsNondegCuboid.proportional_of_two_root_space_diag_odd
#print axioms PerfectCuboid.PolyCharP.IsCuboid.proportional_of_two_root_edge_odd
