import Mobius

/-! Distinct projective zeros; Option.none represents the point at infinity. -/
open Polynomial
namespace PerfectCuboid.Projective
open PolyCharP
variable {K : Type*} [Field K] {a b c g : K[X]} {D : ℕ}

noncomputable def points [DecidableEq K] (D : ℕ) (p : K[X]) : Finset (Option K) :=
  let t := p.roots.toFinset.image some
  if p.natDegree < D then insert none t else t

lemma points_card [DecidableEq K] (D : ℕ) (p : K[X]) :
    (points D p).card =
      p.roots.toFinset.card + if p.natDegree < D then 1 else 0 := by
  have hi : Function.Injective (some : K → Option K) := by intro u v;exact Option.some.inj
  have hn : none ∉ p.roots.toFinset.image some := by simp
  unfold points
  dsimp only
  split
  · rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hi]
  · rw [Finset.card_image_of_injective _ hi, add_zero]

lemma pair_multiple (hp : Proportional a b c) (ha : a ≠ 0) : ∃ μ : K, b = C μ * a := by
  obtain ⟨q,α,β,γ,ea,eb,_⟩ := hp
  have hα : α ≠ 0 := by rintro rfl;rw [C_0,zero_mul] at ea;exact ha ea
  exact ⟨β / α, by rw [eb,ea,← mul_assoc,← C_mul,div_mul_cancel₀ _ hα]⟩

lemma rotated (h : IsNondegCuboid a b c) : IsNondegCuboid b c a :=
  ⟨h.toIsCuboid.swap_ab.swap_bc, h.ne_bc, by rw [add_comm];exact h.ne_ab,
    by rw [add_comm];exact h.ne_ac,by rw [add_comm (b ^ 2 + c ^ 2),← add_assoc];exact h.ne_abc⟩

lemma rot_prop (h : ¬ Proportional a b c) : ¬ Proportional b c a := by
  rintro ⟨q,β,γ,α,hb,hc,ha⟩
  exact h ⟨q,α,β,γ,ha,hb,hc⟩

lemma space_swap_prop (h2 : (2:K) ≠ 0) (h : IsNondegCuboid a b c) (hp : ¬ Proportional a b c)
    {i : K} (hi : i ≠ 0) : ¬ Proportional g (C i * b) (C i * c) := by
  intro e
  obtain ⟨q,α,β,γ,hg,hb,hc⟩ := e
  have ht : Proportional (C i * b) (C i * c) g := ⟨q,β,γ,α,hb,hc,hg⟩
  obtain ⟨μ,hm⟩ := pair_multiple ht (mul_ne_zero (C_ne_zero.mpr hi) h.ne_b)
  apply hp
  apply h.toIsCuboid.proportional_of_two_edges h2
  exact .inr (.inr ⟨μ, mul_left_cancel₀ (C_ne_zero.mpr hi) (by rw [hm, mul_left_comm])⟩)

section Closed
variable [IsAlgClosed K] [DecidableEq K]

theorem edge_four (h2 : (2 : K) ≠ 0) (h : IsNondegCuboid a b c) (hp : ¬ Proportional a b c)
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (hc : c.natDegree ≤ D) :
    4 ≤ (points D a).card := by
  have hthree : 3 ≤ a.roots.toFinset.card := by
    by_contra! hk
    exact hp (h.proportional_of_roots_card_le_two_odd h2 (by omega))
  rw [points_card]
  split
  · omega
  · rename_i hle
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < a.roots.toFinset.card from by omega)
    have he : a.natDegree = D := by omega
    have ht := reflected (translated h r)
      ((translated_degree a r).le.trans ha) ((translated_degree b r).le.trans hb)
      ((translated_degree c r).le.trans hc)
    have hd := roots_bound h.ne_a he hr
    by_contra! hsmall
    apply hp
    exact translated_prop r (reflected_prop (ht.proportional_of_roots_card_le_two_odd h2 (by omega)))

theorem four_each (h2 : (2 : K) ≠ 0) (h : IsNondegCuboid a b c) (hp : ¬ Proportional a b c)
    (hg : a^2 + b^2 + c^2 = g^2)
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (hc : c.natDegree ≤ D) :
    4 ≤ (points D a).card ∧ 4 ≤ (points D b).card ∧
    4 ≤ (points D c).card ∧ 4 ≤ (points D g).card := by
  have hgd : g.natDegree ≤ D := bound_of_sq (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (squared_bound ha) (squared_bound hb)) (squared_bound hc)) hg
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) two_pos
  have hi0 : i ≠ 0 := by rintro rfl;norm_num at hi
  exact ⟨edge_four h2 h hp ha hb hc,
    edge_four h2 (rotated h) (rot_prop hp) hb hc ha,
    edge_four h2 (rotated (rotated h)) (rot_prop (rot_prop hp)) hc ha hb,
    edge_four h2 (PolyPythagoras.isNondegCuboid_space_swap hi h hg)
      (space_swap_prop h2 h hp hi0) hgd (by rw [natDegree_C_mul hi0];exact hb)
        (by rw [natDegree_C_mul hi0];exact hc)⟩
end Closed

lemma map_prop {L : Type*} [Field L] (φ : K →+* L)
    (h2 : (2 : K) ≠ 0) (h : IsNondegCuboid a b c) (hp : ¬ Proportional a b c) :
    ¬ Proportional (a.map φ) (b.map φ) (c.map φ) := by
  intro hm
  obtain ⟨_,he⟩ := pair_multiple hm ((Polynomial.map_ne_zero_iff φ.injective).mpr h.ne_a)
  exact hp (h.toIsCuboid.proportional_of_two_edges h2
    (.inl (PolyTwoRootGeneral.exists_C_mul_of_map φ h.ne_a he)))

noncomputable def geometric (D : ℕ) (p : K[X]) : Finset (Option (AlgebraicClosure K)) := by
  classical
  exact points D (p.map (algebraMap K (AlgebraicClosure K)))

theorem geometric_four (h2 : (2 : K) ≠ 0) (h : IsNondegCuboid a b c)
    (hp : ¬ Proportional a b c) (hg : a^2 + b^2 + c^2 = g^2) :
    let d := max (max a.natDegree b.natDegree) c.natDegree
    4 ≤ (geometric d a).card ∧ 4 ≤ (geometric d b).card ∧
    4 ≤ (geometric d c).card ∧ 4 ≤ (geometric d g).card := by
  classical
  let φ := algebraMap K (AlgebraicClosure K)
  have h2L : (2:AlgebraicClosure K) ≠ 0 := by rw [← map_ofNat φ 2];exact (map_ne_zero φ).2 h2
  have hg' : (a.map φ)^2 + (b.map φ)^2 + (c.map φ)^2 = (g.map φ)^2 := by
    simpa only [Polynomial.map_add, Polynomial.map_pow] using congrArg (Polynomial.map φ) hg
  dsimp only [geometric]
  exact four_each h2L (PolyTwoRootGeneral.isNondegCuboid_map φ h) (map_prop φ h2 h hp) hg'
    (by rw [natDegree_map_eq_of_injective φ.injective];omega)
    (by rw [natDegree_map_eq_of_injective φ.injective];omega)
    (by rw [natDegree_map_eq_of_injective φ.injective];omega)

#print axioms points_card
#print axioms edge_four
#print axioms four_each
#print axioms geometric_four
end PerfectCuboid.Projective
