module
public import OActual

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable [Fintype V]

omit [DecidableEq V] in
lemma account (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    bill (unit d) (fun v => G.degree v) univ =
      18*(G.edgeFinset.card:ℤ) - 18*excess G d univ - d*(Fintype.card V:ℤ) := by
  unfold bill unit excess
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← Nat.cast_sum,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,
    sum_const,card_univ,nsmul_eq_mul]
  push_cast; ring

lemma cutoff (hG : G.Connected) (hn : 2 < Fintype.card V)
    {d : ℕ} (hd : 3 ≤ d) (hi : ∃ v, 3 ≤ G.degree v)
    (hl : ∀ x ∈ S, G.degree x ≤ d) (hh : ∀ x ∉ S, d ≤ G.degree x)
    (hk : S.card = G.annihilationNumber + 1) :
    18*G.kDominationNumber 2 ≤ 18*G.annihilationNumber + Fintype.card V + 16 := by
  have hs : G.edgeFinset.card < ∑ v ∈ S, G.degree v := by
    by_contra! he
    have := annihilation_of_subset G he
    omega
  have hp (v : V) (_ : v ∈ univ) :
      (G.degree v - d) + d + (if v ∈ S then G.degree v else 0) =
        G.degree v + (if v ∈ S then d else 0) := by
    by_cases hx : v ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx]
      have := hl v hx
      omega
    · rw [ite_eq_right hx,ite_eq_right hx]
      have := hh v hx
      omega
  have heq := sum_congr rfl hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    hk,G.sum_degrees_eq_twice_card_edges] at heq
  have hb := local_target hG hn hd hi
  rw [account] at hb
  have hu := omit_max G univ
  have ht : (excess G d univ:ℤ) + (Fintype.card V:ℤ)*d + ((∑ v ∈ S, G.degree v):ℕ) =
      2*G.edgeFinset.card + ((G.annihilationNumber:ℤ)+1)*d := by
    unfold excess;exact_mod_cast heq
  have hm : (G.edgeFinset.card:ℤ)+1 ≤ ((∑ v ∈ S, G.degree v):ℕ) := by omega
  have h₁ : (d:ℤ)*((G.kDominationNumber 2:ℤ)+size G (fun v => G.degree v) univ) ≤ d*(Fintype.card V:ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by omega)
  have h₂ : 18*(G.kDominationNumber 2:ℤ) ≤ 18*G.annihilationNumber + Fintype.card V + 16 := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℤ) by omega)
    linarith only [ht,hm,h₁,hb]
  exact_mod_cast h₂

theorem upper (hG : G.Connected) (hn : 1 < Fintype.card V) :
    18*G.kDominationNumber 2 ≤ 18*G.annihilationNumber + Fintype.card V + 16 := by
  by_cases hn' : 2 < Fintype.card V
  · have hsize := omit_max G univ
    by_contra! hf
    obtain ⟨S,hk,hs⟩ := least_degrees G
      (show G.annihilationNumber + 1 ≤ Fintype.card V by omega)
    obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun v => G.degree v) (card_pos.mp (by omega))
    by_cases hd : G.degree x ≤ 2
    · have := low hG hn' hs (fun y hy => (hmax y hy).trans hd) hk
      omega
    have hd' : 3 ≤ G.degree x := by omega
    exact hf.not_ge (cutoff hG hn' hd' ⟨x,hd'⟩ hmax (fun v hv => hs x hx v hv) hk)
  obtain ⟨x⟩ := hG.nonempty
  have hx' : G.degree x ≤ G.edgeFinset.card := by
    have hp (v : V) (_ : v ∈ univ) : 1 ≤ G.degree v := positive hG hn v
    have hsum := sum_le_sum hp
    rw [sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hsum
    have hb := G.degree_lt_card_verts x
    omega
  have h1 := annihilation_of_subset G (S:={x}) (by simpa using hx')
  rw [card_singleton] at h1
  have := omit_max G univ
  omega

end Gap.Order
