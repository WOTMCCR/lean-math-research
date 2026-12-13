module
public import GapCap
public import GapColor

@[expose] public section
namespace Gap
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


lemma Color.free {U : Finset V} (h : Color G U) :
    G.kDominationNumber 2 + U.card ≤ Fintype.card V := by
  apply omit_le
  intro v hv
  rw [inside_full (fun y a => mem_sdiff.mpr ⟨mem_univ _,fun hy => h.2 v hv y hy a⟩)]
  exact h.1 v hv

theorem edge_bound (hG : G.Connected) (hn : 1 < Fintype.card V) :
    2*G.kDominationNumber 2 ≤ G.edgeFinset.card + (leaves G).card + 1 := by
  obtain ⟨A,B,_,_,_,ha,hb,h⟩ := paired_all hG hn
  rw [arcs_univ,card_univ] at h
  have h' : tips G univ = (leaves G).card := rfl
  have := ha.free
  have := hb.free
  omega

lemma low (hG : G.Connected) (hn : 2 < Fintype.card V)
    {S : Finset V} (hs : ∀ x ∈ S, ∀ y ∉ S, G.degree x ≤ G.degree y)
    (hl : ∀ x ∈ S, G.degree x ≤ 2) (hk : S.card = G.annihilationNumber + 1) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 := by
  by_contra! hb
  have he := edge_bound hG (by omega)
  have h1 := small_degrees hG hn hs hl (by omega)
  have h2 := annihilation_of_subset G h1
  omega

lemma high (hG : G.Connected)
    {S : Finset V} {d : ℕ} (hd : 3 ≤ d)
    (hl : ∀ x ∈ S, G.degree x ≤ d) (hh : ∀ x ∉ S, d ≤ G.degree x)
    (hk : S.card = G.annihilationNumber + 1) :
    d * G.kDominationNumber 2 + Fintype.card V ≤
      d * (G.annihilationNumber + 1) + G.edgeFinset.card + 1 := by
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
  have hc := cap_bound (d:=d) hG (by omega)
  unfold excess at hc
  rw [Nat.mul_comm d (Fintype.card V)] at hc
  rw [Nat.mul_comm d (G.annihilationNumber+1)]
  omega

theorem upper (hG : G.Connected) (hn : 1 < Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 +
      (G.edgeFinset.card + 1 - Fintype.card V) / 3 := by
  have hsize : G.kDominationNumber 2 ≤ Fintype.card V := by
    have ha : G.IsKDominating 2 univ := by simp [SimpleGraph.IsKDominating]
    simpa using (show G.kDominationNumber 2 ≤ (univ : Finset V).card from Nat.sInf_le ⟨_,ha,rfl⟩)
  by_contra! hf
  obtain ⟨S,hk,hs⟩ := least_degrees G
    (show G.annihilationNumber + 1 ≤ Fintype.card V by omega)
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun v => G.degree v) (card_pos.mp (by omega))
  by_cases hd : G.degree x ≤ 2
  · by_cases hn' : 2 < Fintype.card V
    · have := low hG hn' hs (fun y hy => (hmax y hy).trans hd) hk
      omega
    · have h0 : 1 ≤ G.annihilationNumber := by
        have hx' : G.degree x ≤ G.edgeFinset.card := by
          have hp (v : V) (_ : v ∈ univ) : 1 ≤ G.degree v := positive hG hn v
          have hsum := sum_le_sum hp
          rw [sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hsum
          have hb := G.degree_lt_card_verts x
          omega
        have h1 := annihilation_of_subset G (S:={x}) (by simpa using hx')
        simpa using h1
      omega
  · have hd' : 3 ≤ G.degree x := by omega
    have h₁ := high hG hd' hmax (fun v hv => hs x hx v hv) hk
    have h₂ := Nat.mul_le_mul_right (G.kDominationNumber 2 - (G.annihilationNumber+1)) hd'
    rw [Nat.mul_sub,Nat.mul_sub] at h₂
    omega

end Gap
