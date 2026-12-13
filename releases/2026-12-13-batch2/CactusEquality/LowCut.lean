module
public import Frontiers

@[expose] public section

namespace Total
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma annihilation_of_subset (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (h : ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card) :
    S.card ≤ G.annihilationNumber := by
  let M := S.val.map (fun v => G.degree v)
  have hm : M ∈ (Finset.Iic (degreeMultiset G)).filter
      (fun t => Multiset.sum t ≤ G.edgeFinset.card) := by
    refine mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_,?_⟩
    · exact Multiset.map_le_map (val_le_iff.mpr (subset_univ S))
    · rw [sum_eq_multiset_sum] at h
      exact h
  have hc : Multiset.card M = S.card := by simp [M]
  rw [← hc]
  exact Finset.le_sup (f:=Multiset.card) hm

lemma least_degrees (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ ∀ x ∈ S, ∀ y ∉ S, G.degree x ≤ G.degree y := by
  let f := fun S : Finset V => ∑ v ∈ S, G.degree v
  obtain ⟨S,hS,hm⟩ := exists_min_image (univ.powersetCard k) f
    (powersetCard_nonempty.mpr (by simpa using hk))
  have hc := (mem_powersetCard.mp hS).2
  refine ⟨S,hc,?_⟩
  intro x hx y hy
  have he : y ∉ S.erase x := fun h => hy (mem_erase.mp h).2
  have hc' : (insert y (S.erase x)).card = k := by
    rw [card_insert_of_notMem he,card_erase_of_mem hx]
    have : 0 < S.card := card_pos.mpr ⟨x,hx⟩
    omega
  have ha := hm (insert y (S.erase x)) (mem_powersetCard.mpr ⟨subset_univ _,hc'⟩)
  dsimp [f] at ha
  rw [sum_insert he] at ha
  have heq := add_sum_erase S (fun v => G.degree v) hx
  omega

omit [DecidableEq V] in
lemma count_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∑ v, inside G U v = ∑ v ∈ U, G.degree v := by
  simp_rw [inside_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he (v : V) : (if G.Adj v x then (1:ℕ) else 0) = if G.Adj x v then 1 else 0 := by
    simp only [G.adj_comm x v]
  simp_rw [he]
  rw [← inside_sum]
  exact inside_full fun v _ => mem_univ _

lemma leaves_le_edges (hG : G.Connected) (hn : 2 < Fintype.card V) :
    (leaves G).card ≤ G.edgeFinset.card := by
  let L := leaves G
  have hl (v : V) : v ∈ L ↔ G.degree v = 1 := by simp [L,leaves]
  have hsum : ∑ v, inside G L v = L.card := by
    rw [count_neighbors,sum_const_nat (m:=1) (fun v hv => (hl v).mp hv),mul_one]
  have hpoint (v : V) (_ : v ∈ univ) :
      inside G L v + (if v ∈ L then 1 else 0) ≤ G.degree v := by
    by_cases hv : v ∈ L
    · have he : L.filter (G.Adj v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx,ha⟩ := mem_filter.mp hx
        have h₂ := no_double_leaf hG hn ha ((hl v).mp hv)
        have := (hl x).mp hx
        omega
      simp [inside,he,hv,(hl v).mp hv]
    · have hsub : L.filter (G.Adj v) ⊆ G.neighborFinset v :=
        fun x hx => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2
      simpa [inside,hv] using card_le_card hsub
  have hle := sum_le_sum hpoint
  rw [sum_add_distrib,hsum,sum_boole,filter_mem_eq_inter,univ_inter,
    G.sum_degrees_eq_twice_card_edges] at hle
  simp only [Nat.cast_id] at hle
  change L.card ≤ _
  omega

lemma small_degrees (hG : G.Connected) (hn : 2 < Fintype.card V) {S : Finset V}
    (hs : ∀ x ∈ S, ∀ y ∉ S, G.degree x ≤ G.degree y)
    (hlow : ∀ x ∈ S, G.degree x ≤ 2)
    (hbound : 2*S.card ≤ G.edgeFinset.card + (leaves G).card) :
    ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card := by
  by_cases h : leaves G ⊆ S
  · have hle : (∑ v ∈ S, (G.degree v + if v ∈ leaves G then 1 else 0)) ≤
        ∑ _v ∈ S, (2:ℕ) := by
      apply sum_le_sum
      intro v hv
      have := hlow v hv
      split
      next hw =>
        have : G.degree v = 1 := (mem_filter.mp hw).2
        omega
      next => omega
    rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr h] at hle
    simp only [Nat.cast_id,sum_const,smul_eq_mul] at hle
    omega
  · obtain ⟨y,hy,hy'⟩ := not_subset.mp h
    have hd := (mem_filter.mp hy).2
    have hone (x : V) (hx : x ∈ S) : G.degree x = 1 := by
      have := hs x hx y hy'
      have := positive hG (by omega) x
      omega
    have hsub : S ⊆ leaves G := fun x hx => mem_filter.mpr ⟨mem_univ _,hone x hx⟩
    rw [sum_const_nat hone,mul_one]
    exact (card_le_card hsub).trans (leaves_le_edges hG hn)

end Total
