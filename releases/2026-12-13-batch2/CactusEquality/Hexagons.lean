module
public import Sharp

@[expose] public section

namespace Equality.Hexagons
open Finset SimpleGraph Total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def row (i : Fin 11) : Finset (Fin 11) :=
  match i.val with
  | 0 => {1,5,6,10}
  | 1 => {0,2}
  | 2 => {1,3}
  | 3 => {2,4}
  | 4 => {3,5}
  | 5 => {0,4}
  | 6 => {0,7}
  | 7 => {6,8}
  | 8 => {7,9}
  | 9 => {8,10}
  | 10 => {0,9}
  | _ => ∅

def G : SimpleGraph (Fin 11) where
  Adj i j := j ∈ row i
  symm := ⟨show ∀ i j : Fin 11, j ∈ row i → i ∈ row j by decide⟩
  loopless := ⟨show ∀ i : Fin 11, i ∉ row i by decide⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ row i))

lemma connected : G.Connected := by
  have all (v : Fin 11) : G.Reachable 0 v := by
    have h0 : G.Reachable 0 0 := Reachable.refl _
    have h1 : G.Reachable 0 1 := h0.trans (Adj.reachable (by decide))
    have h2 : G.Reachable 0 2 := h1.trans (Adj.reachable (by decide))
    have h3 : G.Reachable 0 3 := h2.trans (Adj.reachable (by decide))
    have h4 : G.Reachable 0 4 := h3.trans (Adj.reachable (by decide))
    have h5 : G.Reachable 0 5 := h4.trans (Adj.reachable (by decide))
    have h6 : G.Reachable 0 6 := h0.trans (Adj.reachable (by decide))
    have h7 : G.Reachable 0 7 := h6.trans (Adj.reachable (by decide))
    have h8 : G.Reachable 0 8 := h7.trans (Adj.reachable (by decide))
    have h9 : G.Reachable 0 9 := h8.trans (Adj.reachable (by decide))
    have h10 : G.Reachable 0 10 := h9.trans (Adj.reachable (by decide))
    have hc : ∀ x : Fin 11, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide
    rcases hc v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact (connected_iff_exists_forall_reachable G).mpr ⟨0,all⟩

lemma degree (v : Fin 11) : G.degree v = (row v).card := by
  have h : G.neighborFinset v = row v := by
    ext x
    exact G.mem_neighborFinset v x
  rw [← G.card_neighborFinset_eq_degree,h]

lemma edges : G.edgeFinset.card = 12 := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree] at h
  have he : (∑ i, (row i).card) = 24 := by decide
  omega

lemma no_leaves : leaves G = ∅ := by
  unfold leaves
  simp_rw [degree]
  decide

lemma annihilation : G.annihilationNumber = 6 := by
  have h := annihilation_edge_bound connected (by decide)
  rw [edges,no_leaves,card_empty] at h
  let S : Finset (Fin 11) := {1,2,3,4,5,6}
  have he : ∑ x ∈ S, G.degree x ≤ G.edgeFinset.card := by
    rw [edges]
    simp_rw [degree]
    decide
  have hl := annihilation_of_subset G he
  have hs : S.card = 6 := by decide
  omega

lemma domination_upper : G.totalDominationNumber ≤ 6 := by
  let D : Finset (Fin 11) := {0,1,2,3,7,8}
  have h : ∀ v, ∃ w ∈ D, G.Adj v w := by decide
  have hc : D.card = 6 := by decide
  exact (domination_le h).trans hc.le

lemma domination_lower : 6 ≤ G.totalDominationNumber := by
  obtain ⟨D,hd,hc⟩ := dom_minimum connected (by decide)
  let w := fun i : Fin 11 => if i ∈ D then (1:ℕ) else 0
  have hw (i : Fin 11) (hi : i ∈ D) : w i = 1 := by simp [w,hi]
  have hsum : ∑ i, w i = G.totalDominationNumber := by
    simp [w,hc]
  have hall : (univ : Finset (Fin 11)) = {0,1,2,3,4,5,6,7,8,9,10} := by decide
  rw [hall] at hsum
  simp [sum_insert] at hsum
  have h0 : 1 ≤ w 1 + w 5 + w 6 + w 10 := by
    obtain ⟨x,hx,ha⟩ := hd 0
    change x ∈ ({1,5,6,10} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [hw _ hx] <;> omega
  have h1 : 1 ≤ w 0 + w 2 := by
    obtain ⟨x,hx,ha⟩ := hd 1
    change x ∈ ({0,2} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h2 : 1 ≤ w 1 + w 3 := by
    obtain ⟨x,hx,ha⟩ := hd 2
    change x ∈ ({1,3} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h3 : 1 ≤ w 2 + w 4 := by
    obtain ⟨x,hx,ha⟩ := hd 3
    change x ∈ ({2,4} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h4 : 1 ≤ w 3 + w 5 := by
    obtain ⟨x,hx,ha⟩ := hd 4
    change x ∈ ({3,5} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h5 : 1 ≤ w 0 + w 4 := by
    obtain ⟨x,hx,ha⟩ := hd 5
    change x ∈ ({0,4} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h6 : 1 ≤ w 0 + w 7 := by
    obtain ⟨x,hx,ha⟩ := hd 6
    change x ∈ ({0,7} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h7 : 1 ≤ w 6 + w 8 := by
    obtain ⟨x,hx,ha⟩ := hd 7
    change x ∈ ({6,8} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h8 : 1 ≤ w 7 + w 9 := by
    obtain ⟨x,hx,ha⟩ := hd 8
    change x ∈ ({7,9} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h9 : 1 ≤ w 8 + w 10 := by
    obtain ⟨x,hx,ha⟩ := hd 9
    change x ∈ ({8,10} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  have h10 : 1 ≤ w 0 + w 9 := by
    obtain ⟨x,hx,ha⟩ := hd 10
    change x ∈ ({0,9} : Finset (Fin 11)) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rw [hw _ hx] <;> omega
  omega

theorem exact_result : G.edgeFinset.card = 12 ∧ G.annihilationNumber = 6 ∧
    G.totalDominationNumber = 6 :=
  ⟨edges,annihilation,le_antisymm domination_upper domination_lower⟩

end Equality.Hexagons
