module
public import EPad
public import ERank

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def pathFour : SimpleGraph (Fin 4) where
  Adj v w := v.val+1 = w.val ∨ w.val+1 = v.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel pathFour.Adj := fun _ _ => by unfold pathFour;dsimp;infer_instance

lemma path_four :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 3 ∧ G.kDominationNumber 2 = G.annihilationNumber+1 := by
  have hG : pathFour.Connected := by
    refine pathFour.connected_iff_exists_forall_reachable.mpr ⟨0,?_⟩
    intro v
    have hh : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
    have h₁ : pathFour.Adj 0 1 := by decide
    have h₂ : pathFour.Adj 1 2 := by decide
    have h₃ : pathFour.Adj 2 3 := by decide
    rcases hh v with rfl|rfl|rfl|rfl
    · rfl
    · exact h₁.reachable
    · exact h₁.reachable.trans h₂.reachable
    · exact (h₁.reachable.trans h₂.reachable).trans h₃.reachable
  have he : pathFour.edgeFinset.card = 3 := by decide +kernel
  have ha : pathFour.annihilationNumber ≤ 2 := by decide +kernel
  have hmin : {k | ∃ D : Finset (Fin 4), pathFour.IsKDominating 2 D ∧ D.card = k}.Nonempty :=
    ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,hcard⟩ := Nat.sInf_mem hmin
  change D.card = pathFour.kDominationNumber 2 at hcard
  have hl : ∀ U : Finset (Fin 4), pathFour.IsKDominating 2 U → 3 ≤ U.card := by decide +kernel
  have hu := Gap.upper hG (by rw [Fintype.card_fin];decide)
  rw [he,Fintype.card_fin] at hu
  have := hl D hD
  exact ⟨pathFour,inferInstance,hG,he,by omega⟩

variable [Fintype V]

lemma tiny_edges (hG : G.Connected) (hn : Fintype.card V = 3)
    (hg : G.annihilationNumber+1 ≤ G.kDominationNumber 2) :
    3 ≤ G.edgeFinset.card := by
  obtain ⟨x,hx⟩ := high_vertex hG (by omega)
  by_contra! h
  have h0 : ∑ v ∈ univ.erase x, G.degree v ≤ G.edgeFinset.card := by
    have hh := add_sum_erase univ (fun v => G.degree v) (mem_univ x)
    rw [sum_degrees_eq_twice_card_edges] at hh
    omega
  have ha := annihilation_of_subset G h0
  rw [card_erase_of_mem (mem_univ _),card_univ] at ha
  have hf : Fits G (fun v => G.degree v) {x} := by
    intro v hv
    rw [mem_singleton.mp hv,inside_self]
    exact hx
  have := hf.le_size (subset_univ _)
  rw [card_singleton] at this
  have := omit_max G univ
  omega

end Gap.Order
