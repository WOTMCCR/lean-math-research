module
public import CactusBridge
public import TreeCode

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U : Finset V}

/-- A description with only local tree labels, simple cycles and leaf
replacement. It does not mention either optimization invariant. -/
inductive CactusForm (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
| tree {U : Finset V} (hj : Joined G U) (ha : ∀ C : Ring G, ¬C.verts ⊆ U)
    (P : Finset V) (hp : LeafCode G U P) : CactusForm G U
| cycle {U : Finset V} (C : Ring G) (h : C.verts = U) (hl : C.n % 4 ≠ 0) : CactusForm G U
| attach {U : Finset V} (C : Ring G) (ht : C.terminal U) (hl : C.n % 4 = 2)
    (rec : CactusForm G (C.prune U)) : CactusForm G U

lemma Reduction.form (h : Reduction G U) (hn : 1 < U.card) : CactusForm G U := by
  induction h with
  | tree h =>
    obtain ⟨P,hp⟩ := (tree_code_equivalence h.1 h.2.1 hn).mp h
    exact .tree h.1 h.2.1 P hp
  | cycle C he hl => exact .cycle C he hl
  | attach C ht hl _ ih =>
    exact .attach C ht hl (ih (lt_trans (by decide) (Ring.prune_three ht)))

lemma CactusForm.reduction (h : CactusForm G U) : Reduction G U := by
  induction h with
  | tree hj ha P hp =>
    refine .tree ⟨hj,ha,?_⟩
    intro D hD
    have := code_lower hp hD
    have := code_size hp
    omega
  | cycle C he hl => exact .cycle C he hl
  | attach C ht hl _ ih => exact .attach C ht hl ih

/-- Bujtás–Jakovac, Ars Math. Contemp. 16 (2019), Problem 5.1.
A connected nontrivial cactus is sharp precisely for the given local forms. -/
theorem cactus_iff [Fintype V] (hG : G.Connected)
    (hn : 1 < Fintype.card V) (hc : EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ CactusForm G univ := by
  rw [cactus_classification hG hn hc]
  exact ⟨fun h => h.form (by rwa [card_univ]),CactusForm.reduction⟩

end Equality
