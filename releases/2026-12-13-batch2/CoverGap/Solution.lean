module
public import CMsg

@[expose] public section


namespace CoverGap
open Finset SimpleGraph SG SG.Board

/-- The path/ring board has a completely known dissociation number. -/
theorem capacity (B : Board) :
    Fintype.card B.Place = B.order ∧ B.core.edgeFinset.card = B.size ∧
    (∀ x, B.core.degree x ≤ 3) ∧ best B.core (B.load + B.alpha) := by
  exact ⟨card_order B,card_size B,subcubic,diss_exact B⟩

/-- Both graph invariants after completion by leaves, with no divisibility hypothesis. -/
theorem transfer (B : Board) :
    B.out.kDominationNumber 2 + (B.load + B.alpha) =
      Fintype.card (Fringe B.core) + B.order ∧
    B.out.annihilationNumber = Fintype.card (Fringe B.core) + B.size / 3 ∧
    3*B.order + B.m = 3*B.load + B.size + 2*B.n + B.t := by
  have hg := exact_g subcubic (diss_exact B)
  have ha := exact_a (J:=B.core) subcubic
  rw [card_order] at hg
  rw [card_size] at ha
  exact ⟨hg,ha,balance B⟩

/-- A calibration by source order gives an exact-value and a threshold reduction. -/
theorem recognition (B : Board) (k : ℕ) (ht : B.n = 3*k+3) :
    B.out.kDominationNumber 2 + B.alpha = B.out.annihilationNumber + 1 + k ∧
    (B.out.kDominationNumber 2 ≤ B.out.annihilationNumber + 1 ↔ k ≤ B.alpha) ∧
    (B.out.kDominationNumber 2 = B.out.annihilationNumber + 1 ↔ k = B.alpha) := by
  obtain ⟨hg,ha,hb⟩ := transfer B
  have hsum : B.t+B.n=B.m := by
    unfold Board.t Board.m
    rw [← Nat.mul_succ]
    exact congrArg (B.n * ·) (Nat.sub_add_cancel B.positive)
  omega

/-- The output is bipartite of degrees one or three; connected inputs stay connected. -/
theorem shape (B : Board) :
    bip B.out ∧ (∀ x, B.out.degree x = 1 ∨ B.out.degree x = 3) ∧
    (B.src.Connected → B.out.Connected) ∧
    Fintype.card (Fringe B.core) = 3*B.order-2*B.size ∧
    B.out.edgeFinset.card = Fintype.card (Fringe B.core) + B.size := by
  refine ⟨full_colors (colors B),cubes subcubic,fun hc => full_connected (core_connected hc),
    leaf_count B,?_⟩
  rw [← card_size]
  exact m_complete subcubic

/-- All anonymous multiset recursions have the same state multiset on any rewiring
by fixed-point-free permutations of the same sheets. -/
theorem indistinguishable (B : Board) (p : Fin B.d → Equiv.Perm (Fin B.n))
    (hp : ∀ a x, x ≠ p a x) :
    blind B.out (B.changeMap p hp).out := by
  exact Lift.concealed B p hp

/-- Strong girth statement: every nonempty induced subgraph of minimum degree at
least two has at least 6R-2 vertices. A cycle's vertex set is such a set. -/
theorem girth (B : Board) (U : Finset (Full B.core)) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, B.out.Adj x y ∧ B.out.Adj x z ∧ y ≠ z) :
    6*B.R-2 ≤ U.card := by
  exact high_girth h hn

end CoverGap
