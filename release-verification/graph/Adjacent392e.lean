import Graph392

/-! Same published witness, checked against the pinned #392e statement.
No claim of priority: the register reports an earlier #392e submission. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Root392
open SimpleGraph Finset

theorem not_conjecture392e :
    ¬ (∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      (G.kDominationNumber 2 : ℝ) ≤
        G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card) := by
  intro h
  have h' := h (G 3) (connected (by decide)) (by rw [order]; decide)
  change ((G 3).kDominationNumber 2 : ℝ) ≤
    (G 3).matchingNumber + ((G 3).induce (↑(N (A2 3)) : Set (V 3))).matchingNumber +
      (Ad 3).card at h'
  rw [ad_eq (k := 3) (by decide), ← x_eq (k := 3) (by decide)] at h'
  exact failure (k := 3) (by decide) h'

#print axioms Root392.not_conjecture392e
end Root392
