module
public import ESpectrum
public import EMarkedEnd

@[expose] public section

namespace ExactGap
open SimpleGraph Finset

/-- A one-unit downward jump at 21, 39, 57, ... . -/
theorem order_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber +
      ((Fintype.card V+16)/18 - if 21 ≤ Fintype.card V ∧ Fintype.card V%18=3 then 1 else 0) :=
  Gap.Order.final_bound hG hn

/-- An actual connected graph at every exact order, not just an upper budget. -/
theorem order_maximum (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.kDominationNumber 2 =
        G.annihilationNumber + ((n+16)/18 - if 21 ≤ n ∧ n%18=3 then 1 else 0) :=
  Gap.Order.optimum n hn

/-- The sparsest witness at each permitted positive gap has exactly the requested gap. -/
theorem sparsest_witness (n r : ℕ) (hn : 18*r+2 ≤ n) (hs : r = 0 ∨ n ≠ 18*r+3) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card+1 = n+3*r+
        (if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n=18*r+4) then 1 else 0) ∧
      G.kDominationNumber 2 = G.annihilationNumber+1+r :=
  Gap.Order.witness n r ⟨hn,hs⟩

/-- Sharp joint edge and cycle-rank budgets at fixed order. -/
theorem fixed_budget_iff (n M C r : ℕ) (hn : 2 ≤ n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card ≤ M ∧ G.edgeFinset.card+1-n ≤ C ∧
      G.annihilationNumber+1+r ≤ G.kDominationNumber 2) ↔
    (18*r+2 ≤ n ∧ (r = 0 ∨ n ≠ 18*r+3)) ∧
    n+3*r+(if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n=18*r+4) then 1 else 0) ≤ M+1 ∧
    3*r+(if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n=18*r+4) then 1 else 0) ≤ C :=
  Gap.Order.landscape n M C r hn

/-- Complete characterization at the minimum order and exclusion at the next order. -/
theorem minimal_graphs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (r : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ Fintype.card V) (ho : Fintype.card V ≤ 18*r+3) :
    G.annihilationNumber+1+r ≤ G.kDominationNumber 2 ↔
    Fintype.card V = 18*r+2 ∧
    ∃ P : Finset (Finset V), P.card = 3*r ∧
      (∀ A ∈ P, A.card = 4 ∧ ∀ v ∈ A,
        G.degree v = 3 ∧ (A.filter (G.Adj v)).card = 2) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ v, (∀ A ∈ P, v ∉ A) → G.degree v = 1) :=
  Gap.Order.Three.threshold hG hr hn ho

/-- The marked potential cannot be three. Exact equality is characterized by squares. -/
theorem marked_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (k : V → ℕ) (hk : ∀ v, G.degree v ≤ k v) :
    (∀ U : Finset V, (∀ v ∈ U, (U.filter (G.Adj v)).card + 2 ≤ k v) →
      4*G.edgeFinset.card + 18*U.card + 3 ≤
      14*(univ.filter (fun v => 3 ≤ k v)).card +
      9*(univ.filter (fun v => k v = 2)).card +
      4*(univ.filter (fun v => k v ≤ 1)).card) ↔
    (∃ P : Finset (Finset V), G.edgeFinset.card+1 = Fintype.card V+P.card ∧
      (∀ A ∈ P, A.card = 4 ∧ ∀ v ∈ A, k v = 3 ∧ (A.filter (G.Adj v)).card = 2) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ v, (∀ A ∈ P, v ∉ A) → k v ≤ 1)) :=
  Gap.Order.Three.equality hG hk

end ExactGap
