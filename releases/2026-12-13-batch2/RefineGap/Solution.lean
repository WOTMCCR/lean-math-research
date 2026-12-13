module
public import WRange

@[expose] public section

namespace RefineGap
open Finset SimpleGraph HG HG.Mask WG

/-- Every source graph admits indexed points and rows of this exact form. -/
theorem coding {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ P, encodes G P := by
  exact exists_code G

/-- Uniform frequencies, row sizes, dimensions and exact hitting number. -/
theorem balance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {P : Input} (h : encodes G P) :
    P.n = n+n*n*3 ∧ P.m = n*n*(3*n+1) ∧
    (∀ j, (P.line j).card = 2) ∧
    (∀ w, (univ.filter fun j => w ∈ P.line j).card = 2*n) ∧
    tau P + width G = n+n*n*2 := by
  refine ⟨code_n h,?_,proper h,?_,transform hn h⟩
  · rw [code_m h,show (n-1)*3+4 = 3*n+1 by omega]
  · intro w
    simpa [atPoint,lineP] using frequency h hn 0 w

/-- A connected, bipartite, 2-degenerate graph of radius at most four. -/
theorem shape {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P : Input} (h : encodes G P) (k : ℕ) :
    (graph P k).Connected ∧ bipartite (graph P k) ∧ centered (graph P k) Node.hub ∧
    sparse (graph P k) := by
  exact ⟨conn _ _,colors _ _,center _ _,degen k (proper h)⟩

/-- Both comparisons for the same finite reduction, without directed subtraction. -/
theorem recognition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {P : Input} (h : encodes G P) (r : ℕ) (hr : r ≤ n) :
    let J := graph P (n+n*n*2-r)
    J.kDominationNumber 2 + width G = J.annihilationNumber + 1 + r ∧
    (J.kDominationNumber 2 ≤ J.annihilationNumber + 1 ↔ r ≤ width G) ∧
    (J.kDominationNumber 2 = J.annihilationNumber + 1 ↔ r = width G) := by
  dsimp only
  rw [exact_g,exact_a]
  have := transform hn h
  omega

/-- Uniform initial state; arbitrary multiset-dependent updates at every round. -/
theorem indistinguishable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hn : 2 ≤ n) {P Q : Input} (h : encodes G P)
    (f : encodes H Q) (k : ℕ) :
    blind (graph P k) (graph Q k) := by
  exact invisible H h f hn k

/-- A full interval of linearly many values inside one message-equivalence class. -/
theorem interval (t k : ℕ) :
    ∃ P : Fin (t+1) → Input,
      (∀ i j, blind (graph (P i) k) (graph (P j) k)) ∧
      ∀ i, let J := graph (P i) k
           Fintype.card (Node (P i) k) = 156*t + 9*k + 24 ∧
           J.edgeFinset.card = 180*t + 9*k + 26 ∧
           J.Connected ∧ bipartite J ∧ centered J Node.hub ∧ sparse J ∧
           J.annihilationNumber = 108*t + 7*k + 16 ∧
           J.kDominationNumber 2 = 111*t + 6*k + 17 + i.val := by
  exact WG.Six.spectrum t k

end RefineGap
