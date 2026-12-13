module
public import HBalance
public import HCounts

@[expose] public section
namespace HG.Mask
open Finset SimpleGraph

variable {n : ℕ} {L : Labels n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


def size (n : ℕ) : ℕ := n + 4 + (2+n*n*2)*2 + 3

lemma fixed (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    tiles (encode L G) = size n := by
  unfold tiles inc size
  rw [sum_const_nat (m:=2) (fun j _ => exactly_two L G j),card_univ,Fintype.card_fin]

lemma total_test (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (f : ℕ → ℕ) :
    (∑ v, f ((graph (encode L G) k).degree v)) =
      f (2+(n+4+3*k)+size n) + f 1 + f 1 +
      (∑ u : Fin (n+4) ⊕ Fin (3*k), (f (3+(atPoint (P:=encode L G) (k:=k) u).card)+f 1+f 1)) +
      (2+n*n*2)*(f 3+f 1) + size n*(f 3+f 3+f 3+f 3+f 1+f 1+f 1) := by
  rw [total]
  have h (j : Fin (2+n*n*2)) : ((pair G (L.ix.symm j)).image L.pt).card = 2 := exactly_two L G j
  simp only [degree,wt,h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,fixed]

lemma count_degrees {V : Type} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) :
    (degreeMultiset J).count d = ∑ v, if J.degree v = d then 1 else 0 := by
  unfold degreeMultiset
  rw [Multiset.count_map,← Finset.filter_val,Finset.card_val,ind_card]
  congr 1; ext u; simp [eq_comm]

lemma same_degrees (L : Labels n) (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) :
    (graph (encode L G) k).degreeMultiset = (graph (encode L H) k).degreeMultiset := by
  apply Multiset.ext.mpr
  intro d
  let f := fun b : ℕ => if b = d then 1 else 0
  rw [count_degrees,count_degrees]
  change (∑ v, f ((graph (encode L G) k).degree v)) = (∑ v, f ((graph (encode L H) k).degree v))
  rw [total_test,total_test]
  simp only [c_eq L G H k]

end HG.Mask
