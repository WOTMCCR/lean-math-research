module
public import HCounts

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}


variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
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


lemma bag (s : Multiset ℕ) (h : ∀ d ∈ s, d = 1 ∨ 3 ≤ d) :
    3*s.card ≤ s.sum + 2*s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have hd := h d (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split <;> omega

lemma annihilate (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℕ)
    (h : ∀ v, G.degree v = 1 ∨ 3 ≤ G.degree v)
    (he : G.edgeFinset.card = (univ.filter fun v => G.degree v = 1).card + 3*w)
    (hw : w ≤ (univ.filter fun v => G.degree v = 3).card) :
    G.annihilationNumber = (univ.filter fun v => G.degree v = 1).card + w := by
  classical
  let L := univ.filter fun v => G.degree v = 1
  have hcount : (degreeMultiset G).count 1 = L.card := by
    unfold degreeMultiset L
    rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
    congr 1; ext v; simp [eq_comm]
  change _ = L.card + w
  change _ = L.card + _ at he
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    obtain ⟨hm,hb⟩ := mem_filter.mp hs
    have hsub := Finset.mem_Iic.mp hm
    have hc := Multiset.count_le_of_le 1 hsub
    rw [hcount] at hc
    change s.sum ≤ G.edgeFinset.card at hb
    have hp (d : ℕ) (hd : d ∈ s) : d = 1 ∨ 3 ≤ d := by
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hd)
      exact h v
    have := bag s hp
    omega
  · obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq hw
    have hd : Disjoint L Q := by
      apply Finset.disjoint_left.mpr
      intro v hv hqv
      have : G.degree v = 1 := (mem_filter.mp hv).2
      have : G.degree v = 3 := (mem_filter.mp (hQ hqv)).2
      omega
    have hs : ∑ v ∈ L ∪ Q, G.degree v = L.card + 3*w := by
      rw [sum_union hd,sum_const_nat (m:=1) (fun v hv => (mem_filter.mp hv).2),
        sum_const_nat (m:=3) (fun v hv => (mem_filter.mp (hQ hv)).2)]
      rw [hq,mul_one,Nat.mul_comm w 3]
    have hp := annihilation_of_subset G (S:=L ∪ Q) (hs.trans he.symm).le
    rwa [card_union_of_disjoint hd,hq] at hp

lemma exact_a (P : Input) (k : ℕ) :
    (graph P k).annihilationNumber + 1 = tips P k + 2*tiles P + k := by
  have hc := count_light P k
  have hd := edges P k
  have hh (v : Node P k) : (graph P k).degree v = 1 ∨ 3 ≤ (graph P k).degree v :=
    (weights v).imp And.right And.right
  have ht : 3 ≤ tiles P := by unfold tiles; omega
  have eq : (graph P k).edgeFinset.card = (light P k).card + 3*(2*tiles P+k-1) := by omega
  have he := annihilate (graph P k) _ hh eq (count_cube P k)
  change (graph P k).annihilationNumber = (light P k).card + _ at he
  omega

end HG
