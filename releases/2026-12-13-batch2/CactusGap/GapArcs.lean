module
public import GapTools

@[expose] public section

namespace Gap
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S A B : Finset V} {v : V} {c : ℕ}

def inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

def arcs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, inside G S v

def tips (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.filter (fun v => G.degree v = 1)).card

omit [Fintype V] [DecidableEq V] in
lemma inside_sum (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) :
    inside G U u = ∑ x ∈ U, if G.Adj u x then (1:ℕ) else 0 := by
  simp [inside,sum_boole]

omit [Fintype V] in
lemma inside_insert (G : SimpleGraph V) [DecidableRel G.Adj] (hv : v ∉ S) (x : V) :
    inside G (insert v S) x = (if G.Adj v x then 1 else 0) + inside G S x := by
  rw [inside_sum,sum_insert hv,inside_sum]
  simp only [G.adj_comm x v]

omit [Fintype V] in
lemma arcs_insert (G : SimpleGraph V) [DecidableRel G.Adj] (hv : v ∉ S) :
    arcs G (insert v S) = arcs G S + 2*inside G S v := by
  unfold arcs
  rw [sum_insert hv,inside_insert _ hv]
  simp_rw [inside_insert G hv]
  rw [sum_add_distrib,← inside_sum]
  simp only [G.loopless.irrefl v,ite_false]
  omega

lemma tips_insert (G : SimpleGraph V) [DecidableRel G.Adj] (hv : v ∉ S) :
    tips G (insert v S) = tips G S + if G.degree v = 1 then 1 else 0 := by
  unfold tips
  rw [filter_insert]
  by_cases h : G.degree v = 1
  · simp [h,card_insert_of_notMem,hv]
  · simp [h]

omit [DecidableEq V] in
lemma inside_full (h : ∀ x, G.Adj v x → x ∈ S) :
    inside G S v = G.degree v := by
  have he : S.filter (G.Adj v) = G.neighborFinset v := by
    ext x
    simp only [mem_filter,mem_neighborFinset]
    exact ⟨And.right,fun hx => ⟨h x hx,hx⟩⟩
  rw [inside,he,G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma arcs_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    arcs G univ = 2*G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl (fun v _ => inside_full fun x _ => mem_univ x)

end Gap
