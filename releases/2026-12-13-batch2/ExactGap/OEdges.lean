module
public import GapUpper

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def edgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, inside G B x

omit [DecidableEq V] in
lemma edges_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgesBetween G A B = edgesBetween G B A := by
  unfold edgesBetween
  simp_rw [inside_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

lemma inside_union (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint A B) (x : V) :
    inside G (A ∪ B) x = inside G A x + inside G B x := by
  rw [inside_sum,sum_union h,← inside_sum,← inside_sum]

lemma inside_split (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ S) (x : V) :
    inside G A x + inside G (S \ A) x = inside G S x := by
  rw [← inside_union _ disjoint_sdiff_self_right,union_sdiff_of_subset h]

lemma edges_union (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint A B) (U : Finset V) :
    edgesBetween G (A ∪ B) U = edgesBetween G A U + edgesBetween G B U :=
  sum_union h

lemma edges_union_right (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint A B) (U : Finset V) :
    edgesBetween G U (A ∪ B) = edgesBetween G U A + edgesBetween G U B := by
  rw [edges_comm,edges_union _ h,edges_comm G A,edges_comm G B]

lemma arcs_union (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint A B) :
    arcs G (A ∪ B) = arcs G A + arcs G B + 2*edgesBetween G A B := by
  change edgesBetween G (A ∪ B) (A ∪ B) = _
  rw [edges_union _ h,edges_union_right _ h,edges_union_right _ h,edges_comm G B A]
  change arcs G A + _ + (_ + arcs G B) = _
  omega

lemma edges_split (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ S) :
    edgesBetween G A S = arcs G A + edgesBetween G A (S \ A) := by
  nth_rw 1 [← union_sdiff_of_subset h]
  exact edges_union_right _ disjoint_sdiff_self_right _

lemma arcs_split (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ S) :
    arcs G S = arcs G A + arcs G (S \ A) + 2*edgesBetween G A (S \ A) := by
  nth_rw 1 [← union_sdiff_of_subset h]
  exact arcs_union _ disjoint_sdiff_self_right

omit [DecidableEq V] in
lemma inside_pos_iff : 0 < inside G S x ↔ ∃ v ∈ S, G.Adj x v := by
  rw [inside,card_pos,filter_nonempty_iff]

omit [DecidableEq V] in
lemma inside_of_all (h : ∀ v ∈ S, G.Adj x v) : inside G S x = S.card :=
  congrArg card (filter_true_of_mem h)

omit [DecidableEq V] in
lemma inside_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    inside G S x ≤ S.card := card_filter_le _ _

omit [DecidableEq V] in
lemma inside_absent (h : ∀ v ∈ S, ¬G.Adj x v) : inside G S x = 0 := by
  by_contra! hne
  obtain ⟨v,hv,a⟩ := inside_pos_iff.mp (Nat.pos_of_ne_zero hne)
  exact h v hv a

omit [DecidableEq V] in
lemma edges_zero (h : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) : edgesBetween G A B = 0 :=
  sum_eq_zero fun x hx => inside_absent (h x hx)

omit [DecidableEq V] in
lemma edges_pos : 0 < edgesBetween G A B ↔ ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  constructor
  · contrapose!
    intro h
    exact le_of_eq (edges_zero h)
  · rintro ⟨x,hx,y,hy,a⟩
    exact (inside_pos_iff.mpr ⟨y,hy,a⟩).trans_le (single_le_sum (f:=inside G B) (fun _ _ => Nat.zero_le _) hx)

omit [DecidableEq V] in
lemma edge_at (hx : x ∈ A) : inside G B x ≤ edgesBetween G A B :=
  single_le_sum (f:=inside G B) (fun _ _ => Nat.zero_le _) hx

omit [DecidableEq V] in
lemma edges_single (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (S : Finset V) :
    edgesBetween G {x} S = inside G S x := by simp [edgesBetween]

omit [DecidableEq V] in
lemma inside_single (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    inside G {x} y = if G.Adj x y then 1 else 0 := by
  simp only [inside_sum,sum_singleton,G.adj_comm y x]

lemma inside_erase (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ S) (y : V) :
    (if G.Adj x y then 1 else 0) + inside G (S.erase x) y = inside G S y := by
  rw [← inside_insert _ (notMem_erase x S),insert_erase hx]

lemma arcs_erase (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ S) :
    arcs G S = arcs G (S.erase x) + 2*inside G S x := by
  have hm := inside_erase G hx x
  simp only [G.loopless.irrefl x,ite_false,zero_add] at hm
  nth_rw 1 [← insert_erase hx]
  rw [arcs_insert _ (notMem_erase x S),hm]

end Gap.Order
