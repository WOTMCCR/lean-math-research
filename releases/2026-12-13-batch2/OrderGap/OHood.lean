module
public import OIslets

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def hood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

omit [DecidableEq V] in
lemma in_hood : y ∈ hood G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

omit [DecidableEq V] in
lemma hood_sub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    hood G S x ⊆ S := filter_subset _ _

omit [DecidableEq V] in
lemma self_not_hood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    x ∉ hood G S x := fun h => G.loopless.irrefl x (in_hood.mp h).2

omit [DecidableEq V] in
lemma hood_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    (hood G S x).card = inside G S x := rfl

lemma two_neigh (h : inside G S x = 2) :
    ∃ y z, y ∈ S ∧ z ∈ S ∧ G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ hood G S x = {y,z} := by
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp (show (hood G S x).card = 2 from h)
  obtain ⟨h₁,h₂⟩ := in_hood.mp (show y ∈ hood G S x by simp [he])
  obtain ⟨h₃,h₄⟩ := in_hood.mp (show z ∈ hood G S x by simp [he])
  exact ⟨y,z,h₁,h₃,h₂,h₄,hyz,he⟩

lemma hood_closed (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    inside G (S \ insert x (hood G S x)) x = 0 :=
  inside_absent fun _ hy a => (mem_sdiff.mp hy).2
    (mem_insert_of_mem (in_hood.mpr ⟨(mem_sdiff.mp hy).1,a⟩))

omit [DecidableEq V] in
lemma inside_self (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : inside G {x} x = 0 := by
  simp only [inside_single,G.loopless.irrefl x,ite_false]

lemma pair_bound (G : SimpleGraph V) [DecidableRel G.Adj] (h : x ≠ y) :
    inside G {x,y} x ≤ 1 := by
  rw [inside_insert G (by simpa using h),ite_eq_right (G.loopless.irrefl x),zero_add]
  simpa using inside_le_card G {y} x

lemma charge_pair (h : x ≠ y) (f : V → ℤ) : ∑ v ∈ ({x,y}:Finset V), f v = f x + f y := by
  rw [sum_insert (by simpa using h),sum_singleton]

lemma bill_pair (h : x ≠ y) (w : ℕ → ℤ) (k : V → ℕ) :
    bill w k {x,y} = w (k x) + w (k y) := charge_pair h _

lemma bill_insert (h : x ∉ S) (w : ℕ → ℤ) (k : V → ℕ) :
    bill w k (insert x S) = w (k x) + bill w k S := sum_insert h

lemma edges_insert (G : SimpleGraph V) [DecidableRel G.Adj] (h : x ∉ S) (R : Finset V) :
    edgesBetween G (insert x S) R = inside G R x + edgesBetween G S R := sum_insert h

lemma edges_pair (G : SimpleGraph V) [DecidableRel G.Adj] (h : x ≠ y) (R : Finset V) :
    edgesBetween G {x,y} R = inside G R x + inside G R y := by
  rw [edges_insert G (by simpa using h),edges_single]

lemma arcs_mod (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    arcs G S % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [arcs]
  | @insert x S hx ih =>
    rw [arcs_insert _ hx];omega

lemma pair_three_info (h : inside G S x = 2) (a : G.Adj x y) (b : G.Adj x z)
    (hne : y ≠ z) (hu : hood G S x = {y,z}) (hx : x ∈ S) :
    let T : Finset V := {x,y,z}
    x ∉ ({y,z}:Finset V) ∧ T ⊆ S ∧ inside G (S \ T) x = 0 ∧
      edgesBetween G T S = 2 + inside G S y + inside G S z ∧
      (edgesBetween G T S - edgesBetween G T (S \ T)) % 2 = 0 := by
  have hn : x ∉ ({y,z}:Finset V) := by simp [a.ne,b.ne]
  have ht : ({x,y,z}:Finset V) ⊆ S := insert_subset hx (hu ▸ hood_sub G S x)
  refine ⟨hn,ht,hu ▸ hood_closed G S x,?_,?_⟩
  · rw [edges_insert G hn,edges_pair G hne,h,Nat.add_assoc]
  · rw [edges_split G ht,Nat.add_sub_cancel]; exact arcs_mod G _

end Gap.Order
