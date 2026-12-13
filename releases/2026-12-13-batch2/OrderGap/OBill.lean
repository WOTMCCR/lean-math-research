module
public import OPack

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {w : ℕ → ℤ} {a b : ℤ}

def bill (w : ℕ → ℤ) (k : V → ℕ) (S : Finset V) : ℤ := ∑ v ∈ S, w (k v)

noncomputable def phi (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : V → ℕ) (w : ℕ → ℤ) (a b : ℤ) (S : Finset V) : ℤ :=
  bill w k S - a * (arcs G S : ℤ) - b * size G k S

lemma bill_union (w : ℕ → ℤ) (k : V → ℕ) (hd : Disjoint A B) :
    bill w k (A ∪ B) = bill w k A + bill w k B := sum_union hd

lemma bill_split (w : ℕ → ℤ) (k : V → ℕ) (h : A ⊆ S) :
    bill w k S = bill w k A + bill w k (S \ A) := by
  nth_rw 1 [← union_sdiff_of_subset h]
  exact bill_union w k disjoint_sdiff_self_right

lemma bill_erase (w : ℕ → ℤ) (k : V → ℕ) (hx : x ∈ S) :
    bill w k S = w (k x) + bill w k (S.erase x) := by
  exact (add_sum_erase S (fun v => w (k v)) hx).symm

omit [DecidableEq V] in
lemma bill_empty (w : ℕ → ℤ) (k : V → ℕ) : bill w k ∅ = 0 := by simp [bill]

omit [DecidableEq V] in
lemma phi_empty (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (w : ℕ → ℤ) (a b : ℤ) :
    phi G k w a b ∅ = 0 := by
  have h := size_le_card G k ∅
  simp only [card_empty,Nat.le_zero] at h
  simp [phi,bill,h,arcs]

lemma phi_union (w : ℕ → ℤ) (a b : ℤ) (hd : Disjoint A B) :
    phi G k w a b (A ∪ B) =
      phi G k w a b A + phi G k w a b B - 2*a*edgesBetween G A B +
        b*((size G k A : ℤ)+size G k B-size G k (A ∪ B)) := by
  unfold phi
  rw [bill_union _ _ hd,arcs_union _ hd]
  push_cast
  ring

lemma phi_erase (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (w : ℕ → ℤ)
    (a b : ℤ) (hx : x ∈ S) :
    phi G k w a b S = phi G k w a b (S.erase x) + w (k x) - 2*a*inside G S x -
      b*((size G k S : ℤ) - size G k (S.erase x)) := by
  unfold phi
  rw [bill_erase _ _ hx,arcs_erase G hx]
  push_cast
  ring

lemma phi_split (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (w : ℕ → ℤ)
    (a b : ℤ) (ht : T ⊆ S) :
    phi G k w a b S = phi G k w a b (S \ T) + bill w k T -
      a * edgesBetween G T S - a * edgesBetween G T (S \ T) -
      b*((size G k S : ℤ) - size G k (S \ T)) := by
  unfold phi
  rw [bill_split _ _ ht,arcs_split G ht,edges_split G ht]
  push_cast
  ring

lemma phi_choose (h : Valid G k S) (ha : A ⊆ T) (ht : T ⊆ S)
    (hx : ∀ v ∈ A, inside G A v + inside G (S \ T) v + 2 ≤ k v)
    (w : ℕ → ℤ) (a : ℤ) (hb : 0 ≤ b) :
    phi G k w a b S ≤ phi G (reduced G k A) w a b (S \ T) +
      bill w k T - a * edgesBetween G T S - a * edgesBetween G T (S \ T) -
      b*A.card + (bill w k (S \ T) - bill w (reduced G k A) (S \ T)) := by
  have hle : b * ((A.card : ℤ) + size G (reduced G k A) (S \ T)) ≤ b * (size G k S : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast choose_extend h ha ht hx) hb
  rw [phi_split _ _ _ _ _ ht]
  unfold phi
  linarith only [hle]

lemma phi_drop (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (w : ℕ → ℤ)
    (a : ℤ) (hb : 0 ≤ b) (ht : T ⊆ S) :
    phi G k w a b S ≤ phi G k w a b (S \ T) + bill w k T -
      a * edgesBetween G T S - a * edgesBetween G T (S \ T) := by
  rw [phi_split _ _ _ _ _ ht]
  exact sub_le_self _ (mul_nonneg hb (sub_nonneg.mpr (by exact_mod_cast size_mono G k (show S \ T ⊆ S from sdiff_subset))))

omit [DecidableEq V] in
lemma bill_change (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (w : ℕ → ℤ)
    (A R : Finset V) (L : ℤ)
    (h : ∀ v ∈ R, w (k v) - w (reduced G k A v) ≤ L*inside G A v) :
    bill w k R - bill w (reduced G k A) R ≤ L * edgesBetween G A R := by
  unfold bill
  rw [← sum_sub_distrib,edges_comm,edgesBetween,Nat.cast_sum,mul_sum]
  exact sum_le_sum h

end Gap.Order
