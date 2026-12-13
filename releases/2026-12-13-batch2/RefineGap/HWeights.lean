module
public import HDomain

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}


lemma adj {v w : Node P k} : (graph P k).Adj v w ↔ w ∈ nbr v := Iff.rfl

lemma row (v : Node P k) : (graph P k).neighborFinset v = nbr v := by
  ext w
  rw [mem_neighborFinset,adj]

lemma mass (k : ℕ) (j : Fin P.m) : (lineP P k j).card = (P.line j).card :=
  card_image_of_injective _ Sum.inl_injective

lemma incidence (P : Input) (k : ℕ) : ∑ u : Point P k, (atPoint u).card = inc P := by
  have eq (u : Point P k) :
      (atPoint u).card = ∑ j, if u ∈ lineP P k j then 1 else 0 := by simp [atPoint,sum_boole]
  simp_rw [eq]
  rw [sum_comm]
  simp [mass,inc]

lemma point_card (P : Input) (k : ℕ) :
    Fintype.card (Point P k) = P.n + 3*k := by simp [Point]

lemma dummy (P : Input) {u : Fin (3*k)} :
    atPoint (P:=P) (k:=k) (.inr u) = ∅ := by
  ext j
  simp [atPoint,lineP]

def wt : Node P k → ℕ
  | .hub => 2 + (P.n + 3*k) + tiles P
  | .x u => 3 + (atPoint u).card
  | .y j => 1 + (P.line j).card
  | .p _ | .a _ | .b _ | .c _ => 3
  | _ => 1

lemma degree (v : Node P k) : (graph P k).degree v = wt v := by
  rw [← card_neighborFinset_eq_degree,row]
  cases v with
  | hub =>
    have h₁ : Disjoint ({fst,snd} ∪ univ.image (@x P k)) (univ.image (@p P k)) := by
      apply Finset.disjoint_left.mpr
      intro v h g
      obtain ⟨i,_,rfl⟩ := mem_image.mp g
      simp at h
    have h₂ : Disjoint {fst,snd} (univ.image (@x P k)) := by simp [Finset.disjoint_left]
    rw [nbr,card_union_of_disjoint h₁,card_union_of_disjoint h₂]
    rw [card_image_of_injective _ (show Function.Injective (@x P k) by intro u w e; cases e; rfl),
      card_image_of_injective _ (show Function.Injective (@p P k) by intro u w e; cases e; rfl)]
    simp [wt,Point]
  | x u =>
    change (insert hub (insert (l u) (insert (r u) ((atPoint u).image (@y P k))))).card = _
    rw [card_insert_of_notMem (by simp),card_insert_of_notMem (by simp),card_insert_of_notMem (by simp)]
    rw [card_image_of_injective _ (show Function.Injective (@y P k) by intro u w e; cases e; rfl)]
    simp [wt]; omega
  | y j =>
    simp only [nbr,wt]
    rw [card_insert_of_notMem (by simp),card_image_of_injective _
      (show Function.Injective (@x P k) by intro u w e; cases e; rfl)]
    rw [mass,Nat.add_comm]
  | _ => simp [nbr,wt]

def fringe : Node P k → Bool
  | .fst | .snd | .l _ | .r _ | .leaf _ | .ta _ | .tb _ | .tc _ => true
  | _ => false

lemma weights (v : Node P k) :
    (fringe v = true ∧ (graph P k).degree v = 1) ∨
    (fringe v = false ∧ 3 ≤ (graph P k).degree v) := by
  rw [degree]
  cases v with
  | hub => simp [fringe,wt,tiles]; omega
  | x u => simp [fringe,wt]
  | y j => have := P.proper j; simp [fringe,wt]; omega
  | _ => simp [fringe,wt]

end HG
