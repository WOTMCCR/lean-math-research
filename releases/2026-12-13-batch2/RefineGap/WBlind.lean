module
public import WQuot
public import WMessages

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


lemma eq_blind {P Q : Input} {d : ℕ} (k : ℕ) (p : ∀ j, (P.line j).card = 2)
    (q : ∀ j, (Q.line j).card = 2)
    (h : ∀ w : Fin P.n, (atPoint (P:=P) (k:=k) (.inl w)).card = d)
    (f : ∀ w : Fin Q.n, (atPoint (P:=Q) (k:=k) (.inl w)).card = d)
    (hp : P.n = Q.n) (hm : P.m = Q.m) :
    blind (graph P k) (graph Q k) := by
  have ht : tiles P = tiles Q := by
    rw [tiles,tiles,inc,inc,sum_const_nat (m:=2) (fun j _ => p j),
      sum_const_nat (m:=2) (fun j _ => q j),card_univ,card_univ,Fintype.card_fin,
      Fintype.card_fin,hp,hm]
  apply blind_of_equitable _ _ paint paint
  · apply compare_sets
    intro a
    rw [all_count,all_count,hp,hm,ht]
  · intro x y hxy
    apply compare_sets
    intro a
    rw [local_count p h,local_count q f,hp,ht,hxy]

lemma invisible (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {P Q : Input} (h : encodes G P) (f : encodes H Q) (hn : 2 ≤ n) (k : ℕ) :
    blind (graph P k) (graph Q k) :=
  eq_blind k (proper h) (proper f) (frequency h hn k) (frequency f hn k)
    ((code_n h).trans (code_n f).symm) ((code_m h).trans (code_m f).symm)

end WG
