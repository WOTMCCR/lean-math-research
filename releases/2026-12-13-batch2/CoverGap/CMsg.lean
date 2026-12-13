module
public import CRows
public import CComplete

@[expose] public section
namespace SG.Lift
open Finset SimpleGraph


variable {X : Type} [DecidableEq X]

lemma count_all {V : Type} [Fintype V] (f : V → X) (z : X) :
    (univ.val.map f).count z = ∑ v, if f v = z then 1 else 0 := by
  rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
  simp only [sum_boole]
  congr 1; ext v; simp [eq_comm]

lemma count_nbr {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V) (f : V → X) (z : X) :
    ((H.neighborFinset x).val.map f).count z =
      ∑ v, if H.Adj x v then (if f v = z then 1 else 0) else 0 := by
  rw [Multiset.count_map,← Finset.filter_val,Finset.card_val,← Finset.sum_filter,sum_boole,Nat.cast_id]
  congr 1; ext v; simp [eq_comm]

variable {V : Type} [Fintype V] [DecidableEq V]
    {J K : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel K.Adj]
    {R : V → V → Prop}

lemma match_states (h : relRows J K R) (hrefl : ∀ v, R v v) :
    blind (complete J) (complete K) := by
  intro Y z step i
  classical
  have eq (j : ℕ) (x : Full J) (u : Full K) (t : near R x u) :
      states (complete J) z step j x = states (complete K) z step j u := by
    induction j generalizing x u with
    | zero => rfl
    | succ j ih =>
      change step j (states (complete J) z step j x)
        (((complete J).neighborFinset x).val.map (states (complete J) z step j)) =
        step j (states (complete K) z step j u)
        (((complete K).neighborFinset u).val.map (states (complete K) z step j))
      rw [ih x u t]
      apply congrArg
      apply Multiset.ext.mpr
      intro w
      rw [count_nbr,count_nbr]
      exact nbr_match h (fun y => if states (complete J) z step j y = w then 1 else 0)
        (fun y => if states (complete K) z step j y = w then 1 else 0)
        (fun y v hy => by rw [ih y v hy]) t
  apply Multiset.ext.mpr
  intro w
  rw [count_all,count_all]
  exact all_match h hrefl _ _ (fun x u t => by rw [eq i x u t])

open Board

abbrev decCore (B : Board) : DecidableRel B.core.Adj := inferInstance

lemma concealed (B : Board) (p : Fin B.d → Equiv.Perm (Fin B.n))
    (hp : ∀ a x, x ≠ p a x) :
    blind B.out (B.changeMap p hp).out :=
  @match_states B.Place _ _ B.core (B.changeMap p hp).core (decCore B) (decCore (B.changeMap p hp))
    (twin B) (fun _ _ t => local_match B.perm p B.free hp t) (self B)

end SG.Lift
