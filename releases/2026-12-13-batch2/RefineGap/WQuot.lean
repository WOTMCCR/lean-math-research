module
public import WRegular
public import HSum

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

open Node

variable {P : Input} {k : ℕ}


def paint : Node P k → ℕ
  | .hub => 0
  | .fst | .snd => 1
  | .x (.inl _) => 2
  | .x (.inr _) => 3
  | .l (.inl _) | .r (.inl _) => 4
  | .l (.inr _) | .r (.inr _) => 5
  | .y _ => 6
  | .leaf _ => 7
  | .p _ => 8
  | .a _ | .c _ => 9
  | .b _ => 10
  | .ta _ | .tc _ => 11
  | .tb _ => 12

def loads (n t k d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 1 + f 1 + (n * f 2 + 3*k * f 3) + t * f 8
  | 1 => f 0
  | 2 => f 0 + (f 4 + (f 4 + d * f 6))
  | 3 => f 0 + (f 5 + f 5)
  | 4 => f 2
  | 5 => f 3
  | 6 => f 7 + 2 * f 2
  | 7 => f 6
  | 8 => f 0 + (f 9 + f 9)
  | 9 => f 8 + (f 10 + f 11)
  | 10 => f 9 + (f 9 + f 12)
  | 11 => f 9
  | 12 => f 10
  | _ => 0

lemma all_count (P : Input) (k : ℕ) (f : ℕ → ℕ) :
    ∑ v : Node P k, f (paint v) =
    f 0 + f 1 + f 1 + (P.n * (f 2 + f 4 + f 4) + 3*k * (f 3 + f 5 + f 5)) +
    P.m * (f 6 + f 7) + tiles P * (f 8 + f 9 + f 10 + f 9 + f 11 + f 12 + f 11) := by
  rw [HG.total (fun v : Node P k => f (paint v)),Fintype.sum_sum_type]
  simp [paint]

set_option maxHeartbeats 1600000 in
lemma local_count {d : ℕ} (h : ∀ j, (P.line j).card = 2)
    (hf : ∀ w : Fin P.n, (atPoint (P:=P) (k:=k) (.inl w)).card = d) (f : ℕ → ℕ) (v : Node P k) :
    ∑ w ∈ (graph P k).neighborFinset v, f (paint w) =
      loads P.n (tiles P) k d f (paint v) := by
  rw [HG.row]
  cases v with
  | hub =>
    rw [nbr,HG.append (fun w : Node P k => f (paint w)) _ p
            (by intro u w e; cases e; rfl) (by intro z; simp),
        HG.append (fun w : Node P k => f (paint w)) _ x
            (by intro u w e; cases e; rfl) (by intro z; simp),Fintype.sum_sum_type]
    simp [paint,loads]
  | x u =>
    change ∑ v ∈ insert hub (insert (l u) (insert (r u) ((atPoint u).image (@y P k)))),
      f (paint v) = _
    rw [sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),sum_image
      (show Function.Injective (@y P k) by intro u w e; cases e; rfl).injOn]
    cases u with
    | inl z => simp [paint,loads,hf z]
    | inr z => simp [paint,loads,HG.dummy]
  | y j =>
    rw [nbr,sum_insert (by simp),sum_image
      (show Function.Injective (@x P k) by intro u w e; cases e; rfl).injOn,lineP,
      sum_image Sum.inl_injective.injOn]
    simp [paint,loads,h j]
  | l u => cases u <;> simp [nbr,paint,loads]
  | r u => cases u <;> simp [nbr,paint,loads]
  | _ => simp [nbr,paint,loads] <;> omega

end WG
