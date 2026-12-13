module
public import SSize
public import SComplete

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma count_degs {V : Type} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) :
    (degreeMultiset J).count d = ∑ v, if J.degree v = d then 1 else 0 := by
  unfold degreeMultiset
  rw [Multiset.count_map,← Finset.filter_val,Finset.card_val,sum_boole,Nat.cast_id]
  congr 1; ext u; simp [eq_comm]

lemma leaf_count (B : Board) : Fintype.card (Fringe B.core) = 3*B.order-2*B.size := by
  have h := tot_leaves (J:=B.core) subcubic
  rw [card_order,card_size] at h
  omega

lemma count_at (B : Board) (d : ℕ) :
    B.out.degreeMultiset.count d = B.order*(if 3 = d then 1 else 0) +
      (3*B.order-2*B.size)*(if 1 = d then 1 else 0) := by
  unfold out
  rw [count_degs,Fintype.sum_sum_type]
  simp only [deg_core subcubic,deg_tip,sum_const,card_univ,smul_eq_mul,card_order,leaf_count]

lemma same_profile (B C : Board) (hn : B.n = C.n) (hm : B.m = C.m)
    (hr : B.R = C.R) (ht : B.t = C.t) :
    B.out.degreeMultiset = C.out.degreeMultiset := by
  apply Multiset.ext.mpr
  intro d
  rw [count_at,count_at]
  simp only [order,size,K,L,H,hn,hm,hr,ht]

lemma balance (B : Board) :
    3*B.order + B.m = 3*B.load + B.size + 2*B.n + B.t := by
  unfold order size load L H
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm B.n 6 B.K,Nat.mul_left_comm B.n 4 B.K,
    Nat.mul_left_comm B.t 6 B.R,Nat.mul_left_comm B.t 4 B.R]
  omega

end SG
