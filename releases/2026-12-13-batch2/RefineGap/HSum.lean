module
public import HDomain
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}


lemma append {T : Type} [Fintype T] (f : Node P k → ℕ) (S : Finset (Node P k))
    (j : T → Node P k) (hi : Function.Injective j) (hd : ∀ v, j v ∉ S) :
    ∑ v ∈ S ∪ univ.image j, f v = ∑ v ∈ S, f v + ∑ u, f (j u) := by
  have hs : Disjoint S (univ.image j) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw'
    exact hd v hw
  rw [sum_union hs,sum_image hi.injOn]

set_option maxHeartbeats 2000000 in
lemma total (f : Node P k → ℕ) :
    ∑ v, f v = f hub + f fst + f snd +
      (∑ u, (f (x u) + f (l u) + f (r u))) +
      (∑ j, (f (y j) + f (leaf j))) +
      ∑ i, (f (p i) + f (a i) + f (b i) + f (c i) + f (ta i) + f (tb i) + f (tc i)) := by
  change ∑ v ∈ allNodes P k, f v = _
  unfold allNodes
  rw [append f _ tc (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ tb (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ ta (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ c (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ b (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ a (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ p (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ leaf (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ y (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ r (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ l (by intro u w e; cases e; rfl) (by intro z; simp)]
  rw [append f _ x (by intro u w e; cases e; rfl) (by intro z; simp)]
  simp only [sum_add_distrib]
  simp [add_assoc]

end HG
