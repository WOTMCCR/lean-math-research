module
public import CMath

@[expose] public section
namespace SG.Lift
open Finset SimpleGraph


variable {V : Type} [Fintype V] [DecidableEq V]
    {J K : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel K.Adj]

def near (R : V → V → Prop) : Full J → Full K → Prop
  | .inl v,.inl w => R v w
  | .inr i,.inr j => R i.1 j.1
  | _,_ => False

def relRows (J K : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel K.Adj]
    (R : V → V → Prop) : Prop :=
  ∀ x u, R x u → ∀ f g : V → ℕ, (∀ y z, R y z → f y = g z) →
    (∑ y, if J.Adj x y then f y else 0) =
      ∑ z, if K.Adj u z then g z else 0

def fringe_sum (f : Full J → ℕ) (x : V) := ∑ i, f (.inr ⟨x,i⟩)

lemma core_val (f : Full J → ℕ) (x : V) :
    (∑ y, if (complete J).Adj (.inl x) y then f y else 0) =
    (∑ y, if J.Adj x y then f (.inl y) else 0) + fringe_sum f x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  apply congrArg (_ + ·)
  rw [sum_eq_single x]
  · simp [fringe_sum,complete,tied]
  · intro v _ hv
    simp [complete,tied,Ne.symm hv]
  · simp

lemma leaf_val (f : Full J → ℕ) (x : Fringe J) :
    (∑ y, if (complete J).Adj (.inr x) y then f y else 0) = f (.inl x.1) := by
  rw [sum_eq_single (.inl x.1)]
  · simp [complete,tied]
  · intro v _ hv
    cases v with
    | inl v =>
      have hn : v ≠ x.1 := fun h => hv (congrArg Sum.inl h)
      simp [complete,tied,Ne.symm hn]
    | inr v => simp [complete,tied]
  · simp

variable {R : V → V → Prop}

omit [DecidableEq V] in
lemma leaves_match (h : relRows J K R) (f : Full J → ℕ) (g : Full K → ℕ)
    (hr : ∀ y z, near R y z → f y = g z) {x u : V} (t : R x u) :
    fringe_sum f x = fringe_sum g u := by
  have hd : J.degree x = K.degree u := by
    rw [row,row]
    exact h x u t (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  exact Fintype.sum_equiv (finCongr (show 3-J.degree x = 3-K.degree u by rw [hd]))
    _ _ (fun _ => hr _ _ t)

omit [DecidableEq V] in
lemma all_match (h : relRows J K R) (refl : ∀ v, R v v)
    (f : Full J → ℕ) (g : Full K → ℕ) (hr : ∀ y z, near R y z → f y = g z) :
    (∑ y, f y) = ∑ z, g z := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  exact congrArg₂ (·+·) (sum_congr rfl (fun v _ => hr _ _ (refl v)))
    (sum_congr rfl (fun v _ => leaves_match h f g hr (refl v)))

lemma nbr_match (h : relRows J K R) (f : Full J → ℕ) (g : Full K → ℕ)
    (hr : ∀ y z, near R y z → f y = g z) {x : Full J} {u : Full K} (t : near R x u) :
    (∑ y, if (complete J).Adj x y then f y else 0) =
      ∑ z, if (complete K).Adj u z then g z else 0 := by
  cases x <;> cases u
  · rw [core_val,core_val]
    exact congrArg₂ (·+·) (h _ _ t (fun y => f (.inl y)) (fun z => g (.inl z))
      (fun y z k => hr _ _ k)) (leaves_match h f g hr t)
  · contradiction
  · contradiction
  · rw [leaf_val,leaf_val]
    exact hr _ _ t

end SG.Lift
