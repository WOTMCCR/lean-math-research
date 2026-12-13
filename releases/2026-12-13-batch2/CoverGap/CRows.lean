module
public import CLift

@[expose] public section
namespace SG.Lift
open Finset SimpleGraph


open Board

variable {V : Type} [Fintype V]

lemma single (R : V → V → Prop) (f g : V → ℕ) (h : ∀ x y, R x y → f x = g y)
    (p q : V → Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∀ y z, p y → p z → y = z) (hq : ∀ y z, q y → q z → y = z)
    (hu : ∀ y, p y → ∃ z, q z ∧ R y z) (hv : ∀ z, q z → ∃ y, p y ∧ R z y) :
    (∑ y, if p y then f y else 0) = ∑ z, if q z then g z else 0 := by
  by_cases hh : ∃ y, p y
  · obtain ⟨y,hy⟩ := hh
    obtain ⟨z,hz,t⟩ := hu y hy
    rw [sum_eq_single y,sum_eq_single z]
    · simp [hy,hz,h y z t]
    · intro v _ hv; exact ite_eq_right (fun a => hv (hq v z a hz))
    · simp
    · intro v _ hv; exact ite_eq_right (fun a => hv (hp v y a hy))
    · simp
  · have h₁ : ∀ y, ¬p y := fun y hy => hh ⟨y,hy⟩
    have h₂ : ∀ z, ¬q z := by
      intro z hz
      obtain ⟨y,hy,_⟩ := hv z hz
      exact h₁ y hy
    simp [h₁,h₂]

variable {B : Board}

def weighted (B : Board) (x : B.Place) (f : B.Place → ℕ) :=
  ∑ y, if B.core.Adj x y then f y else 0

lemma decompose (B : Board) (x : B.Place) (f : B.Place → ℕ) :
    weighted B x f =
      (∑ y, if internal x y then f y else 0) +
      (∑ y, if internal y x then f y else 0) +
      ∑ y, if external x y ∨ external y x then f y else 0 := by
  rw [weighted,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have h₁ := @inside_out B x y
  have h₂ := @inside_out B y x
  have h₃ := @reverse_forbidden B x y
  unfold arc at h₃
  have h₄ := @adjacent B x y
  unfold arc at h₄
  by_cases e : internal x y
  · have ne : ¬ internal y x := step_no_reverse e
    have a : ¬ external x y := inside_out e
    have b : ¬ external y x := fun hz => h₃ (.inl e) (.inr hz)
    simp only [h₄,e,ne,a,b,true_or,false_or,ite_true,ite_false,Nat.add_zero]
  by_cases v : internal y x
  · have a : ¬ external x y := fun hz => h₃ (.inr hz) (.inl v)
    have b : ¬ external y x := inside_out v
    simp [h₄,e,v,a,b]
  simp [h₄,e,v]


abbrev f_dec (B : Board) (x : B.Place) : DecidablePred (fun z => internal x z) := inferInstance
abbrev b_dec (B : Board) (x : B.Place) : DecidablePred (fun z => internal z x) := inferInstance
abbrev e_dec (B : Board) (x : B.Place) : DecidablePred (fun z => external x z ∨ external z x) := inferInstance

variable (p q : Fin B.d → Equiv.Perm (Fin B.n))
    (hp : ∀ a x, x ≠ p a x) (hq : ∀ a x, x ≠ q a x)

lemma unique_pair {x u : B.Place} (t : twin B x u) (y : B.Place)
    (h : external (B:=B.changeMap p hp) x y ∨ external (B:=B.changeMap p hp) y x) :
    ∃ w, (external (B:=B.changeMap q hq) u w ∨ external (B:=B.changeMap q hq) w u) ∧
      twin B y w := by
  rcases h with h|h
  · obtain ⟨z,hz,he⟩ := external_fwd p q hp hq t h
    exact ⟨z,Or.inl hz,he⟩
  · obtain ⟨z,hz,he⟩ := external_back p q hp hq t h
    exact ⟨z,Or.inr hz,he⟩

lemma internal_map (x u : B.Place) :
    internal (B:=B.changeMap p hp) x u ↔ internal (B:=B) x u := by
  rcases x with ⟨_,_⟩|⟨_,_⟩ <;> rcases u with ⟨_,_⟩|⟨_,_⟩ <;> rfl

lemma local_match {x u : B.Place} (t : twin B x u) (f g : B.Place → ℕ)
    (h : ∀ y z, twin B y z → f y = g z) :
    weighted (B.changeMap p hp) x f = weighted (B.changeMap q hq) u g := by
  refine (decompose (B.changeMap p hp) x f).trans (Eq.trans ?_ (decompose (B.changeMap q hq) u g).symm)
  apply congrArg₂ Nat.add
  · apply congrArg₂ Nat.add
    · refine @single B.Place _ (twin B) f g h _ _ (f_dec (B.changeMap p hp) x)
        (f_dec (B.changeMap q hq) u) ?_ ?_ ?_ ?_
      · exact fun y z => next_unique (B:=B.changeMap p hp)
      · exact fun y z => next_unique (B:=B.changeMap q hq)
      · intro y hy
        obtain ⟨z,hz,hzy⟩ := internal_fwd t ((internal_map p hp x y).mp hy)
        exact ⟨z,(internal_map q hq u z).mpr hz,hzy⟩
      · intro z hz
        obtain ⟨y,hy,hyz⟩ := internal_fwd (swap t) ((internal_map q hq u z).mp hz)
        exact ⟨y,(internal_map p hp x y).mpr hy,hyz⟩
    · refine @single B.Place _ (twin B) f g h _ _ (b_dec (B.changeMap p hp) x)
        (b_dec (B.changeMap q hq) u) ?_ ?_ ?_ ?_
      · exact fun y z => prev_unique (B:=B.changeMap p hp)
      · exact fun y z => prev_unique (B:=B.changeMap q hq)
      · intro y hy
        obtain ⟨z,hz,hzy⟩ := internal_back t ((internal_map p hp y x).mp hy)
        exact ⟨z,(internal_map q hq z u).mpr hz,hzy⟩
      · intro z hz
        obtain ⟨y,hy,hyz⟩ := internal_back (swap t) ((internal_map q hq z u).mp hz)
        exact ⟨y,(internal_map p hp y x).mpr hy,hyz⟩
  · refine @single B.Place _ (twin B) f g h _ _ (e_dec (B.changeMap p hp) x)
        (e_dec (B.changeMap q hq) u) ?_ ?_ ?_ ?_
    · exact link_unique (B:=B.changeMap p hp) x
    · exact link_unique (B:=B.changeMap q hq) u
    · exact unique_pair p q hp hq t
    · exact unique_pair q p hq hp (swap t)

end SG.Lift
