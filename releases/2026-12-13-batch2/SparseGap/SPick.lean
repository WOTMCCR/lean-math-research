module
public import SHigh

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {A : Finset (Fin B.n)} {x y z : B.Place}

def avoid (A : Finset (Fin B.n)) : Fin B.n ⊕ Fin B.t → ℕ
  | .inl v => if v ∈ A then 2 else 1
  | .inr _ => 0

def pick (A : Finset (Fin B.n)) : Finset B.Place :=
  univ.filter fun x => pos x % 3 ≠ avoid (B:=B) A (tag x)

lemma selected : x ∈ pick A ↔ pos x % 3 ≠ avoid (B:=B) A (tag x) := by
  simp [pick]

lemma isolated (ha : B.alone A) (hx : x ∈ pick A) (hy : y ∈ pick A)
    (he : external x y) : False := by
  obtain ⟨d,rfl,rfl⟩ := he
  rw [selected] at hx hy
  cases d with
  | inl j =>
    simp only [start,finish,tag,pos,rightSlot,leftSlot,avoid] at hx hy
    have hu : B.u j ∈ A := by split at hx <;> first | assumption | omega
    have hv : B.v j ∈ A := by split at hy <;> first | assumption | omega
    exact ha j hu hv
  | inr j =>
    simp [finish,tag,pos,avoid] at hy

lemma linear_step (hx : x ∈ pick A) (he : internal x y) : pos x + 1 = pos y := by
  have hh := he.2
  rw [selected] at hx
  rcases x with ⟨v,i⟩|⟨v,i⟩
  · exact hh
  · simp only [tag,pos,step,avoid,H] at hx hh ⊢
    split at hh <;> omega

lemma selected_chain (hx : x ∈ pick A) (hy : y ∈ pick A) (hz : z ∈ pick A)
    (h : internal x y) (g : internal y z) : False := by
  have he := linear_step hx h
  have hf := linear_step hy g
  rw [selected,h.1] at hx
  rw [selected] at hy
  rw [selected,← g.1] at hz
  have ha : avoid (B:=B) A (tag y) < 3 := by
    cases tag y <;> simp [avoid]
    split <;> decide
  omega

lemma picked_diss (ha : B.alone A) : diss B.core (pick A) := by
  intro x hx y hy z hz he hf
  have hh (w : B.Place) (hw : w ∈ pick A) (e : B.core.Adj x w) :
      internal x w ∨ internal w x := by
    rcases adjacent.mp e with (a|a)|(a|a)
    · exact Or.inl a
    · exact (isolated ha hx hw a).elim
    · exact Or.inr a
    · exact (isolated ha hw hx a).elim
  rcases hh y hy he with e|e <;> rcases hh z hz hf with f|f
  · exact next_unique e f
  · exact (selected_chain hz hx hy f e).elim
  · exact (selected_chain hy hx hz e f).elim
  · exact prev_unique e f

end SG
