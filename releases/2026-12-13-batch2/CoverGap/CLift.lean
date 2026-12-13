module
public import CMath

@[expose] public section
namespace SG.Lift
open Finset SimpleGraph


open Board

variable {B : Board}

def twin (B : Board) : B.Place → B.Place → Prop
  | .inl (_,j),.inl (_,k) => j = k
  | .inr (i,j),.inr (a,k) => (B.ri i).2 = (B.ri a).2 ∧ j = k
  | _,_ => False

lemma self (B : Board) (x : B.Place) : twin B x x := by
  rcases x with ⟨_,_⟩|⟨_,_⟩ <;> simp [twin]

lemma swap {x y : B.Place} (h : twin B x y) : twin B y x := by
  rcases x with ⟨_,_⟩|⟨_,_⟩ <;> rcases y with ⟨_,_⟩|⟨_,_⟩ <;>
    simp [twin] at h ⊢ <;> simp [h]

lemma internal_fwd {x u y : B.Place} (t : twin B x u) (h : internal x y) :
    ∃ w, internal u w ∧ twin B y w := by
  rcases x with ⟨v,i⟩|⟨v,i⟩ <;> rcases u with ⟨a,j⟩|⟨a,j⟩ <;>
    rcases y with ⟨b,k⟩|⟨b,k⟩ <;> simp [internal,twin,tag] at t h
  · subst j
    exact ⟨.inl (a,k),⟨rfl,h.2⟩,rfl⟩
  · obtain ⟨ht,rfl⟩ := t
    obtain ⟨rfl,h⟩ := h
    exact ⟨.inr (a,k),⟨rfl,h⟩,ht,rfl⟩

lemma internal_back {x u y : B.Place} (t : twin B x u) (h : internal y x) :
    ∃ w, internal w u ∧ twin B y w := by
  rcases x with ⟨v,i⟩|⟨v,i⟩ <;> rcases u with ⟨a,j⟩|⟨a,j⟩ <;>
    rcases y with ⟨b,k⟩|⟨b,k⟩ <;> simp [internal,twin,tag] at t h
  · subst j
    exact ⟨.inl (a,k),⟨rfl,h.2⟩,rfl⟩
  · obtain ⟨ht,rfl⟩ := t
    obtain ⟨rfl,h⟩ := h
    exact ⟨.inr (a,k),⟨rfl,h⟩,ht,rfl⟩

variable (p q : Fin B.d → Equiv.Perm (Fin B.n))
    (hp : ∀ a x, x ≠ p a x) (hq : ∀ a x, x ≠ q a x)

lemma external_fwd {x u y : B.Place} (t : twin B x u)
    (h : external (B:=B.changeMap p hp) x y) :
    ∃ w, external (B:=B.changeMap q hq) u w ∧ twin B y w := by
  obtain ⟨j,rfl,rfl⟩ := h
  cases j with
  | inl j =>
    rcases u with ⟨v,i⟩|⟨v,i⟩
    · change rightSlot (B:=B) j = i at t
      subst i
      let k := B.ix.symm (v,(B.ix j).2)
      have he : B.ix k = (v,(B.ix j).2) := B.ix.apply_symm_apply _
      refine ⟨finish (B:=B.changeMap q hq) (.inl k),⟨.inl k,?_,rfl⟩,?_⟩
      · change Sum.inl (B.u k,rightSlot k) = _
        simp [Board.u,rightSlot,level,he]
        rfl
      · change leftSlot (B:=B) j = leftSlot k
        simp [leftSlot,level,he]
    · contradiction
  | inr j =>
    rcases u with ⟨v,i⟩|⟨v,i⟩
    · change ringSlot (B:=B) j = i at t
      subst i
      let k := B.ri.symm (v,(B.ri j).2)
      have he : B.ri k = (v,(B.ri j).2) := B.ri.apply_symm_apply _
      refine ⟨finish (B:=B.changeMap q hq) (.inr k),⟨.inr k,?_,rfl⟩,?_⟩
      · change Sum.inl ((B.ri k).1,ringSlot k) = _
        simp [ringSlot,he]
        rfl
      · exact ⟨(congrArg Prod.snd he).symm,rfl⟩
    · contradiction

lemma external_back {x u y : B.Place} (t : twin B x u)
    (h : external (B:=B.changeMap p hp) y x) :
    ∃ w, external (B:=B.changeMap q hq) w u ∧ twin B y w := by
  obtain ⟨j,rfl,rfl⟩ := h
  cases j with
  | inl j =>
    rcases u with ⟨v,i⟩|⟨v,i⟩
    · change leftSlot (B:=B) j = i at t
      subst i
      let a := (B.ix j).2
      let k := B.ix.symm ((q a).symm v,a)
      have he : B.ix k = ((q a).symm v,a) := B.ix.apply_symm_apply _
      refine ⟨start (B:=B.changeMap q hq) (.inl k),⟨.inl k,rfl,?_⟩,?_⟩
      · change Sum.inl (q (B.ix k).2 (B.ix k).1,leftSlot k) = _
        simp [leftSlot,level,he,a]
        rfl
      · change rightSlot (B:=B) j = rightSlot k
        simp [rightSlot,level,he,a]
    · contradiction
  | inr j =>
    rcases u with ⟨v,i⟩|⟨v,i⟩
    · contradiction
    · change (B.ri j).2 = (B.ri v).2 ∧ (⟨3,by unfold H;omega⟩ : Fin B.H) = i at t
      obtain ⟨ht,rfl⟩ := t
      refine ⟨start (B:=B.changeMap q hq) (.inr v),⟨.inr v,rfl,rfl⟩,?_⟩
      change ringSlot (B:=B) j = ringSlot v
      simp [ringSlot,ht]

end SG.Lift
