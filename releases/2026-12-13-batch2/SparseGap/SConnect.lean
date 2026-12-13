module
public import SScores

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma lift_reach {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (f : V → W) (h : ∀ x y, G.Adj x y → J.Reachable (f x) (f y))
    {v w : V} (hr : G.Reachable v w) : J.Reachable (f v) (f w) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | cons e _ ih => exact (h _ _ e).trans ih

lemma lift_chain {n : ℕ} (hn : 0 < n) (f : Fin n → B.Place)
    (he : ∀ (i : ℕ) (hi : i+1 < n), internal (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩))
    (j : Fin n) : B.core.Reachable (f ⟨0,hn⟩) (f j) := by
  rcases j with ⟨i,hi⟩
  induction i with
  | zero => exact Reachable.rfl
  | succ i ih =>
    exact (ih (by omega)).trans (adjacent.mpr (.inl (.inl (he i hi)))).reachable

def base (v : Fin B.n) : B.Place := line v ⟨0,by unfold L;omega⟩
def port (v : Fin B.t) : B.Place := hoop v ⟨0,by unfold H;omega⟩

lemma along (v : Fin B.n) (i : Fin B.L) :
    B.core.Reachable (base v) (line v i) :=
  lift_chain (by unfold L;omega) (line v) (fun _ _ => ⟨rfl,rfl⟩) i

lemma around (v : Fin B.t) (i : Fin B.H) :
    B.core.Reachable (port v) (hoop v i) :=
  lift_chain (by unfold H;omega) (hoop v) (fun _ h => hoop_step v h) i

lemma link_reach (d : B.Link) :
    B.core.Reachable (start d) (finish d) :=
  (adjacent.mpr (.inl (.inr ⟨d,rfl,rfl⟩))).reachable

lemma lift_edge (i : Fin B.m) : B.core.Reachable (base (B.u i)) (base (B.v i)) :=
  (along (B.u i) (rightSlot i)).trans ((link_reach (.inl i)).trans
    (along (B.v i) (leftSlot i)).symm)

lemma lift_input (v w : Fin B.n) (h : B.src.Adj v w) :
    B.core.Reachable (base v) (base w) := by
  rw [src,fromRel_adj] at h
  rcases h.2 with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact lift_edge i
  · exact (lift_edge i).symm

lemma lift_ring (j : Fin B.t) : B.core.Reachable (base B.root) (port j) := by
  rcases j with ⟨i,hi⟩
  induction i with
  | zero =>
    exact (link_reach (B:=B) (.inr ⟨0,hi⟩)).trans
      (around ⟨0,hi⟩ ⟨3,by unfold H;omega⟩).symm
  | succ i ih =>
    have he := link_reach (B:=B) (.inr ⟨i+1,hi⟩)
    simp only [start,finish,Nat.succ_ne_zero,↓reduceDIte,Nat.add_sub_cancel] at he
    exact (ih (by omega)).trans (he.trans
      (around ⟨i+1,hi⟩ ⟨3,by unfold H;omega⟩).symm)

lemma core_connected (hc : B.src.Connected) : B.core.Connected := by
  have ht (x : B.Place) : B.core.Reachable (base B.root) x := by
    rcases x with ⟨v,i⟩|⟨j,i⟩
    · exact (lift_reach base lift_input (hc B.root v)).trans (along v i)
    · exact (lift_ring j).trans (around j i)
  let _ : Nonempty B.Place := ⟨base B.root⟩
  exact ⟨fun x y => (ht x).symm.trans (ht y)⟩

variable {V : Type} [Fintype V] {J : SimpleGraph V} [DecidableRel J.Adj]

lemma full_connected (hc : J.Connected) : (complete J).Connected := by
  obtain ⟨z⟩ := hc.nonempty
  have ht (v : V) : (complete J).Reachable (.inl z) (.inl v) :=
    lift_reach Sum.inl (fun x y h => (show (complete J).Adj (.inl x) (.inl y) from h).reachable)
      (hc z v)
  have hm (x : Full J) : (complete J).Reachable (.inl z) x := by
    cases x with
    | inl x => exact ht x
    | inr w =>
      exact (ht w.1).trans (show (complete J).Adj (.inl w.1) (.inr w) from rfl).reachable
  let _ : Nonempty (Full J) := ⟨.inl z⟩
  exact ⟨fun x y => (hm x).symm.trans (hm y)⟩

lemma full_colors (hb : bip J) : bip (complete J) := by
  obtain ⟨f,hf⟩ := hb
  refine ⟨Sum.elim f (fun w => !f w.1),?_⟩
  intro x y e
  cases x with
  | inl x =>
    cases y with
    | inl y => exact hf x y e
    | inr w =>
      change x = w.1 at e
      simp [e]
  | inr w =>
    cases y with
    | inl y =>
      change w.1 = y at e
      simp [e]
    | inr q => exact False.elim e

end SG
