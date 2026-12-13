module
public import CDomain

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}
variable {x y z : Place B}


lemma separate {d : Link B} : tag (start d) ≠ tag (finish d) := by
  cases d with
  | inl j => simpa [tag,start,finish,u,v] using B.free (B.ix j).2 (B.ix j).1
  | inr j => simp [tag,start,finish]

lemma slot_start (d : Link B) : pos (start d) % 2 = 0 := by
  cases d <;> simp only [pos,start,rightSlot,ringSlot] <;> omega

lemma slot_finish (d : Link B) : pos (finish d) % 2 = 1 := by
  cases d with
  | inl j => simp only [pos,finish,leftSlot]; omega
  | inr j => simp [pos,finish]

lemma layer_same {i j : Fin B.m} {c : Bool}
    (h : B.R*(level i c).val = B.R*(level j c).val) :
    (B.ix i).2 = (B.ix j).2 := by
  have hh := Nat.eq_of_mul_eq_mul_left B.stride h
  simp only [level] at hh
  exact Fin.ext (by omega)

lemma start_inj (B : Board) : Function.Injective (@start B) := by
  intro d e he
  have h := congrArg pos he
  cases d <;> cases e <;> simp only [start] at he h
  case inl.inl i j =>
    simp only [pos,rightSlot] at h
    have hh : B.R*(level i false).val = B.R*(level j false).val := by omega
    have hx := congrArg Prod.fst (Sum.inl.inj he)
    exact congrArg Sum.inl (B.ix.injective (Prod.ext hx (layer_same hh)))
  case inl.inr => simp only [pos,rightSlot,ringSlot] at h; omega
  case inr.inl => simp only [pos,rightSlot,ringSlot] at h; omega
  case inr.inr i j =>
    simp only [pos,ringSlot] at h
    have hx := congrArg Prod.fst (Sum.inl.inj he)
    exact congrArg Sum.inr (B.ri.injective (Prod.ext hx (Fin.ext (by omega))))

lemma finish_inj (B : Board) : Function.Injective (@finish B) := by
  intro d e he
  have h := congrArg pos he
  cases d <;> cases e <;> simp only [finish] at he h
  case inl.inl i j =>
    simp only [pos,leftSlot] at h
    have hh : B.R*(level i true).val = B.R*(level j true).val := by omega
    have hs := layer_same hh
    have hx : B.v i = B.v j := congrArg Prod.fst (Sum.inl.inj he)
    rw [v,v,hs] at hx
    exact congrArg Sum.inl (B.ix.injective (Prod.ext ((B.perm _).injective hx) hs))
  case inl.inr => contradiction
  case inr.inl => contradiction
  case inr.inr i j =>
    simp only [Sum.inr.injEq,Prod.mk.injEq] at he
    exact congrArg Sum.inr he.1

lemma start_end {d e : Link B} : start d ≠ finish e := by
  intro h
  have hh := slot_start d
  rw [h,slot_finish] at hh
  contradiction

lemma determined (ht : tag x = tag y) (hp : pos x = pos y) : x = y := by
  rcases x with ⟨i,k⟩|⟨i,k⟩ <;> rcases y with ⟨j,l⟩|⟨j,l⟩ <;> simp [tag,pos] at *
  all_goals exact ⟨ht,Fin.ext hp⟩

lemma next_unique (h : internal x y) (g : internal x z) : y = z :=
  determined (h.1.symm.trans g.1) (h.2.symm.trans g.2)

lemma prev_unique (h : internal y x) (g : internal z x) : y = z := by
  have ht := h.1.trans g.1.symm
  have hp := h.2.trans g.2.symm
  apply determined ht
  rcases y with ⟨i,k⟩|⟨i,k⟩ <;> rcases z with ⟨j,l⟩|⟨j,l⟩ <;> simp [tag,pos,step] at ht hp ⊢
  · exact hp
  · split_ifs at hp <;> omega

lemma step_parity (h : internal x y) : pos x % 2 ≠ pos y % 2 := by
  rw [← h.2]
  rcases x with ⟨i,k⟩|⟨i,k⟩ <;> simp only [step,pos]
  · omega
  · unfold H
    split <;> omega

lemma step_no_reverse (h : internal x y) (g : internal y x) : False := by
  have ht := h.1
  have hp := h.2
  have hq := g.2
  rcases x with ⟨i,k⟩|⟨i,k⟩ <;> rcases y with ⟨j,l⟩|⟨j,l⟩ <;> simp [tag,pos,step] at ht hp hq
  · omega
  · unfold H at hp hq
    split_ifs at hp hq <;> omega

lemma arc_parity (h : arc x y) : pos x % 2 ≠ pos y % 2 := by
  rcases h with h|⟨d,rfl,rfl⟩
  · exact step_parity h
  · rw [slot_start,slot_finish]
    decide

lemma inside_out (h : internal x y) (g : external x y) : False := by
  obtain ⟨d,rfl,rfl⟩ := g
  exact separate h.1

lemma reverse_forbidden (h : arc x y) (g : arc y x) : False := by
  rcases h with h|⟨d,rfl,rfl⟩ <;> rcases g with g|⟨e,h₁,h₂⟩
  · exact step_no_reverse h g
  · exact separate ((congrArg tag h₁).trans (h.1.symm.trans (congrArg tag h₂.symm)))
  · exact separate g.1.symm
  · exact start_end h₁

lemma adjacent : B.core.Adj x y ↔ arc x y ∨ arc y x := by
  rw [core,SimpleGraph.fromRel_adj]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  rcases h with h|h <;> exact arc_parity h rfl

lemma colors (B : Board) : bip B.core := by
  refine ⟨fun x => decide (pos x % 2 = 0),?_⟩
  intro x y h
  have hp : pos x % 2 ≠ pos y % 2 := by
    rcases adjacent.mp h with h|h
    · exact arc_parity h
    · exact Ne.symm (arc_parity h)
  simp only [ne_eq,decide_eq_decide]
  omega

end SG

