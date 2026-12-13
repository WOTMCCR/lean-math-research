module
public import XArm

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma Thin.filter (h : Thin G U x r) : U.filter (G.Adj x) = {r} := by
  ext v
  simp only [mem_filter,mem_singleton]
  exact ⟨fun ⟨hv,ha⟩ => h.2.2.2 v hv ha,by rintro rfl;exact ⟨h.2.1,h.2.2.1⟩⟩

omit [DecidableEq V] in
lemma leaf_test (a : Ink) (b : Bool) :
    Can a (lamp b) ↔ a = .free ∨ (a = .one ∧ b = true) := by
  cases a <;> cases b <;> simp [Can,lamp,Ink.owed]

omit [DecidableEq V] in
lemma Thin.safe (h : Thin G U x r) :
    Safe G U {x} k w ↔ (w x = false → k x = .free ∨ (k x = .one ∧ w r = true)) := by
  simp [Safe,coins,h.filter,leaf_test]

omit [DecidableEq V] in
lemma Thin.coins (h : Thin G U x r) : coins G {x} w r = lamp (w x) := by
  rw [CGap.coins,sum_filter,sum_singleton,ite_eq_left h.2.2.1.symm]

lemma Thin.arm (h : Thin G U x r) (k : V → Ink) :
    Arm G U {x} r k (leafSig (k x)) (leafTick (k x)) := by
  refine ⟨h.block,?_,?_,?_,?_⟩
  · intro w hw
    rw [h.safe] at hw
    cases e : k x <;> cases f : w x <;> simp [e,f,leafTick,off,dim] at *
  · intro w hw he he'
    rw [h.safe] at hw
    rw [h.coins]
    cases e : k x <;> cases f : w x <;>
      simp [e,f,he,leafTick,leafSig,Sig.gift,off,dim,lamp] at *
  · intro w hw
    let b : V → Bool := fun v => if v = x then decide (leafTick (k x) = 0) else w v
    have hb : b r = true := by simp [b,h.2.2.1.ne.symm,hw]
    refine ⟨b,fun v hv => by simp [b,show v ≠ x from
      fun e => (mem_sdiff.mp hv).2 (mem_singleton.mpr e)],?_,?_⟩
    · rw [h.safe,hb]
      cases e : k x <;> simp [b,e,leafTick]
    · cases e : k x <;> simp [off,b,e,leafTick,dim]
  · intro w hw hn
    let b : V → Bool := fun v => if v = x then decide (leafTick (k x) = 0) else w v
    have hb : b r = false := by simp [b,h.2.2.1.ne.symm,hw]
    refine ⟨b,fun v hv => by simp [b,show v ≠ x from
      fun e => (mem_sdiff.mp hv).2 (mem_singleton.mpr e)],?_,?_,?_⟩
    · rw [h.safe,hb]
      cases e : k x <;> simp [b,e,leafTick,leafSig] at hn ⊢
    · cases e : k x <;> simp [off,b,e,leafTick,dim]
    · rw [h.coins]
      cases e : k x <;> simp [b,e,leafTick,leafSig,Sig.gift,lamp] at hn ⊢

end CGap
