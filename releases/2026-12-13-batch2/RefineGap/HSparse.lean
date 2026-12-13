module
public import HWeights

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}


def level : Node P k → ℕ
  | .hub => 3
  | .x _ | .p _ => 2
  | .y _ | .a _ | .b _ | .c _ => 1
  | _ => 0

lemma residual (hp : ∀ j, (P.line j).card = 2) (v : Node P k) :
    ((nbr v).filter (fun w => level v ≤ level w)).card ≤ 2 := by
  cases v with
  | y j =>
    simp only [nbr,filter_insert,filter_image]
    simp [level,card_image_of_injective _ (show Function.Injective (@x P k) by intro u w e; cases e; rfl),
      mass,hp]
  | hub => simp [nbr,level,filter_union,filter_insert,filter_image]
  | x u => simp [nbr,level,filter_insert,filter_image]
  | p i | a i | b i | c i => rw [nbr,filter_insert,filter_insert,filter_singleton]; simp [level]
  | _ => simp [nbr,level]

lemma degen (k : ℕ) (hp : ∀ j, (P.line j).card = 2) : sparse (graph P k) := by
  intro U hU
  obtain ⟨v,hv,hmin⟩ := exists_min_image U level hU
  refine ⟨v,hv,le_trans (card_le_card ?_) (residual hp v)⟩
  intro w hw
  obtain ⟨hw,ha⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨adj.mp ha,hmin w hw⟩

end HG
