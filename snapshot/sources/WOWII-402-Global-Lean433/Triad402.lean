import Near402

/-! The three-peak construction. Two marked blocks each have a fourth vertex.
The third high vertex misses exactly two ordinary hubs, which see each other instead. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace Triad402
open Finset SimpleGraph Upper402
open Square402 (fibre)

inductive V (r k l : ℕ)
  | sky : V r k l
  | gift : Bool → V r k l
  | peak : Bool → V r k l
  | hub : Fin r → V r k l
  | core : Fin k → V r k l
  | side : Fin k → Bool → V r k l
  | leafPair : Fin l → Bool → V r k l
deriving DecidableEq

open V
variable {r k l : ℕ}

def code : V r k l ≃ Option (Bool ⊕ Square402.V r k l) where
  toFun
    | sky => none
    | gift t => some (.inl t)
    | peak t => some (.inr (.peak t))
    | hub u => some (.inr (.hub u))
    | core i => some (.inr (.core i))
    | side i t => some (.inr (.side i t))
    | leafPair j t => some (.inr (.leafPair j t))
  invFun
    | none => sky
    | some (.inl t) => gift t
    | some (.inr (.peak t)) => peak t
    | some (.inr (.hub u)) => hub u
    | some (.inr (.core i)) => core i
    | some (.inr (.side i t)) => side i t
    | some (.inr (.leafPair j t)) => leafPair j t
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_|x); rfl; cases x with
    | inl b => rfl
    | inr y => cases y <;> rfl

instance : Fintype (V r k l) := Fintype.ofEquiv _ code.symm
instance : Nonempty (V r k l) := ⟨sky⟩

theorem order (r k l : ℕ) : Fintype.card (V r k l) = r + 3*k + 2*l + 5 := by
  rw [Fintype.card_congr code,Fintype.card_option,Fintype.card_sum,Fintype.card_bool,Square402.order]
  omega

variable (f : Fin k → Fin r) (g : Fin l → Fin r) (j : Bool → Fin k) (v : Bool → Fin r)

def rel : V r k l → V r k l → Prop
  | sky,peak _ | peak _,sky | sky,gift _ | gift _,sky
  | sky,side _ _ | side _ _,sky => True
  | sky,hub u | hub u,sky => u ≠ v true ∧ u ≠ v false
  | hub u,hub w => u ≠ w ∧ (u = v true ∧ w = v false ∨ u = v false ∧ w = v true)
  | peak a,peak b => a ≠ b
  | peak a,gift b | gift b,peak a => a = b
  | peak _,hub _ | hub _,peak _ => True
  | peak a,side i t | side i t,peak a => i ≠ j (!a) ∨ t = false
  | gift a,side i t | side i t,gift a => i = j a ∧ t = false
  | hub u,core i | core i,hub u => u = f i
  | hub u,leafPair h _ | leafPair h _,hub u => u = g h
  | core i,side h _ | side h _,core i => i = h
  | leafPair i t,leafPair h b => i = h ∧ t ≠ b
  | _,_ => False

instance : DecidableRel (rel f g j v) := by
  intro x y
  cases x <;> cases y <;> unfold rel <;> infer_instance

def G : SimpleGraph (V r k l) where
  Adj := rel f g j v
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [rel,eq_comm]
    tauto
  loopless := by
    constructor
    intro x
    cases x <;> simp [rel]

instance : DecidableRel (G f g j v).Adj := inferInstanceAs (DecidableRel (rel f g j v))

def H (r k l : ℕ) : Finset (V r k l) := {sky,peak true,peak false}
def U (r k l : ℕ) : Finset (V r k l) := univ.image hub
def W (r k l : ℕ) : Finset (V r k l) :=
  univ.image fun p : Fin k × Bool => side p.1 p.2

theorem ucard (r k l : ℕ) : (U r k l).card = r := by
  unfold U
  rw [card_image_of_injective _ (fun _ _ e => V.hub.inj e),card_univ,Fintype.card_fin]

theorem wcard (r k l : ℕ) : (W r k l).card = k*2 := by
  unfold W
  rw [card_image_of_injective]
  · simp
  · rintro ⟨i,t⟩ ⟨h,b⟩ e
    exact Prod.ext (V.side.inj e).1 (V.side.inj e).2

def pool (r k l : ℕ) := U r k l ∪ W r k l

theorem pool_card (r k l : ℕ) : (pool r k l).card = r + 2*k := by
  have d : Disjoint (U r k l) (W r k l) := by
    simp [Finset.disjoint_left,U,W]
  rw [pool,card_union_of_disjoint d,ucard,wcard]
  omega

theorem np (t : Bool) : (G f g j v).neighborFinset (peak t) =
    insert sky (insert (peak (!t)) (insert (gift t) ((pool r k l).erase (side (j (!t)) true)))) := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | peak a => cases t <;> cases a <;> simp [G,rel,pool,U,W]
  | side i b => cases b <;> simp [G,rel,pool,U,W]
  | gift a => simp [G,rel,pool,U,W];exact eq_comm
  | _ => simp [G,rel,pool,U,W]

theorem nk : (G f g j v).neighborFinset sky =
    insert (peak true) (insert (peak false) (insert (gift true) (insert (gift false)
      (((pool r k l).erase (hub (v true))).erase (hub (v false)))))) := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | peak t => cases t <;> simp [G,rel,pool,U,W]
  | gift t => cases t <;> simp [G,rel,pool,U,W]
  | _ => simp [G,rel,pool,U,W,and_comm]

theorem dp (t : Bool) : (G f g j v).degree (peak t) = r+2*k+2 := by
  rw [← card_neighborFinset_eq_degree,np]
  rw [card_insert_of_notMem (by simp [pool,U,W]),card_insert_of_notMem (by simp [pool,U,W]),
    card_insert_of_notMem (by simp [pool,U,W]),card_erase_of_mem (by simp [pool,U,W]),pool_card]
  have := (j t).isLt
  omega

theorem dk (hv : Function.Injective v) : (G f g j v).degree sky = r+2*k+2 := by
  have e := hv.ne (show false ≠ true by decide)
  rw [← card_neighborFinset_eq_degree,nk]
  rw [card_insert_of_notMem (by simp [pool,U,W]),card_insert_of_notMem (by simp [pool,U,W]),
    card_insert_of_notMem (by simp [pool,U,W]),card_insert_of_notMem (by simp [pool,U,W]),
    card_erase_of_mem (by simp [pool,U,W,e]),card_erase_of_mem (by simp [pool,U,W]),pool_card]
  have p := (j true).isLt
  omega

theorem nc (i : Fin k) : (G f g j v).neighborFinset (core i) =
    {hub (f i),side i false,side i true} := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | side h t => cases t <;> simp [G,rel,eq_comm]
  | _ => simp [G,rel]

theorem nl (m : Fin l) (t : Bool) : (G f g j v).neighborFinset (leafPair m t) =
    {hub (g m),leafPair m (!t)} := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | leafPair i b => cases t <;> cases b <;> simp [G,rel,eq_comm]
  | _ => simp [G,rel]

theorem ng (t : Bool) : (G f g j v).neighborFinset (gift t) =
    {sky,peak t,side (j t) false} := by
  ext x
  rw [mem_neighborFinset]
  cases x <;> simp [G,rel]

theorem dc (i : Fin k) : (G f g j v).degree (core i) = 3 := by
  rw [← card_neighborFinset_eq_degree,nc]
  simp

theorem dg (t : Bool) : (G f g j v).degree (gift t) = 3 := by
  rw [← card_neighborFinset_eq_degree,ng]
  simp

theorem dl (m : Fin l) (t : Bool) : (G f g j v).degree (leafPair m t) = 2 := by
  rw [← card_neighborFinset_eq_degree,nl]
  simp

#print axioms order
#print axioms dp
#print axioms dk
end Triad402
