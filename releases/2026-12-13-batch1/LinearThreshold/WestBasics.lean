module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace West
open Finset

set_option linter.unusedSectionVars false

noncomputable def perms (V : Type) [Fintype V] : Finset (Equiv.Perm V) := by
  letI := Fintype.ofFinite (Equiv.Perm V)
  exact univ

@[simp] theorem mem_perms {V : Type} [Fintype V] (p : Equiv.Perm V) : p ∈ perms V := by
  simp [perms]

theorem perms_pos (V : Type) [Fintype V] : 0 < (perms V).card :=
  card_pos.mpr ⟨Equiv.refl _, mem_perms _⟩

theorem bound_bi {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {k : ℕ} (h : ∀ x ∈ s, (f x).card ≤ k) : (s.biUnion f).card ≤ s.card * k := by
  apply le_trans card_biUnion_le
  simpa only [smul_eq_mul] using sum_le_card_nsmul s (fun x => (f x).card) k h

theorem trans_count {α β : Type} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [DecidableRel' : ∀ a b, Decidable (R a b)] :
    (∑ a ∈ s, (t.filter (R a)).card) = ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  simp only [card_filter]
  exact sum_comm

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V

def row (p : Perm) (i : I) : Finset V := univ.filter (fun x => (p x).1 = i)

@[simp] theorem mem_row {p : Perm} {i : I} {x : V} : x ∈ row p i ↔ (p x).1 = i := by
  simp [row]

@[simp] theorem row_card (p : Perm) (i : I) : (row p i).card = Fintype.card J := by
  rw [← card_univ]
  refine card_nbij' (fun x => (p x).2) (fun j => p.symm (i,j)) ?_ ?_ ?_ ?_
  · intro x _; exact mem_univ _
  · intro j _; simp
  · intro x hx
    show p.symm (i, (p x).2) = x
    rw [← mem_row.mp hx]
    exact p.symm_apply_apply _
  · intro j _; simp

def neighbors (P : Finset Perm) (x : V) : Finset V :=
  (P.biUnion fun p => row p (p x).1).erase x

@[simp] theorem mem_neighbors {P : Finset Perm} {x y : V} :
    y ∈ neighbors P x ↔ y ≠ x ∧ ∃ p ∈ P, (p y).1 = (p x).1 := by
  simp [neighbors]

theorem neighbors_bound (P : Finset Perm) (x : V) :
    (neighbors P x).card ≤ P.card * Fintype.card J := by
  exact le_trans (card_le_card (erase_subset _ _)) (bound_bi _ _ (by simp))

theorem neighbors_symm {P : Finset Perm} {x y : V} (h : y ∈ neighbors P x) :
    x ∈ neighbors P y := by
  obtain ⟨hne,p,hp,h⟩ := mem_neighbors.mp h
  exact mem_neighbors.mpr ⟨hne.symm,p,hp,h.symm⟩

def pairs (P : Finset Perm) : Finset (V × V) :=
  univ.biUnion (fun x => {x} ×ˢ neighbors P x)

@[simp] theorem mem_pairs {P : Finset Perm} {x y : V} :
    (x,y) ∈ pairs P ↔ y ∈ neighbors P x := by
  simp [pairs]

theorem pairs_bound (P : Finset Perm) :
    (pairs P).card ≤ Fintype.card V * (P.card * Fintype.card J) := by
  rw [← card_univ]
  exact bound_bi _ _ (by simpa only [card_product, card_singleton, one_mul] using
    fun x (_ : x ∈ (univ : Finset V)) => neighbors_bound P x)

def bad (P : Finset Perm) (p : Perm) : Finset (V × V) :=
  (pairs P).filter (fun t => (p t.1).1 = (p t.2).1)

@[simp] theorem mem_bad {P : Finset Perm} {p : Perm} {x y : V} :
    (x,y) ∈ bad P p ↔ y ∈ neighbors P x ∧ (p x).1 = (p y).1 := by
  simp only [bad, mem_filter, mem_pairs]

noncomputable def near (P : Finset Perm) (K : ℕ) : Finset Perm :=
  (perms V).filter fun p => (bad P p).card ≤ K

@[simp] theorem mem_near {P : Finset Perm} {K : ℕ} {p : Perm} :
    p ∈ near P K ↔ (bad P p).card ≤ K := by
  simp [near]

def swap (p : Perm) (x z : V) : Perm := (Equiv.swap x z).trans p

@[simp] theorem swap_twice (p : Perm) (x z : V) : swap (swap p x z) x z = p := by
  ext v <;> simp [swap, Equiv.swap_apply_self]

end West

