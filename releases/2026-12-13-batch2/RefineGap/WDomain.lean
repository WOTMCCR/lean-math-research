module
public import HDomain

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


abbrev Cell := Bool ⊕ Unit
abbrev IJ (n : ℕ) := Fin n × Fin n
abbrev PointSet (n : ℕ) := Fin n ⊕ IJ n × Cell
abbrev Subrow (n : ℕ) := (Fin (n-1) × Cell) ⊕ (Bool × Bool)
abbrev Row (n : ℕ) := IJ n × Subrow n

def base (ij : IJ n) : PointSet n := .inr (ij, .inl false)
def mid (ij : IJ n) : PointSet n := .inr (ij, .inl true)
def top (ij : IJ n) : PointSet n := .inr (ij, .inr ())

def tri (ij : IJ n) : Cell → Finset (PointSet n)
  | .inl false => {base ij,mid ij}
  | .inl true => {base ij,top ij}
  | .inr () => {mid ij,top ij}

def entry (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Row n) : Finset (PointSet n) :=
  let ij := r.1
  match r.2 with
  | .inl (_,c) => tri ij c
  | .inr (a,b) =>
    if ij.1 ≠ ij.2 ∧ ¬G.Adj ij.1 ij.2 then
      if a then
        if b then {Sum.inl ij.1,Sum.inl ij.2} else tri ij (.inr ())
      else tri ij (.inl b)
    else
      if a then tri ij (.inr ())
      else if b then {Sum.inl ij.1,base ij} else {Sum.inl ij.2,base ij}

/-- An input is an exact re-indexing of the explicitly specified rows. -/
def encodes (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Input) : Prop :=
  ∃ pt : PointSet n ≃ Fin P.n, ∃ ix : Row n ≃ Fin P.m,
    ∀ j, P.line (ix j) = (entry G j).image pt

/-- The initial state is uniform. There is no bound on the state alphabet
or on the dependence of an update on the entire multiset of neighbor states. -/
def states {V : Type} (J : SimpleGraph V) [Fintype V] [DecidableRel J.Adj]
    {X : Type} (z : X) (step : ℕ → X → Multiset X → X) : ℕ → V → X
  | 0 => fun _ => z
  | i+1 => fun x => step i (states J z step i x)
      ((J.neighborFinset x).val.map (states J z step i))

def blind {V W : Type} (J : SimpleGraph V) (K : SimpleGraph W)
    [Fintype V] [Fintype W] [DecidableRel J.Adj] [DecidableRel K.Adj] : Prop :=
  ∀ (X : Type) (z : X) (step : ℕ → X → Multiset X → X) (i : ℕ),
    univ.val.map (states J z step i) = univ.val.map (states K z step i)

end WG
