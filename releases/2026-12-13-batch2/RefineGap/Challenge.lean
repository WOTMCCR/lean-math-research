/-
Copyright 2025-2026 The Formal Conjectures Authors.
Reassembled definitions from FormalConjecturesForMathlib/Combinatorics/SimpleGraph
at 8d74a57aadafa82413b97f04af34c2b363427eef. Apache-2.0; see LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph. This is the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Calculate the limit: The number of edges (Sum of degrees / 2)
  letI limit := G.edgeFinset.card

  -- The set of all multisets of degrees that sum to less than or equal to `limit`
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

end SimpleGraph

namespace HG
open Finset SimpleGraph

/-- A labelled family; empty ground sets and empty index sets are allowed. -/
structure Input where
  n : ℕ
  m : ℕ
  line : Fin m → Finset (Fin n)
  proper : ∀ j, 2 ≤ (line j).card

def hits (P : Input) (S : Finset (Fin P.n)) : Prop :=
  ∀ j, ∃ x ∈ P.line j, x ∈ S

noncomputable def tau (P : Input) : ℕ := sInf {u | ∃ S, hits P S ∧ S.card = u}

def inc (P : Input) : ℕ := ∑ j, (P.line j).card

def tiles (P : Input) : ℕ := P.n + inc P + 3

def tips (P : Input) (k : ℕ) : ℕ := 2*(P.n+3*k)+P.m+2+3*tiles P

abbrev Point (P : Input) (k : ℕ) := Fin P.n ⊕ Fin (3*k)

set_option deriving.decEq.linear_construction_threshold 100 in
inductive Node (P : Input) (k : ℕ)
  | hub
  | fst
  | snd
  | x (u : Point P k)
  | l (u : Point P k)
  | r (u : Point P k)
  | y (j : Fin P.m)
  | leaf (j : Fin P.m)
  | p (i : Fin (tiles P))
  | a (i : Fin (tiles P))
  | b (i : Fin (tiles P))
  | c (i : Fin (tiles P))
  | ta (i : Fin (tiles P))
  | tb (i : Fin (tiles P))
  | tc (i : Fin (tiles P))
deriving DecidableEq

open Node
variable {P : Input} {k : ℕ}

def allNodes (P : Input) (k : ℕ) : Finset (Node P k) :=
  {hub,fst,snd} ∪ univ.image x ∪ univ.image l ∪ univ.image r ∪
  univ.image y ∪ univ.image leaf ∪ univ.image p ∪ univ.image a ∪
  univ.image b ∪ univ.image c ∪ univ.image ta ∪ univ.image tb ∪ univ.image tc

instance (P : Input) (k : ℕ) : Fintype (Node P k) :=
  ⟨allNodes P k,by
    intro w
    unfold allNodes
    cases w with
    | hub =>
      iterate 12 apply mem_union_left
      simp
    | fst =>
      iterate 12 apply mem_union_left
      simp
    | snd =>
      iterate 12 apply mem_union_left
      simp
    | x u =>
      iterate 11 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | l u =>
      iterate 10 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | r u =>
      iterate 9 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | y u =>
      iterate 8 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | leaf u =>
      iterate 7 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | p u =>
      iterate 6 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | a u =>
      iterate 5 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | b u =>
      iterate 4 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | c u =>
      iterate 3 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | ta u =>
      iterate 2 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | tb u =>
      iterate 1 apply mem_union_left
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    | tc u =>
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)⟩

def lineP (P : Input) (k : ℕ) (j : Fin P.m) : Finset (Point P k) :=
  (P.line j).image Sum.inl

def atPoint (u : Point P k) : Finset (Fin P.m) :=
  univ.filter fun j => u ∈ lineP P k j

def nbr : Node P k → Finset (Node P k)
  | .hub => {fst,snd} ∪ univ.image x ∪ univ.image p
  | .fst => {hub}
  | .snd => {hub}
  | .x u => {hub,l u,r u} ∪ (atPoint u).image y
  | .l u => {x u}
  | .r u => {x u}
  | .y j => insert (leaf j) ((lineP P k j).image x)
  | .leaf j => {y j}
  | .p i => {hub,a i,c i}
  | .a i => {p i,b i,ta i}
  | .b i => {a i,c i,tb i}
  | .c i => {b i,p i,tc i}
  | .ta i => {a i}
  | .tb i => {b i}
  | .tc i => {c i}

set_option maxHeartbeats 1600000 in
def graph (P : Input) (k : ℕ) : SimpleGraph (Node P k) where
  Adj v w := w ∈ nbr v
  symm := ⟨by
      intro v w h
      cases v with
      | hub =>
        rw [nbr, mem_union, mem_union, mem_insert, mem_singleton, mem_image, mem_image] at h
        rcases h with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [nbr]
      | fst =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | snd =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | x u =>
        rw [nbr, mem_union, mem_insert, mem_insert, mem_singleton, mem_image] at h
        rcases h with (rfl | rfl | rfl) | ⟨j,hj,rfl⟩
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨u,mem_univ _,rfl⟩))
        · simp [nbr]
        · simp [nbr]
        · exact mem_insert_of_mem (mem_image.mpr ⟨u,(mem_filter.mp hj).2,rfl⟩)
      | l u =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | r u =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | y j =>
        rw [nbr, mem_insert, mem_image] at h
        rcases h with rfl | ⟨u,hu,rfl⟩
        · simp [nbr]
        · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩)
      | leaf u =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | p u =>
        simp [nbr] at h
        rcases h with rfl | rfl | rfl <;> simp [nbr]
      | a u =>
        simp [nbr] at h
        rcases h with rfl | rfl | rfl <;> simp [nbr]
      | b u =>
        simp [nbr] at h
        rcases h with rfl | rfl | rfl <;> simp [nbr]
      | c u =>
        simp [nbr] at h
        rcases h with rfl | rfl | rfl <;> simp [nbr]
      | ta u =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | tb u =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]
      | tc u =>
        simp [nbr] at h
        rcases h with rfl; simp [nbr]⟩
  loopless := ⟨by intro v; cases v <;> simp [nbr]⟩

instance (P : Input) (k : ℕ) : DecidableRel (graph P k).Adj :=
  fun v w => inferInstanceAs (Decidable (w ∈ nbr v))

/-- Every nonempty induced subgraph has a vertex of degree at most two. -/
def sparse {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ U : Finset V, U.Nonempty → ∃ v ∈ U, (U.filter (G.Adj v)).card ≤ 2

/-- An explicit two-coloring exists. -/
def bipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ v w, G.Adj v w → color v ≠ color w

/-- A specified center with eccentricity at most four. -/
def centered {V : Type} (G : SimpleGraph V) (z : V) : Prop :=
  ∀ v, ∃ w : G.Walk z v, w.length ≤ 4

end HG

namespace HG.Mask
open Finset SimpleGraph


/-- Original points, two anchors, and their two private partners. -/
abbrev Raw (n : ℕ) := Fin n ⊕ (Bool × Bool)

/-- Two fixed pairs and a two-pair switch for each ordered pair of original points. -/
abbrev Slot (n : ℕ) := Bool ⊕ ((Fin n × Fin n) × Bool)

structure Labels (n : ℕ) where
  pt : Raw n ≃ Fin (n+4)
  ix : Slot n ≃ Fin (2+n*n*2)

variable {n : ℕ}

def clique (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Decidable (clique G S) := by unfold clique; infer_instance

def width (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (univ.powerset.filter (clique G)).sup Finset.card

def anchor (b : Bool) : Raw n := .inr (b, false)

def partner (b : Bool) : Raw n := .inr (b, true)

def pair (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Slot n → Finset (Raw n)
  | .inl b => {anchor b, partner b}
  | .inr ((i,j),b) =>
    if i ≠ j ∧ ¬G.Adj i j then
      if b then {Sum.inl i, Sum.inl j} else {anchor true, anchor false}
    else
      if b then {Sum.inl i, anchor true} else {Sum.inl j, anchor false}

abbrev encode (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Input where
  n := n + 4
  m := 2 + n*n*2
  line j := (pair G (L.ix.symm j)).image L.pt
  proper j := by
    rw [card_image_of_injective _ L.pt.injective]
    rcases L.ix.symm j with b|⟨⟨x,y⟩,b⟩
    · simp [pair,anchor,partner]
    · by_cases h : x ≠ y ∧ ¬G.Adj x y
      · cases b
        · simp [pair,h,anchor]
        · simp [pair,h]
      · cases b <;> simp [pair,h,anchor]

end HG.Mask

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

namespace RefineGap
open Finset SimpleGraph HG HG.Mask WG

/-- Every source graph admits indexed points and rows of this exact form. -/
theorem coding {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ P, encodes G P := by
  sorry

/-- Uniform frequencies, row sizes, dimensions and exact hitting number. -/
theorem balance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {P : Input} (h : encodes G P) :
    P.n = n+n*n*3 ∧ P.m = n*n*(3*n+1) ∧
    (∀ j, (P.line j).card = 2) ∧
    (∀ w, (univ.filter fun j => w ∈ P.line j).card = 2*n) ∧
    tau P + width G = n+n*n*2 := by
  sorry

/-- A connected, bipartite, 2-degenerate graph of radius at most four. -/
theorem shape {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P : Input} (h : encodes G P) (k : ℕ) :
    (graph P k).Connected ∧ bipartite (graph P k) ∧ centered (graph P k) Node.hub ∧
    sparse (graph P k) := by
  sorry

/-- Both comparisons for the same finite reduction, without directed subtraction. -/
theorem recognition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {P : Input} (h : encodes G P) (r : ℕ) (hr : r ≤ n) :
    let J := graph P (n+n*n*2-r)
    J.kDominationNumber 2 + width G = J.annihilationNumber + 1 + r ∧
    (J.kDominationNumber 2 ≤ J.annihilationNumber + 1 ↔ r ≤ width G) ∧
    (J.kDominationNumber 2 = J.annihilationNumber + 1 ↔ r = width G) := by
  sorry

/-- Uniform initial state; arbitrary multiset-dependent updates at every round. -/
theorem indistinguishable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hn : 2 ≤ n) {P Q : Input} (h : encodes G P)
    (f : encodes H Q) (k : ℕ) :
    blind (graph P k) (graph Q k) := by
  sorry

/-- A full interval of linearly many values inside one message-equivalence class. -/
theorem interval (t k : ℕ) :
    ∃ P : Fin (t+1) → Input,
      (∀ i j, blind (graph (P i) k) (graph (P j) k)) ∧
      ∀ i, let J := graph (P i) k
           Fintype.card (Node (P i) k) = 156*t + 9*k + 24 ∧
           J.edgeFinset.card = 180*t + 9*k + 26 ∧
           J.Connected ∧ bipartite J ∧ centered J Node.hub ∧ sparse J ∧
           J.annihilationNumber = 108*t + 7*k + 16 ∧
           J.kDominationNumber 2 = 111*t + 6*k + 17 + i.val := by
  sorry

end RefineGap
