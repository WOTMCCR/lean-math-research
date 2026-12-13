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
public import Mathlib.Data.Fintype.Sigma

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

namespace SG
open Finset SimpleGraph

def bip {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Bool, ∀ v w, G.Adj v w → f v ≠ f w

def diss {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → y = z

def best {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ S, diss G S → S.card ≤ d) ∧ ∃ S, diss G S ∧ S.card = d

section Completion
variable {V : Type} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

abbrev Fringe := (v : V) × Fin (3 - J.degree v)
abbrev Full := V ⊕ Fringe J

def tied : Full J → Full J → Prop
  | .inl v, .inl w => J.Adj v w
  | .inl v, .inr w => v = w.1
  | .inr v, .inl w => v.1 = w
  | .inr _, .inr _ => False

instance : DecidableRel (tied J) := by
  intro x y
  cases x <;> cases y <;> simp only [tied] <;> infer_instance

def complete : SimpleGraph (Full J) where
  Adj := tied J
  symm := ⟨by
    intro v w h
    cases v <;> cases w
    · exact (J.adj_comm _ _).mp h
    · exact Eq.symm h
    · exact Eq.symm h
    · exact h⟩
  loopless := ⟨by
    intro v h
    cases v
    · exact J.loopless.irrefl _ h
    · exact h⟩

instance : DecidableRel (complete J).Adj := inferInstanceAs (DecidableRel (tied J))
end Completion

/-- Labels for the fibre paths, permutation layers and individually attached rings.
The index data are bijections, so no incidence assumptions are hidden in the labels. -/
structure Board where
  n : ℕ
  d : ℕ
  R : ℕ
  stride : 0 < R
  positive : 0 < d
  root : Fin n
  ix : Fin (n*d) ≃ Fin n × Fin d
  ri : Fin (n*(d-1)) ≃ Fin n × Fin (d-1)
  perm : Fin d → Equiv.Perm (Fin n)
  free : ∀ a v, v ≠ perm a v

namespace Board
variable {B : Board}

abbrev m (B : Board) := B.n*B.d
abbrev t (B : Board) := B.n*(B.d-1)
def u (B : Board) (j : Fin B.m) := (B.ix j).1
def v (B : Board) (j : Fin B.m) := B.perm (B.ix j).2 (B.ix j).1

def changeMap (B : Board) (p : Fin B.d → Equiv.Perm (Fin B.n)) (h : ∀ a u, u ≠ p a u) :
    Board := { B with perm := p, free := h }

def src (B : Board) : SimpleGraph (Fin B.n) :=
  SimpleGraph.fromRel fun i j => ∃ e, B.u e = i ∧ B.v e = j

def alone (B : Board) (S : Finset (Fin B.n)) : Prop :=
  ∀ j, B.u j ∈ S → B.v j ∉ S

instance (B : Board) (S : Finset (Fin B.n)) : Decidable (B.alone S) := by
  unfold alone
  infer_instance

def alpha (B : Board) : ℕ := (univ.powerset.filter B.alone).sup Finset.card

abbrev K (B : Board) := B.R*(B.d*2)
abbrev L (B : Board) := 6*B.K+2
abbrev H (B : Board) := 6*B.R+4
abbrev Place (B : Board) := (Fin B.n × Fin B.L) ⊕ (Fin B.t × Fin B.H)
abbrev Link (B : Board) := Fin B.m ⊕ Fin B.t

def tag : Place B → Fin B.n ⊕ Fin B.t
  | .inl (i,_) => .inl i
  | .inr (j,_) => .inr j

def pos : Place B → ℕ
  | .inl (_,i) => i.val
  | .inr (_,j) => j.val

def step : Place B → ℕ
  | .inl (_,i) => i.val + 1
  | .inr (_,j) => if j.val+1 = B.H then 0 else j.val+1

def internal (x y : Place B) : Prop := tag x = tag y ∧ step x = pos y

def level (j : Fin B.m) (c : Bool) : Fin (B.d*2) :=
  ⟨(B.ix j).2.val*2 + c.toNat,by
    have h := Nat.mul_le_mul_right 2 (show (B.ix j).2.val+1 ≤ B.d from (B.ix j).2.isLt)
    rw [Nat.succ_mul] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (show c.toNat < 2 by cases c <;> decide) _) h⟩

def rightSlot (j : Fin B.m) : Fin B.L :=
  ⟨6*(B.R*(level j false).val)+4,by
    have h := Nat.mul_le_mul_left 6
      (show B.R*(level j false).val+1 ≤ B.R*(B.d*2) from
        Nat.mul_lt_mul_of_pos_left (level j false).isLt B.stride)
    rw [Nat.mul_succ] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 6) _)
      (h.trans (Nat.le_add_right _ 2))⟩

def leftSlot (j : Fin B.m) : Fin B.L :=
  ⟨6*(B.R*(level j true).val)+1,by
    have h := Nat.mul_le_mul_left 6
      (show B.R*(level j true).val+1 ≤ B.R*(B.d*2) from
        Nat.mul_lt_mul_of_pos_left (level j true).isLt B.stride)
    rw [Nat.mul_succ] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 6) _)
      (h.trans (Nat.le_add_right _ 2))⟩

def ringSlot (j : Fin B.t) : Fin B.L :=
  ⟨6*(B.ri j).2.val,by
    have h := Nat.le_trans (show (B.ri j).2.val ≤ B.d from
        Nat.le_trans (Nat.le_of_lt (B.ri j).2.isLt) (Nat.sub_le _ _))
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
        (Nat.le_mul_of_pos_left _ B.stride))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 6 h) (Nat.lt_add_of_pos_right (by decide : 0 < 2))⟩

def start : Link B → Place B
  | .inl j => .inl (B.u j, rightSlot j)
  | .inr j => .inl ((B.ri j).1,ringSlot j)

def finish : Link B → Place B
  | .inl j => .inl (B.v j, leftSlot j)
  | .inr j => .inr (j,⟨3,Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 _)⟩)

def external (x y : Place B) : Prop := ∃ d : Link B, start d = x ∧ finish d = y

def arc (x y : Place B) : Prop := internal x y ∨ external x y

instance (B : Board) : DecidableRel (@arc B) := by
  intro x y
  unfold arc internal external
  infer_instance

def core (B : Board) : SimpleGraph B.Place := SimpleGraph.fromRel arc

instance (B : Board) : DecidableRel B.core.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (@arc B)).Adj)

abbrev out (B : Board) := complete B.core

def order (B : Board) := B.n*B.L + B.t*B.H
def size (B : Board) := B.n*(6*B.K+1) + B.m + B.t*(B.H+1)
def load (B : Board) := B.n*(4*B.K+1) + B.t*(4*B.R+2)

end Board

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

end SG

namespace CoverGap
open Finset SimpleGraph SG SG.Board

/-- The path/ring board has a completely known dissociation number. -/
theorem capacity (B : Board) :
    Fintype.card B.Place = B.order ∧ B.core.edgeFinset.card = B.size ∧
    (∀ x, B.core.degree x ≤ 3) ∧ best B.core (B.load + B.alpha) := by
  sorry

/-- Both graph invariants after completion by leaves, with no divisibility hypothesis. -/
theorem transfer (B : Board) :
    B.out.kDominationNumber 2 + (B.load + B.alpha) =
      Fintype.card (Fringe B.core) + B.order ∧
    B.out.annihilationNumber = Fintype.card (Fringe B.core) + B.size / 3 ∧
    3*B.order + B.m = 3*B.load + B.size + 2*B.n + B.t := by
  sorry

/-- A calibration by source order gives an exact-value and a threshold reduction. -/
theorem recognition (B : Board) (k : ℕ) (ht : B.n = 3*k+3) :
    B.out.kDominationNumber 2 + B.alpha = B.out.annihilationNumber + 1 + k ∧
    (B.out.kDominationNumber 2 ≤ B.out.annihilationNumber + 1 ↔ k ≤ B.alpha) ∧
    (B.out.kDominationNumber 2 = B.out.annihilationNumber + 1 ↔ k = B.alpha) := by
  sorry

/-- The output is bipartite of degrees one or three; connected inputs stay connected. -/
theorem shape (B : Board) :
    bip B.out ∧ (∀ x, B.out.degree x = 1 ∨ B.out.degree x = 3) ∧
    (B.src.Connected → B.out.Connected) ∧
    Fintype.card (Fringe B.core) = 3*B.order-2*B.size ∧
    B.out.edgeFinset.card = Fintype.card (Fringe B.core) + B.size := by
  sorry

/-- All anonymous multiset recursions have the same state multiset on any rewiring
by fixed-point-free permutations of the same sheets. -/
theorem indistinguishable (B : Board) (p : Fin B.d → Equiv.Perm (Fin B.n))
    (hp : ∀ a x, x ≠ p a x) :
    blind B.out (B.changeMap p hp).out := by
  sorry

/-- Strong girth statement: every nonempty induced subgraph of minimum degree at
least two has at least 6R-2 vertices. A cycle's vertex set is such a set. -/
theorem girth (B : Board) (U : Finset (Full B.core)) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, B.out.Adj x y ∧ B.out.Adj x z ∧ y ≠ z) :
    6*B.R-2 ≤ U.card := by
  sorry

end CoverGap
