module
public import Spines

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x y z : V}
  {i j : ℕ}

def Spine.Internal (P : Spine G S x y) (z : V) : Prop :=
  ∃ i, 0 < i ∧ i < P.k ∧ P.val i = z

/-- Three positive-length simple paths from a to b, with no common
internal vertex and at most one length-one path. -/
structure Theta (G : SimpleGraph V) [Fintype V] where
  a : V
  b : V
  ne : a ≠ b
  arm : Fin 3 → Spine G univ a b
  apart : ∀ i j, i ≠ j → ∀ z, (arm i).Internal z → ¬(arm j).Internal z
  simple : ∀ i j, i ≠ j → 3 ≤ (arm i).k + (arm j).k

/-- In a simple theta the three sets of edges are disjoint. The edge
count condition therefore excludes every extra edge. -/
def PureOneTheta (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∃ T : Theta G,
    (∀ i, (T.arm i).k % 4 = 1) ∧
    (∀ v, v = T.a ∨ v = T.b ∨ ∃ i, (T.arm i).Internal v) ∧
    G.edgeFinset.card = (T.arm 0).k + (T.arm 1).k + (T.arm 2).k

namespace Spine

lemma ne_start (P : Spine G S x y) (hi : 0 < i) (hu : i ≤ P.k) : P.val i ≠ x := by
  intro he
  have := P.inj i hu 0 (Nat.zero_le _) (he.trans P.start.symm)
  omega

lemma ne_last (P : Spine G S x y) (hi : i < P.k) : P.val i ≠ y := by
  intro he
  have := P.inj i hi.le _ (le_refl _) (he.trans P.last.symm)
  omega

lemma Internal.ne_start {P : Spine G S x y} (h : P.Internal z) : z ≠ x := by
  obtain ⟨i,hi,hk,rfl⟩ := h
  exact P.ne_start hi hk.le

lemma Internal.ne_last {P : Spine G S x y} (h : P.Internal z) : z ≠ y := by
  obtain ⟨i,_,hk,rfl⟩ := h
  exact P.ne_last hk

lemma origin (P : Spine G S x y) (hi : i ≤ P.k) :
    P.val i = x ∨ P.val i = y ∨ P.Internal (P.val i) := by
  by_cases h : i = 0
  · subst i;exact .inl P.start
  by_cases h' : i = P.k
  · subst i;exact .inr (.inl P.last)
  exact .inr (.inr ⟨i,by omega,by omega,rfl⟩)

lemma step_first (P : Spine G S x y) (hne : x ≠ y) : G.Adj x (P.val 1) := by
  have h := P.edge 0 (P.nonzero hne)
  rwa [P.start] at h

lemma step_last (P : Spine G S x y) (hne : x ≠ y) : G.Adj y (P.val (P.k-1)) := by
  have hn := P.nonzero hne
  have h := P.edge (P.k-1) (by omega)
  rw [show P.k-1+1 = P.k by omega,P.last] at h
  exact h.symm

variable [DecidableEq V]

def middle (P : Spine G S x y) : Finset V :=
  (range (P.k-1)).image (fun i => P.val (i+1))

lemma mem_middle {P : Spine G S x y} : z ∈ P.middle ↔ P.Internal z := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    exact ⟨i+1,by omega,by omega,rfl⟩
  · rintro ⟨i,hi,hk,rfl⟩
    exact mem_image.mpr ⟨i-1,mem_range.mpr (by omega),congrArg P.val (by omega)⟩

lemma sum_middle (P : Spine G S x y) (f : V → ℕ) :
    ∑ z ∈ P.middle, f z = ∑ i ∈ range (P.k-1), f (P.val (i+1)) := by
  refine sum_image ?_
  intro a ha b hb he
  have := mem_range.mp ha
  have := mem_range.mp hb
  have := P.inj (a+1) (by omega) (b+1) (by omega) he
  omega

lemma card_middle (P : Spine G S x y) : P.middle.card = P.k-1 := by
  simpa using P.sum_middle (fun _ => 1)

end Spine
end Equality
