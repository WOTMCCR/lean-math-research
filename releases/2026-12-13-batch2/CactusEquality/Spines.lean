module
public import RingTools

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} {S U : Finset V} {x y z : V}

/-- A simple path with k edges, indexed at 0,…,k. -/
structure Spine (G : SimpleGraph V) (S : Finset V) (x y : V) where
  k : ℕ
  val : ℕ → V
  start : val 0 = x
  last : val k = y
  mem : ∀ i ≤ k, val i ∈ S
  inj : ∀ i ≤ k, ∀ j ≤ k, val i = val j → i = j
  edge : ∀ i < k, G.Adj (val i) (val (i+1))

namespace Spine

def point (G : SimpleGraph V) (hx : x ∈ S) : Spine G S x x where
  k := 0
  val _ := x
  start := rfl
  last := rfl
  mem := fun _ _ => hx
  inj := by intros;omega
  edge := by intros;omega

def cut (P : Spine G S x y) (j : ℕ) (hj : j ≤ P.k) : Spine G S x (P.val j) where
  k := j
  val := P.val
  start := P.start
  last := rfl
  mem := fun _ h => P.mem _ (h.trans hj)
  inj := fun i hi l hl => P.inj i (hi.trans hj) l (hl.trans hj)
  edge := fun i hi => P.edge i (lt_of_lt_of_le hi hj)

lemma nonzero (P : Spine G S x y) (hne : x ≠ y) : 0 < P.k := by
  by_contra hh
  have h₀ : P.k = 0 := by omega
  exact hne (P.start.symm.trans ((congrArg P.val h₀.symm).trans P.last))

def append (P : Spine G S x y) (hz : z ∈ S) (ha : G.Adj y z)
    (hf : ∀ i ≤ P.k, P.val i ≠ z) : Spine G S x z where
  k := P.k + 1
  val i := if i ≤ P.k then P.val i else z
  start := by simp [P.start]
  last := by simp
  mem := by
    intro i hi
    split
    · next h => exact P.mem _ h
    · exact hz
  inj := by
    intro i hi j hj he
    split_ifs at he with ha hb hb
    · exact P.inj _ ha _ hb he
    · exact (hf _ ha he).elim
    · exact (hf _ hb he.symm).elim
    · omega
  edge := by
    intro i hi
    rw [ite_eq_left (show i ≤ P.k by omega)]
    split
    · next he => exact P.edge _ (by omega)
    · next he => rwa [show i = P.k by omega,P.last]

/-- Close the path x -- y by adjoining z adjacent to both ends. -/
def close (P : Spine G S x y) (hne : x ≠ y) (hz : z ∉ S)
    (ha : G.Adj y z) (hb : G.Adj z x) : Ring G where
  n := P.k+2
  vertex i := if i ≤ P.k then P.val i else z
  size := by have := P.nonzero hne;omega
  inj := by
    intro i hi j hj he
    split_ifs at he with hi' hj' hj'
    · exact P.inj _ hi' _ hj' he
    · exact (hz (he ▸ P.mem _ hi')).elim
    · exact (hz (he.symm ▸ P.mem _ hj')).elim
    · omega
  edge := by
    intro i hi
    by_cases h : i ≤ P.k
    · rw [ite_eq_left h,show right (P.k+2) i = i+1 by unfold right;split <;> omega]
      split
      · next he => exact P.edge _ (by omega)
      · next he => rwa [show i = P.k by omega,P.last]
    · rw [ite_eq_right h,show right (P.k+2) i = 0 by unfold right;split <;> omega]
      simpa [P.start] using hb

variable [DecidableEq V]

lemma close_sub (P : Spine G S x y) (hne : x ≠ y) (hz : z ∉ S)
    (ha : G.Adj y z) (hb : G.Adj z x) :
    (P.close hne hz ha hb).verts ⊆ insert z S := by
  intro a h
  obtain ⟨i,hi,rfl⟩ := (P.close hne hz ha hb).from_mem h
  change (if i ≤ P.k then P.val i else z) ∈ insert z S
  split
  · next he => exact mem_insert_of_mem (P.mem i he)
  · exact mem_insert_self _ _

end Spine

lemma Joined.spine (h : Joined G S) (hx : x ∈ S) (hy : y ∈ S) :
    Nonempty (Spine G S x y) := by
  classical
  let R := S.filter (fun v => Nonempty (Spine G S x v))
  have hsub : R ⊆ S := filter_subset _ _
  have hne : R.Nonempty := ⟨x,mem_filter.mpr ⟨hx,⟨Spine.point G hx⟩⟩⟩
  have hcl : ∀ a ∈ R, ∀ b ∈ S, G.Adj a b → b ∈ R := by
    intro a ha b hb hab
    obtain ⟨P⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨hb,?_⟩
    by_cases he : ∃ i ≤ P.k, P.val i = b
    · obtain ⟨i,hi,rfl⟩ := he
      exact ⟨P.cut i hi⟩
    · exact ⟨P.append hb hab (fun i hi e => he ⟨i,hi,e⟩)⟩
  exact (mem_filter.mp (h.closed hsub hne hcl hy)).2

end Equality
