import Total402

/-! A triangle of peaks, an eight-vertex nucleus, and k pendant pairs.
This is the missing even-order sharp example. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace Even402
open Finset SimpleGraph Upper402
abbrev V (k : ℕ) := Fin 8 ⊕ (Fin k × Bool)
variable {k : ℕ}

def c (k : ℕ) : Fin 8 ↪ V k := ⟨Sum.inl,fun _ _ e => Sum.inl.inj e⟩
def p (k : ℕ) : (Fin k × Bool) ↪ V k := ⟨Sum.inr,fun _ _ e => Sum.inr.inj e⟩
def row (k : ℕ) (t : Bool) : Fin k ↪ V k :=
  ⟨fun i => .inr (i,t),fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).1⟩
theorem c_eq (i : Fin 8) : c k i = .inl i := rfl
theorem p_eq (u : Fin k × Bool) : p k u = .inr u := rfl
theorem row_eq (i : Fin k) (t : Bool) : row k t i = .inr (i,t) := rfl

def top : Finset (Fin 8) := {1,2,3}
def table (i : Fin 8) : Finset (Fin 8) :=
  match i.val with
  | 0 => {1,2,4,7}
  | 1 => {0,2,3,5,6}
  | 2 => {0,1,3,6,7}
  | 3 => {1,2,5,6,7}
  | 4 => {0}
  | 5 => {1,3}
  | 6 => {1,2,3}
  | _ => {0,2,3}

def anchors (t : Bool) : Finset (Fin 8) := if t then {0} else top
def rel : V k → V k → Prop
  | .inl i,.inl j => j ∈ table i
  | .inl i,.inr y => i ∈ anchors y.2
  | .inr x,.inl j => j ∈ anchors x.2
  | .inr x,.inr y => x.1 = y.1 ∧ x.2 ≠ y.2
instance : DecidableRel (@rel k) := by
  rintro (i|i) (j|j) <;> unfold rel <;> infer_instance

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj := rel
  symm := by
    constructor
    rintro (i|i) (j|j) h
    · exact (show ∀ i j, j ∈ table i → i ∈ table j by decide) i j h
    · exact h
    · exact h
    exact ⟨h.1.symm,Ne.symm h.2⟩
  loopless := by
    constructor
    rintro (i|i)
    · exact (show ∀ i, i ∉ table i by decide) i
    simp [rel]
instance : DecidableRel (graph k).Adj := inferInstanceAs (DecidableRel (@rel k))

theorem order (k : ℕ) : Fintype.card (V k) = 2*k + 8 := by
  simp [V];omega

def side (k : ℕ) (t : Bool) := univ.map (row k t)
def extra (k : ℕ) (i : Fin 8) := if i = 0 then side k true else if i ∈ top then side k false else ∅

theorem core (k : ℕ) (i : Fin 8) :
    (graph k).neighborFinset (c k i) = (table i).map (c k) ∪ extra k i := by
  have n : (0 : Fin 8) ∉ top := by decide
  ext x
  rw [mem_neighborFinset]
  change rel (Sum.inl i) x ↔ _
  rcases x with j|⟨a,t⟩
  · unfold extra
    split_ifs <;> simp [rel,side,c_eq,row_eq]
  · unfold extra
    cases t <;> split_ifs with h g <;>
      simp_all [rel,side,c_eq,row_eq,anchors]

theorem small (i : Fin k) (t : Bool) :
    (graph k).neighborFinset (p k (i,t)) =
      insert (p k (i,!t)) ((anchors t).map (c k)) := by
  ext x
  rw [mem_neighborFinset]
  change rel (Sum.inr (i,t)) x ↔ _
  rcases x with j|⟨a,b⟩
  · simp [rel,c_eq,p_eq]
  cases t <;> cases b <;> simp [rel,c_eq,p_eq,eq_comm]

theorem dc (k : ℕ) (i : Fin 8) :
    (graph k).degree (c k i) = (table i).card + if i = 0 ∨ i ∈ top then k else 0 := by
  have disj : Disjoint ((table i).map (c k)) (extra k i) := by
    unfold extra
    split_ifs <;> simp [Finset.disjoint_left,side,c_eq,row_eq]
  rw [← card_neighborFinset_eq_degree,core,card_union_of_disjoint disj,card_map]
  unfold extra
  split_ifs with h g <;> simp_all [side]

theorem dp (i : Fin k) (t : Bool) :
    (graph k).degree (p k (i,t)) = if t then 2 else 4 := by
  rw [← card_neighborFinset_eq_degree,small,card_insert_of_notMem (by simp [p_eq,c_eq]),card_map]
  exact (show ∀ t : Bool, (anchors t).card + 1 = if t then 2 else 4 by decide) t

theorem facts (i : Fin 8) : (i = 0 ∧ (table i).card = 4 ∧ i ∉ top) ∨
    (i ∈ top ∧ (table i).card = 5 ∧ i ≠ 4) ∨
    (i = 4 ∧ i ∉ top ∧ (table i).card = 1) ∨
    (i ≠ 0 ∧ i ∉ top ∧ i ≠ 4 ∧ 2 ≤ (table i).card ∧ (table i).card ≤ 3) := by
  revert i
  decide

theorem bounds (k : ℕ) (i : Fin 8) :
    1 ≤ (graph k).degree (c k i) ∧ (graph k).degree (c k i) ≤ k+5 ∧
    ((graph k).degree (c k i) = 1 ↔ i = 4) ∧
    ((graph k).degree (c k i) = k+5 ↔ i ∈ top) := by
  rw [dc]
  rcases facts i with ⟨h,a,b⟩|⟨h,a,b⟩|⟨h,a,b⟩|⟨h,a,b,d,e⟩
  · rw [if_pos (.inl h),a,iff_false_intro b]
    refine ⟨by omega,by omega,?_,?_⟩ <;> constructor <;> intro hh <;> first | contradiction | trivial | omega
  · rw [if_pos (.inr h),a,iff_true_intro h]
    refine ⟨by omega,by omega,?_,?_⟩ <;> constructor <;> intro hh <;> first | contradiction | trivial | omega
  · rw [if_neg (not_or.mpr ⟨by omega,a⟩),b,iff_false_intro a]
    refine ⟨by omega,by omega,?_,?_⟩ <;> constructor <;> intro hh <;> first | contradiction | trivial | omega
  · rw [if_neg (not_or.mpr ⟨h,a⟩),iff_false_intro a]
    refine ⟨by omega,by omega,?_,?_⟩ <;> constructor <;> intro hh <;> first | contradiction | trivial | omega

theorem minimum (k : ℕ) : (graph k).minDegree = 1 := by
  apply le_antisymm (((graph k).minDegree_le_degree (c k 4)).trans
    ((bounds _ _).2.2.1.mpr rfl).le)
  apply (graph k).le_minDegree_of_forall_le_degree
  rintro (i|⟨i,t⟩)
  · exact (bounds _ _).1
  change 1 ≤ (graph k).degree (p k (i,t))
  rw [dp];split <;> omega

theorem maximum (k : ℕ) : (graph k).maxDegree = k+5 := by
  have h := (bounds k 1).2.2.2.mpr (by decide)
  apply le_antisymm _ (h.ge.trans ((graph k).degree_le_maxDegree _))
  apply (graph k).maxDegree_le_of_forall_degree_le
  rintro (i|⟨i,t⟩)
  · exact (bounds _ _).2.1
  change (graph k).degree (p k (i,t)) ≤ _
  rw [dp];split <;> omega

theorem low (k : ℕ) : minLayer (graph k) = {c k 4} := by
  ext x
  simp only [minLayer,mem_filter,mem_univ,true_and,minimum,mem_singleton]
  rcases x with i|⟨i,t⟩
  · exact (bounds k i).2.2.1.trans Sum.inl.inj_iff.symm
  change (graph k).degree (p k (i,t)) = _ ↔ _
  rw [dp];cases t <;> simp [c_eq]

theorem high (k : ℕ) : maxLayer (graph k) = top.map (c k) := by
  ext x
  simp only [maxLayer,mem_filter,mem_univ,true_and,maximum]
  rcases x with i|⟨i,t⟩
  · rw [← c_eq,mem_map' (c k)]
    exact (bounds k i).2.2.2
  change (graph k).degree (p k (i,t)) = _ ↔ _
  rw [dp];cases t <;> simp [c_eq]

theorem exceptional (k : ℕ) : (X (graph k)).card = 0 := by
  unfold X
  apply card_filter_eq_zero_iff.mpr
  intro x _
  rw [high,filter_map,card_map]
  rcases x with i|⟨j,t⟩
  · exact (show ∀ i, (top.filter (fun j => j ∈ table i)).card ≠ 1 by decide) i
  exact (show ∀ t, (top.filter (fun j => j ∈ anchors t)).card ≠ 1 by decide) t

theorem total_pair (k : ℕ) : (graph k).IsTotalNDominatingSet 2 {c k 0,c k 1} := by
  constructor
  · intro x
    have h0 : c k 0 ∈ (({c k 0,c k 1} : Finset (V k)) : Set (V k)) := by simp
    have h1 : c k 1 ∈ (({c k 0,c k 1} : Finset (V k)) : Set (V k)) := by simp
    rcases x with i|⟨j,t⟩
    · rcases (show ∀ i, 0 ∈ table i ∨ 1 ∈ table i by decide) i with e|e
      · exact ⟨_,h0,e⟩
      exact ⟨_,h1,e⟩
    rcases (show ∀ t, 0 ∈ anchors t ∨ 1 ∈ anchors t by decide) t with e|e
    · exact ⟨_,h0,e⟩
    exact ⟨_,h1,e⟩
  simp [c_eq]

theorem connected (k : ℕ) : (graph k).Connected := by
  have a : (graph k).Adj (c k 0) (c k 1) := show 1 ∈ table 0 by decide
  have reach (x : V k) : (graph k).Reachable (c k 0) x := by
    obtain ⟨y,hy,e⟩ := (total_pair k).isTotalDominating x
    change y ∈ ({c k 0,c k 1} : Finset (V k)) at hy
    rw [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact e.symm.reachable
    exact a.reachable.trans e.symm.reachable
  exact (connected_iff _).mpr ⟨fun x y => (reach x).symm.trans (reach y),inferInstance⟩

theorem right (k : ℕ) : rhs (graph k) = 6 := by
  have : Nontrivial (V k) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [order];omega)
  obtain ⟨_,_,he,hd⟩ := total_min (graph k) (connected k)
  have t : (graph k).totalDominationNumber = 2 :=
    le_antisymm (Nat.sInf_le ⟨_,total_pair k⟩) (he ▸ hd)
  simp [rhs,t,exceptional,I,low,filter_singleton]

#print axioms high
#print axioms exceptional
#print axioms right
end Even402
