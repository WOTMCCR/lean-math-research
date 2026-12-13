module
public import RootGrowth

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} {U H A B : Finset V}
  {x r : V} {p q : Bool} {s t : Prop} {i : ℕ}

def wt (p q : Bool) : ℕ := (if p then 1 else 0) + (if q then 1 else 0)

def Saw (n : ℕ) (P : ℕ → Bool) (i : ℕ) : Prop :=
  P (left n i) = true ∨ P (right n i) = true

/-- A cycle pattern prescribes two membership lists, not necessarily complements.
A nontrivial branch may pay for one membership and discharge one root target. -/
structure Pattern (n : ℕ) (occ : ℕ → Prop) (P Q : ℕ → Bool) : Prop where
  mass : ∑ i ∈ range n, wt (P i) (Q i) ≤ n
  bare : ∀ i < n, ¬occ i → Saw n P i ∧ Saw n Q i
  laden : ∀ i < n, occ i → (P i = true ∨ Q i = true) ∧ (Saw n P i ∨ Saw n Q i)

variable [DecidableEq V] [DecidableRel G.Adj]

structure Fill (G : SimpleGraph V) [DecidableRel G.Adj] (U H : Finset V) (r : V)
    (p q : Bool) (s t : Prop) (A B : Finset V) : Prop where
  subA : A ⊆ H
  subB : B ⊆ H
  cost : 2*(A.card+B.card) ≤ arcs G H + 2*(track G U H + wt p q)
  markA : p = true → r ∈ A
  markB : q = true → r ∈ B
  offA : Off G r H A
  offB : Off G r H B
  topA : s ∨ Sees G A r
  topB : t ∨ Sees G B r

omit [DecidableEq V] in
lemma Fill.flip (h : Fill G U H r p q s t A B) : Fill G U H r q p t s B A :=
  ⟨h.subB,h.subA,by simpa only [wt,add_comm] using h.cost,h.markB,h.markA,h.offB,h.offA,h.topB,h.topA⟩

lemma fill_first (hh : H ⊆ U) (hcl : ClosedOff G U H r) (hH : Joined G H)
    (hr : r ∈ H) (hv : x ∈ H) (ha : G.Adj r x) (hst : s ∨ t) (q : Bool) :
    ∃ A B, Fill G U H r true q s t A B := by
  classical
  obtain ⟨A,B,has,hbs,hcost,hm,hA,hB⟩ :=
    root_pair hh hcl hH hr hv ha (decide (¬s))
  have hs : s ∨ Sees G A r := Classical.or_iff_not_imp_left.mpr
    (fun hn => hm.2.1 (by simpa using hn))
  have ht : t ∨ Sees G B r := by
    by_cases hs' : s
    · exact .inr (hm.2.2 (by simp [hs']))
    · exact .inl (hst.resolve_left hs')
  cases q
  · exact ⟨A,B,has,hbs,by simpa [wt] using hcost,fun _ => hm.1,by simp,hA,hB,hs,ht⟩
  · refine ⟨A,insert r B,has,insert_subset hr hbs,?_,fun _ => hm.1,
      fun _ => mem_insert_self _ _,hA,hB.add _,hs,ht.imp_right
        (fun h => sees_mono h (subset_insert _ _))⟩
    have := card_insert_le r B
    simp only [wt,ite_true]
    omega

lemma fill_any (hh : H ⊆ U) (hcl : ClosedOff G U H r) (hH : Joined G H)
    (hr : r ∈ H) (hv : x ∈ H) (ha : G.Adj r x) (hst : s ∨ t) (hpq : p = true ∨ q = true) :
    ∃ A B, Fill G U H r p q s t A B := by
  rcases hpq with hp | hq
  · subst p; exact fill_first hh hcl hH hr hv ha hst q
  · subst q
    obtain ⟨A,B,h⟩ := fill_first hh hcl hH hr hv ha hst.symm p
    exact ⟨B,A,h.flip⟩

omit [DecidableEq V] in
lemma fill_bare (hs : s) (ht : t) (p q : Bool) :
    ∃ A B, Fill G U {r} r p q s t A B := by
  refine ⟨if p then {r} else ∅,if q then {r} else ∅,?_,?_,?_,?_,?_,
    Off.start _ _ _,Off.start _ _ _,.inl hs,.inl ht⟩
  · cases p <;> simp
  · cases q <;> simp
  · cases p <;> cases q <;> simp only [wt,ite_true,Bool.false_eq_true,
      ite_false,card_singleton,card_empty] <;> omega
  · intro h; simp [h]
  · intro h; simp [h]

variable {C : Ring G} {tag : V → ℕ} {P Q : ℕ → Bool}

lemma Labels.local_fill (h : Labels C tag) (hu : Joined G U) (hs : C.verts ⊆ U)
    (hp : Pattern C.n (C.occupied U) P Q) (hi : i < C.n) :
    ∃ A B, Fill G U (fiber U tag i) (C.vertex i) (P i) (Q i)
      (Saw C.n P i) (Saw C.n Q i) A B := by
  by_cases hoc : C.occupied U i
  · obtain ⟨hcol,hsees⟩ := hp.laden i hi hoc
    obtain ⟨y,hy,hny,ha⟩ := hoc
    exact fill_any fiber_sub (h.closed _ _) (h.joined hu hs hi) (h.root hs hi)
      (h.external_mem hy hny hi ha) ha hsees hcol
  · obtain ⟨ha,hb⟩ := hp.bare i hi hoc
    rw [h.bare hu hs hi hoc]
    exact fill_bare ha hb _ _

omit [DecidableRel G.Adj] in
lemma Labels.all_seen (h : Labels C tag) (A : ℕ → Finset V)
    (hsub : ∀ i < C.n, A i ⊆ fiber U tag i)
    (hm : ∀ i < C.n, P i = true → C.vertex i ∈ A i)
    (hoff : ∀ i < C.n, Off G (C.vertex i) (fiber U tag i) (A i))
    (htop : ∀ i < C.n, Saw C.n P i ∨ Sees G (A i) (C.vertex i)) :
    AllSeen G U ((range C.n).biUnion A) := by
  have hin : ∀ i < C.n, A i ⊆ (range C.n).biUnion A :=
    fun i hi _ hx => mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩
  constructor
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact fiber_sub (hsub i (mem_range.mp hi) hx)
  intro x hx
  let i := tag x
  have hi : i < C.n := h.lt x
  have hxi : x ∈ fiber U tag i := mem_fiber.mpr ⟨hx,rfl⟩
  by_cases he : x = C.vertex i
  · rw [he]
    rcases htop i hi with (hp|hp) | hs
    · exact ⟨_,hin _ (left_lt hi) (hm _ (left_lt hi) hp),C.prev hi⟩
    · exact ⟨_,hin _ (right_lt hi) (hm _ (right_lt hi) hp),C.edge _ hi⟩
    · exact sees_mono hs (hin _ hi)
  · exact sees_mono (hoff i hi _ hxi he) (hin _ hi)

lemma pattern_obstruction (hc : SeparatedCycles G) (hu : Joined G U)
    (hs : C.verts ⊆ U) (hp : Pattern C.n (C.occupied U) P Q) : ¬ Strict G U := by
  obtain ⟨tag,h⟩ := get_labels hc C
  have hx : ∀ i, ∃ A B, i < C.n → Fill G U (fiber U tag i) (C.vertex i) (P i) (Q i)
      (Saw C.n P i) (Saw C.n Q i) A B := by
    intro i
    by_cases hi : i < C.n
    · obtain ⟨A,B,hab⟩ := h.local_fill hu hs hp hi
      exact ⟨A,B,fun _ => hab⟩
    · exact ⟨∅,∅,fun hh => (hi hh).elim⟩
  choose A B hf using hx
  have ha := h.all_seen A (fun i hi => (hf i hi).subA) (fun i hi => (hf i hi).markA)
    (fun i hi => (hf i hi).offA) (fun i hi => (hf i hi).topA)
  have hb := h.all_seen B (fun i hi => (hf i hi).subB) (fun i hi => (hf i hi).markB)
    (fun i hi => (hf i hi).offB) (fun i hi => (hf i hi).topB)
  apply not_strict_pair ha hb
  have hcA := card_biUnion_le (s:=range C.n) (t:=A)
  have hcB := card_biUnion_le (s:=range C.n) (t:=B)
  have hm := hp.mass
  have he := h.arc_sum hs
  have hc' := sum_le_sum (s:=range C.n) (fun i hi => (hf i (mem_range.mp hi)).cost)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,h.track_sum] at hc'
  unfold budget
  omega

end Equality

