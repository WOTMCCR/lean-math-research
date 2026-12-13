module
public import GapDemand

@[expose] public section
namespace Gap.Fan
open Finset SimpleGraph
variable {c t : ℕ}

abbrev V (c t : ℕ) := Fin (6*c+5+t)

def row (c t x : ℕ) : Finset ℕ :=
  if x = 0 then {1,6*c+2}
  else if x < 6*c+2 then Chain.row c x
  else if x = 6*c+2 then insert 0 (range (6*c+5+t) \ range (6*c+3))
  else {6*c+2}

lemma old (t : ℕ) {x : ℕ} (hl : x ≠ 0) (hu : x < 6*c+2) :
    row c t x = Chain.row c x := by rw [row,ite_eq_right hl,ite_eq_left hu]

lemma at_zero (c t : ℕ) : row c t 0 = {1,6*c+2} := by rw [row,ite_eq_left rfl]

lemma at_center (c t : ℕ) :
    row c t (6*c+2) = insert 0 (range (6*c+5+t) \ range (6*c+3)) := by
  rw [row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

lemma at_leaf {x : ℕ} (h : 6*c+3 ≤ x) : row c t x = {6*c+2} := by
  rw [row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

lemma same {x y : ℕ} (hx : x < 6*c+2) (hy : y < 6*c+2) :
    y ∈ row c t x ↔ y ∈ Chain.row c x := by
  by_cases h : x = 0
  · subst x; simp [at_zero,Chain.initial,hy.ne]
  rw [old t h hx]

lemma bounded {x y : ℕ} (hx : x < 6*c+5+t) (h : y ∈ row c t x) :
    y < 6*c+5+t ∧ x ≠ y := by
  by_cases h0 : x = 0
  · subst x;rw [at_zero] at h;simp only [mem_insert,mem_singleton] at h;omega
  by_cases hx' : x < 6*c+2
  · rw [old t h0 hx'] at h
    have := Chain.row_bound hx' h
    omega
  by_cases hc : x = 6*c+2
  · subst x;rw [at_center] at h;simp only [mem_insert,mem_sdiff,mem_range] at h;omega
  rw [at_leaf (by omega),mem_singleton] at h;omega

lemma symmetric {x y : ℕ} (hx : x < 6*c+5+t) (h : y ∈ row c t x) :
    x ∈ row c t y := by
  by_cases h0 : x = 0
  · subst x;rw [at_zero] at h
    rcases mem_insert.mp h with rfl|hy
    · apply (same (by omega) (by omega)).mpr
      exact Chain.row_symm (by omega) (by rw [Chain.initial];exact mem_singleton_self _)
    rw [mem_singleton.mp hy,at_center]
    exact mem_insert_self _ _
  by_cases hx' : x < 6*c+2
  · rw [old t h0 hx'] at h
    exact (same (Chain.row_bound hx' h).1 hx').mpr (Chain.row_symm hx' h)
  by_cases hc : x = 6*c+2
  · subst x;rw [at_center] at h
    rcases mem_insert.mp h with rfl|hy
    · rw [at_zero];simp
    obtain ⟨_,hu⟩ := mem_sdiff.mp hy
    rw [at_leaf (by rw [mem_range] at hu;omega)]
    exact mem_singleton_self _
  rw [at_leaf (by omega),mem_singleton] at h
  rw [h,at_center]
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_range.mpr hx,by rw [mem_range];omega⟩)

def graph (c t : ℕ) : SimpleGraph (V c t) where
  Adj x y := y.val ∈ row c t x.val
  symm := ⟨fun x _ h => symmetric x.isLt h⟩
  loopless := ⟨fun x h => (bounded x.isLt h).2 rfl⟩

instance (c t : ℕ) : DecidableRel (graph c t).Adj := fun _ _ => by unfold graph;dsimp;infer_instance

lemma connected (c t : ℕ) : (graph c t).Connected := by
  let z : V c t := ⟨0,by omega⟩
  refine (graph c t).connected_iff_exists_forall_reachable.mpr ⟨z,?_⟩
  intro v
  generalize hv : v.val = k
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases h0 : v.val = 0
    · have hvz : v = z := Fin.ext h0
      rw [hvz]
    by_cases hs : v.val < 6*c+2
    · have go (a : ℕ) (ha : a < 6*c+2) (hn : a ≠ 0) : ∃ y ∈ Chain.row c a, y < a := by
        rcases Chain.index ha with rfl|rfl|⟨i,hi,rfl|rfl|rfl|rfl|rfl|rfl⟩
        · omega
        · exact ⟨6*c-3,by rw [Chain.terminal];simp,by omega⟩
        · rw [Chain.form1 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [Chain.form2 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [Chain.form3 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [Chain.form4 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [Chain.form5 hi];exact ⟨_,mem_singleton_self _,by omega⟩
        · rw [Chain.form6 hi];exact ⟨_,mem_singleton_self _,by omega⟩
      obtain ⟨y,hy,hl⟩ := go _ hs h0
      let w : V c t := ⟨y,by omega⟩
      have ha : (graph c t).Adj v w := (same hs (hl.trans hs)).mpr hy
      exact (ih w.val (hl.trans_eq hv) w rfl).trans ha.symm.reachable
    let u : V c t := ⟨6*c+2,by omega⟩
    have hzu : (graph c t).Adj z u := by
      change 6*c+2 ∈ row c t 0
      rw [at_zero];simp
    by_cases hu : v = u
    · rw [hu];exact hzu.reachable
    have huv : (graph c t).Adj v u := by
      change 6*c+2 ∈ row c t v.val
      have hne : v.val ≠ 6*c+2 := fun h => hu (Fin.ext h)
      rw [at_leaf (by omega)];exact mem_singleton_self _
    exact hzu.reachable.trans huv.symm.reachable

end Gap.Fan
