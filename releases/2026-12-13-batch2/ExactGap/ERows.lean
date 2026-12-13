module
public import GapDemand

@[expose] public section
namespace Gap.Tip
open Finset SimpleGraph
variable {c t : ℕ}

abbrev V (c t : ℕ) := Fin (6*c+4+t)

def row (c t x : ℕ) : Finset ℕ :=
  if x = 0 then insert 1 (range (6*c+4+t) \ range (6*c+2))
  else if x < 6*c+2 then Chain.row c x
  else if x = 6*c+2 then {0,6*c+3}
  else if x = 6*c+3 then {0,6*c+2}
  else {0}

lemma old (t : ℕ) {x : ℕ} (hl : x ≠ 0) (hu : x < 6*c+2) :
    row c t x = Chain.row c x := by rw [row,ite_eq_right hl,ite_eq_left hu]

lemma same {x y : ℕ} (hx : x < 6*c+2) (hy : y < 6*c+2) :
    y ∈ row c t x ↔ y ∈ Chain.row c x := by
  by_cases h : x = 0
  · subst x; simp [row,Chain.initial,hy]
  rw [old t h hx]

lemma ext_row {x : ℕ} (hx : 6*c+2 ≤ x) :
    row c t x = if x = 6*c+2 then {0,6*c+3}
      else if x = 6*c+3 then {0,6*c+2} else {0} := by
  rw [row,ite_eq_right (by omega : x ≠ 0),ite_eq_right hx.not_gt]

lemma hub {y : ℕ} (hy : 6*c+2 ≤ y) (hy' : y < 6*c+4+t) :
    y ∈ row c t 0 := by simp [row,hy',hy.not_gt]

lemma tail_hub {x : ℕ} (hx : 6*c+2 ≤ x) : 0 ∈ row c t x := by
  rw [ext_row hx]
  split_ifs <;> simp

lemma bounded {x y : ℕ} (hx : x < 6*c+4+t) (h : y ∈ row c t x) :
    y < 6*c+4+t ∧ x ≠ y := by
  by_cases hx' : x < 6*c+2
  · by_cases h0 : x = 0
    · subst x
      simp only [row,ite_true,mem_insert,mem_sdiff,mem_range] at h
      omega
    rw [old t h0 hx'] at h
    have := Chain.row_bound hx' h
    omega
  rw [ext_row (by omega)] at h
  split_ifs at h <;> simp only [mem_insert,mem_singleton] at h <;> omega

lemma symmetric {x y : ℕ} (hx : x < 6*c+4+t) (h : y ∈ row c t x) :
    x ∈ row c t y := by
  have hy := (bounded hx h).1
  by_cases hx' : x < 6*c+2
  · by_cases hy' : y < 6*c+2
    · exact (same hy' hx').mpr (Chain.row_symm hx' ((same hx' hy').mp h))
    by_cases h0 : x = 0
    · subst x;exact tail_hub (by omega)
    rw [old t h0 hx'] at h
    exact (hy' (Chain.row_bound hx' h).1).elim
  by_cases hy' : y = 0
  · subst y; exact hub (by omega) hx
  rw [ext_row (by omega)] at h
  have hle : (x = 6*c+2 ∧ y = 6*c+3) ∨ (x = 6*c+3 ∧ y = 6*c+2) := by
    split_ifs at h <;> simp only [mem_insert,mem_singleton] at h <;> omega
  rw [ext_row (by omega)]
  split_ifs <;> simp only [mem_insert,mem_singleton] <;> omega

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
    exact (show (graph c t).Adj z v from hub (by omega) v.isLt).reachable

end Gap.Tip
