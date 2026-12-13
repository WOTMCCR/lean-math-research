module
public import AddVertex

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {S U A : Finset V} {x z : V}

def unitAt (i k : ℕ) : ℕ := if k = i then 1 else 0

def tally (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) : ℕ :=
  ∑ x ∈ U, unitAt i (inside G U x)

omit [DecidableEq V] in
lemma tally_card (i : ℕ) : tally G U i = (U.filter (fun x => inside G U x = i)).card := by
  simp [tally,unitAt]

lemma tally_put (hz : z ∉ U) (ha : A ⊆ U) (i : ℕ) :
    tally (put G z A) (insert z U) i + ∑ x ∈ A, unitAt i (inside G U x) =
      tally G U i + unitAt i A.card + ∑ x ∈ A, unitAt i (inside G U x + 1) := by
  have ho : ∑ x ∈ U \ A, unitAt i (inside (put G z A) (insert z U) x) =
      ∑ x ∈ U \ A, unitAt i (inside G U x) := by
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨hx,hnx⟩ := mem_sdiff.mp hx
    rw [old_degree hz hx,ite_eq_right hnx,add_zero]
  have hn : ∑ x ∈ A, unitAt i (inside (put G z A) (insert z U) x) =
      ∑ x ∈ A, unitAt i (inside G U x+1) := by
    refine sum_congr rfl ?_
    intro x hx
    rw [old_degree hz (ha hx),ite_eq_left hx]
  unfold tally
  rw [sum_insert hz,put_degree hz ha,← sum_sdiff ha,ho,hn,
    ← sum_sdiff (f:=fun x => unitAt i (inside G U x)) ha]
  omega

lemma tally_one (hz : z ∉ U) (hx : x ∈ U) (i : ℕ) :
    tally (put G z {x}) (insert z U) i + unitAt i (inside G U x) =
      tally G U i + unitAt i 1 + unitAt i (inside G U x + 1) := by
  simpa using tally_put (G:=G) hz (singleton_subset_iff.mpr hx) i

omit [DecidableEq V] in
lemma tally_ones : tally G U 1 = leafCount G U := tally_card 1

omit [DecidableEq V] in
lemma tally_full [Fintype V] (i : ℕ) :
    tally G univ i = (degreeMultiset G).count i := by
  rw [tally_card,degreeMultiset,Multiset.count_map,← filter_val,card_val]
  congr 1
  ext x
  simp [degree_at,eq_comm]

omit [DecidableEq V] in
lemma tally_positive {i : ℕ} (hi : 0 < tally G U i) :
    ∃ x ∈ U, inside G U x = i := by
  rw [tally_card] at hi
  obtain ⟨x,hx⟩ := card_pos.mp hi
  exact ⟨x,mem_filter.mp hx⟩

omit [DecidableEq V] in
lemma degree_data [Fintype V] :
    (degreeMultiset G).card = Fintype.card V ∧
    (degreeMultiset G).sum = 2 * G.edgeFinset.card ∧
    (degreeMultiset G).count 1 = (leaves G).card ∧
    (degreeMultiset G).count 3 = (univ.filter (fun x => G.degree x = 3)).card := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [degreeMultiset]
  · exact G.sum_degrees_eq_twice_card_edges
  · rw [← tally_full,tally_ones,leaves_at]
  · rw [← tally_full,tally_card]
    simp_rw [degree_at]

omit [DecidableEq V] in
lemma size_of_room [Fintype V] (hu : U.card < Fintype.card V) : ∃ x, x ∉ U := by
  by_contra! h
  rw [eq_univ_iff_forall.mpr h,card_univ] at hu
  omega

lemma erase_keep (_hz : z ∉ U) {D : Finset V} (hd : D ⊆ insert z U) :
    D.erase z ⊆ U := fun _ hx =>
  (mem_insert.mp (hd (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1

lemma erase_loss (D : Finset V) (z : V) :
    (D.erase z).card + (if z ∈ D then 1 else 0) = D.card := by
  by_cases h : z ∈ D
  · rw [ite_eq_left h,card_erase_add_one h]
  · rw [ite_eq_right h,erase_eq_of_notMem h,add_zero]

end Equality
