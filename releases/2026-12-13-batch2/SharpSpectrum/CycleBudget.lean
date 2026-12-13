module
public import Pruning

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {C : Ring G} {U : Finset V}

def score (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) : ℕ :=
  inside G U x + 2*(if inside G U x = 1 then 1 else 0)

omit [DecidableEq V] in
lemma budget_sum : budget G U = ∑ x ∈ U, score G U x := by
  have hf : leafCount G U = track G U U := rfl
  unfold budget score
  rw [hf,track_sum,sum_add_distrib,←mul_sum]
  rfl

namespace Ring

lemma budget_bare (C : Ring G) (hG : SeparatedCycles G) :
    budget G C.verts = 2*C.n := by
  rw [budget_sum,C.sum_verts]
  have he : ∑ i ∈ range C.n, score G C.verts (C.vertex i) = (range C.n).card * 2 := by
    apply sum_const_nat
    intro i hi
    simp [score,degree_bare hG (mem_range.mp hi)]
  rw [he,card_range,mul_comm]

lemma score_tail (hG : SeparatedCycles G) (ht : C.terminal U) :
    (∑ x ∈ C.verts, score G U x) + 2 =
      inside G U (C.vertex 0) + 2*C.n := by
  rw [C.sum_verts]
  have he : ∑ i ∈ range C.n, score G U (C.vertex i) =
      ∑ i ∈ range C.n, ((if i = 0 then inside G U (C.vertex 0)-2 else 0)+2) := by
    refine sum_congr rfl ?_
    intro i h
    have hi := mem_range.mp h
    by_cases hz : i = 0
    · subst i
      have hd := C.inside_lower ht.1 C.zero_lt
      simp [score,show inside G U (C.vertex 0) ≠ 1 by omega]
      omega
    · simp [score,hz,degree_two hG ht.1 hi (ht.2.2 i hi hz)]
  rw [he,sum_add_distrib]
  have hd := C.inside_lower ht.1 C.zero_lt
  simp [C.zero_lt]
  omega

lemma budget_prune (hG : SeparatedCycles G) (ht : C.terminal U) :
    budget G U + 4 = budget G (C.prune U) + 2*C.n := by
  have hx : (∑ x ∈ U \ C.verts, score G (C.prune U) x) =
      ∑ x ∈ U \ C.verts, score G U x := by
    refine sum_congr rfl ?_
    intro x h
    have he := inside_restrict (G:=G) (x:=x) (prune_sub ht.1)
      (fun y hy ha => mem_insert_of_mem (prune_out ht h hy ha))
    rw [score,score,he]
  have hp : budget G (C.prune U) = score G (C.prune U) (C.vertex 1) +
      (score G (C.prune U) (C.vertex 0) + ∑ x ∈ U \ C.verts, score G U x) := by
    rw [budget_sum,← hx]
    exact (sum_insert (C.one_out U)).trans (congrArg (_ + ·) (sum_insert (C.zero_out U)))
  obtain ⟨her,hdr⟩ := degree_root hG ht
  have hl : score G (C.prune U) (C.vertex 1) = 3 := by simp [score,degree_leaf ht]
  have hr : score G (C.prune U) (C.vertex 0) = inside G (C.prune U) (C.vertex 0) := by
    simp [score,show inside G (C.prune U) (C.vertex 0) ≠ 1 by omega]
  rw [budget_sum,← sum_sdiff ht.1,hp,hl,hr]
  have := score_tail hG ht
  omega

end Ring
end Equality
