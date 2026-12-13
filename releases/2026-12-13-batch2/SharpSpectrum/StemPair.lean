module
public import DegreeTallies

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [DecidableEq V] {H G : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {U A W P S : Finset V} {x a b z : V}

lemma old_partial (hz : z ∉ P) (hx : x ≠ z) :
    inside (put G z A) (insert z P) x = inside G P x + (if x ∈ A then 1 else 0) := by
  have he : P.filter ((put G z A).Adj x) = P.filter (G.Adj x) := by
    ext y
    simp only [mem_filter]
    exact and_congr_right fun hy => put_old hx (diff_fresh hy hz)
  rw [inside_insert _ hz]
  simp only [inside,he,put_new (G:=G) (A:=A) hx,add_comm]

lemma new_private (hz : z ∉ P) (hx : x ∉ P) :
    inside (put G z {x}) (insert z P) z = 0 := by
  rw [inside,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv,hzv⟩ := mem_filter.mp hv
  have h := (mem_insert.mp hv).resolve_left hzv.ne.symm
  have hx' := (put_new (diff_fresh h hz)).mp hzv
  exact hx (mem_singleton.mp hx' ▸ h)

/-- A partial two-edge decoration; P consists of the new vertices, A of
the hosts already decorated. Statements about P remain local. -/
structure Stems (G : SimpleGraph V) [DecidableRel G.Adj] (U A : Finset V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (W P : Finset V) : Prop where
  connected : Joined H W
  parts : W = U ∪ P
  away : Disjoint U P
  size : P.card = 2*A.card
  host : ∀ v ∈ U, inside H W v = inside G U v + if v ∈ A then 1 else 0
  touch : ∀ v ∈ U, inside H P v = if v ∈ A then 1 else 0
  stem : ∀ v ∈ P, inside H P v = 1 ∧ inside H W v ≤ 2
  counts : ∀ i, ∑ v ∈ P, unitAt i (inside H W v) = A.card*(unitAt i 1+unitAt i 2)

lemma Stems.initial (hj : Joined G U) : Stems G U ∅ G U ∅ := by
  refine ⟨hj,by simp,by simp,by simp,?_,?_,?_,?_⟩
  · simp
  · simp [inside]
  · simp
  · simp

lemma Stems.whole (h : Stems G U A H W P) : W.card = U.card+2*A.card := by
  rw [h.parts,card_union_of_disjoint h.away,h.size]

lemma Stems.extend (h : Stems G U A H W P) (hx : x ∈ U) (hn : x ∉ A)
    (ha : a ∉ W) (hb : b ∉ insert a W) :
    Stems G U (insert x A) (put (put H a {x}) b {a})
      (insert b (insert a W)) (insert b (insert a P)) := by
  have hu : U ⊆ W := by rw [h.parts];exact subset_union_left
  have hp : P ⊆ W := by rw [h.parts];exact subset_union_right
  have hap : a ∉ P := fun h => ha (hp h)
  have hbp : b ∉ insert a P := fun h => hb (insert_subset_insert a hp h)
  have hxp : x ∉ P := Finset.disjoint_left.mp h.away hx
  have hab : a ∈ insert a W := mem_insert_self _ _
  have hab' : a ∈ insert a P := mem_insert_self _ _
  have hxw := hu hx
  have h₁ (v : V) (hv : v ∈ W) :
      inside (put (put H a {x}) b {a}) (insert b (insert a W)) v =
        inside H W v + if v = x then 1 else 0 := by
    rw [old_degree hb (mem_insert_of_mem hv),old_degree ha hv]
    simp [diff_fresh hv ha]
  have h₂ (v : V) (hv : v ∈ W) :
      inside (put (put H a {x}) b {a}) (insert b (insert a P)) v =
        inside H P v + if v = x then 1 else 0 := by
    rw [old_partial hbp (diff_fresh (mem_insert_of_mem hv) hb),
      old_partial hap (diff_fresh hv ha)]
    simp [diff_fresh hv ha]
  have h₃ : inside (put (put H a {x}) b {a}) (insert b (insert a W)) a = 2 := by
    rw [old_degree hb hab,put_degree ha (singleton_subset_iff.mpr hxw)]
    simp
  have h₄ : inside (put (put H a {x}) b {a}) (insert b (insert a W)) b = 1 :=
    (put_degree hb (singleton_subset_iff.mpr hab)).trans (card_singleton _)
  have h₅ (v : V) (hv : v ∈ P) : v ≠ x := fun e => hxp (e ▸ hv)
  refine ⟨put_joined (put_joined h.connected ha (singleton_subset_iff.mpr hxw)
    (singleton_nonempty _)) hb (singleton_subset_iff.mpr hab) (singleton_nonempty _),
      ?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.parts]
  · apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases mem_insert.mp hv' with e|hv'
    · exact (diff_fresh (mem_insert_of_mem (hu hv)) hb) e
    rcases mem_insert.mp hv' with e|hv'
    · exact diff_fresh (hu hv) ha e
    · exact Finset.disjoint_left.mp h.away hv hv'
  · rw [card_insert_of_notMem hbp,card_insert_of_notMem hap,h.size,card_insert_of_notMem hn]
    omega
  · intro v hv
    rw [h₁ v (hu hv),h.host v hv]
    by_cases he : v = x
    · subst v;simp [hn]
    · simp [he]
  · intro v hv
    rw [h₂ v (hu hv),h.touch v hv]
    by_cases he : v = x
    · subst v;simp [hn]
    · simp [he]
  · intro v hv
    rcases mem_insert.mp hv with e|hv
    · subst v
      exact ⟨(put_degree hbp (singleton_subset_iff.mpr hab')).trans (card_singleton _),h₄.le.trans
        (by decide)⟩
    rcases mem_insert.mp hv with e|hv
    · subst v
      rw [old_degree hbp hab',new_private hap hxp]
      simp [h₃]
    · rw [h₁ v (hp hv),h₂ v (hp hv),ite_eq_right (h₅ v hv),add_zero,add_zero]
      exact h.stem v hv
  · intro i
    have ho : ∑ v ∈ P, unitAt i (inside (put (put H a {x}) b {a}) (insert b (insert a W)) v) =
        ∑ v ∈ P, unitAt i (inside H W v) := by
      refine sum_congr rfl ?_
      intro v hv
      rw [h₁ _ (hp hv),ite_eq_right (h₅ v hv),add_zero]
    rw [sum_insert hbp,sum_insert hap,ho,h.counts,h₃,h₄,card_insert_of_notMem hn,
      add_mul,one_mul]
    omega

end Equality
