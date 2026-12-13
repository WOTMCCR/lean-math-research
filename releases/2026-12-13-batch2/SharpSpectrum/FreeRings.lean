module
public import Paint

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] {C : Ring G}

def SharpNow (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.edgeFinset.card + (leaves G).card < 2*G.totalDominationNumber

lemma SharpNow.forbid (h : SharpNow G) (hg : G.Connected) {S : Finset V}
    (hne : S.Nonempty) (hs : State G 0 S) : False := by
  have := finish_state hg hne hs
  unfold SharpNow at h
  omega

namespace Ring
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma lift_paint (C : Ring G) (p : ℕ → Bool) :
    ∃ f : V → Bool, ∀ i < C.n, f (C.vertex i) = p i := by
  classical
  let f := fun x => decide (∃ i < C.n, C.vertex i = x ∧ p i = true)
  refine ⟨f,?_⟩
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [f,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,he,hp⟩
    rwa [← C.inj j hj i hi he]
  · exact fun hp => ⟨i,hi,rfl,hp⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma mixed_period (C : Ring G) {f : V → Bool} {s : ℕ}
    (hf : ∀ i < C.n, f (C.vertex i) = period s i)
    (hs : s = if C.n%4=3 then 1 else 0) (x : V) (hx : x ∈ C.verts)
    (hm : C.n%4 = 0 ∨ (C.n%2 = 1 ∧ x ≠ C.vertex 0)) :
    MixedAt G C.verts f x := by
  obtain ⟨i,hi,rfl⟩ := C.from_mem hx
  refine ⟨_,C.mem (left_lt hi),_,C.mem (right_lt hi),C.prev hi,C.edge _ hi,?_⟩
  rw [hf _ (left_lt hi),hf _ (right_lt hi)]
  intro he
  have he' := Bool.eq_iff_iff.mp he
  have hn := C.size
  have hz : C.n%4 ≠ 0 → i ≠ 0 :=
    fun hh e => (hm.resolve_left hh).2 (congrArg C.vertex e)
  simp only [period,decide_eq_true_eq] at he'
  unfold left right at he'
  split_ifs at * <;> omega

omit [Fintype V] in
lemma arcs_lower (C : Ring G) : 2*C.verts.card ≤ arcs G C.verts := by
  have he : ∑ _v ∈ C.verts, (2 : ℕ) ≤ arcs G C.verts := by
    refine sum_le_sum ?_
    intro v hv
    obtain ⟨i,hi,rfl⟩ := C.from_mem hv
    exact C.inside_lower (Subset.refl _) hi
  simpa [mul_comm] using he

lemma no_four_multiple (C : Ring G) (hg : G.Connected) (h : SharpNow G) :
    C.n%4 ≠ 0 := by
  intro hz
  obtain ⟨f,hf⟩ := C.lift_paint (period (if C.n%4=3 then 1 else 0))
  have hm : ∀ x ∈ C.verts, MixedAt G C.verts f x :=
    fun x hx => C.mixed_period hf rfl x hx (.inl hz)
  apply h.forbid hg ⟨_,C.zero_in⟩
  refine ⟨_,_,paint_union _ f,?_,fun x hx => sees_paint (hm _ hx) _,.inl ?_⟩
  · have := C.arcs_lower
    rw [paint_count]
    omega
  · exact fun x hx => sees_paint (hm _ hx) _

lemma no_proper_odd_zero (C : Ring G) (hg : G.Connected) (h : SharpNow G)
    (ho : C.occupied univ 0) : C.n%2 ≠ 1 := by
  intro hz
  obtain ⟨w,_,hw,ha⟩ := ho
  obtain ⟨f,hf⟩ := C.lift_paint (period (if C.n%4=3 then 1 else 0))
  apply h.forbid hg ⟨_,C.zero_in⟩
  refine seed_open (paint_union _ f) ?_ C.zero_in ⟨_,C.one_in,C.first_edge⟩ hw ha ?_
  · rw [paint_count]
    exact C.arcs_lower
  · intro v hv hn
    have hm := C.mixed_period hf rfl v hv (.inr ⟨hz,hn⟩)
    exact ⟨sees_paint hm _,sees_paint hm _⟩

lemma proper_mod (C : Ring G) (hg : G.Connected) (h : SharpNow G)
    (hpr : C.verts ≠ univ) : C.n%4 = 2 := by
  have hne := C.no_four_multiple hg h
  obtain ⟨i,hi,hoc⟩ := C.exists_occupied (joined_univ hg) (subset_univ _) hpr
  have ho : C.n%2 ≠ 1 :=
    (C.rotate i hi).no_proper_odd_zero hg h ((C.rotate_occupied_zero hi).mpr hoc)
  omega

end Ring
end Equality
