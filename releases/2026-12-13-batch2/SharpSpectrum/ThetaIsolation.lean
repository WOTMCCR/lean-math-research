module
public import ThetaPaint

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  {T : Theta G} {x : V} {t d : ℕ} {r : Fin 3}

namespace Theta

lemma move_defect (hu : T.uniform d) (hd : d = 1 ∨ d = 3)
    (ht : t ≤ (T.arm r).k) : ∃ y ∈ T.verts, ∃ c : V → Bool,
    ∀ v ∈ T.verts, v ≠ (T.arm r).val t → v ≠ y → MixedAt G T.verts c v := by
  obtain ⟨c,hc⟩ := lift_tone hu hd ht
  let y := if t%2 = 0 then T.b else T.a
  have hy : y ∈ T.verts := by unfold y;split;exact T.right_in;exact T.left_in
  have hx : ∃ p : Fin 3, p ≠ r := by
    by_cases h : r = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,Ne.symm h⟩
  obtain ⟨q,hq⟩ := hx
  refine ⟨y,hy,c,?_⟩
  intro v hv hne hy'
  rcases mem_verts.mp hv with rfl|rfl|⟨p,i,hi,hk,rfl⟩
  · have he : t%2 = 0 := by
      by_contra he
      exact hy' (by simp [y,he])
    have ht' : 0 < t := by
      by_contra hh
      exact hne (by rw [show t = 0 by omega,(T.arm r).start])
    refine ⟨_,T.in_verts _ (T.pos r),_,T.in_verts _ (T.pos q),
      (T.arm r).step_first T.ne, (T.arm q).step_first T.ne,?_⟩
    rw [hc _ _ (T.pos r),hc _ _ (T.pos q)]
    exact tone_first ht' he hq
  · have he : t%2 = 1 := by
      by_contra he
      exact hy' (by simp [y,show t%2=0 by omega])
    have ht' : t < (T.arm r).k := by
      by_contra hh
      exact hne (by rw [show t = (T.arm r).k by omega,(T.arm r).last])
    refine ⟨_,T.in_verts r (Nat.sub_le _ 1),_,T.in_verts q (Nat.sub_le _ 1),
      (T.arm r).step_last T.ne,(T.arm q).step_last T.ne,?_⟩
    rw [hc _ _ (Nat.sub_le _ _),hc _ _ (Nat.sub_le _ _)]
    exact tone_end hu hd ht' he hq
  · have hh := (T.arm p).edge (i-1) (by omega)
    rw [show i-1+1=i by omega] at hh
    refine ⟨_,T.in_verts p (i:=i-1) (by omega),_,T.in_verts p (i:=i+1) (by omega),
      hh.symm,(T.arm p).edge _ hk,?_⟩
    rw [hc _ _ (by omega),hc _ _ (by omega)]
    apply tone_step hi
    by_cases hp : p = r
    · subst p
      exact .inr fun e => hne (congrArg _ e)
    · exact .inl hp

variable [DecidableRel G.Adj]

lemma any_defect (T : Theta G) (hg : G.Connected) (h : SharpNow G) (hx : x ∈ T.verts) :
    ∃ y ∈ T.verts, ∃ c : V → Bool,
      ∀ v ∈ T.verts, v ≠ x → v ≠ y → MixedAt G T.verts c v := by
  obtain ⟨p,i,hi,rfl⟩ := place hx
  rcases T.residues hg h with hu | hu
  · exact move_defect hu (.inl rfl) hi
  · exact move_defect hu (.inr rfl) hi

lemma spanning (T : Theta G) (hg : G.Connected) (h : SharpNow G) :
    T.verts = univ := by
  by_contra he
  have hn : ¬ univ ⊆ T.verts := fun hh => he (Subset.antisymm (subset_univ _) hh)
  obtain ⟨x,_,hx⟩ := not_subset.mp hn
  obtain ⟨v,hv,w,hw,ha⟩ := crossing hg T.nonempty ⟨x,hx⟩
  obtain ⟨y,hy,c,hc⟩ := T.any_defect hg h hv
  exact h.forbid hg T.nonempty (seed_patched_open T.arc_bound hv
    (sees hv) (sees hy) hw ha hc)

lemma no_extra (T : Theta G) (hg : G.Connected) (h : SharpNow G) :
    G.edgeFinset.card = T.size := by
  have he := T.spanning hg h
  have hc := T.arc_bound
  rw [T.card,he,arcs_univ] at hc
  by_contra hne
  have hb : 2*(T.verts.card+2) ≤ arcs G T.verts := by
    have hh : arcs G T.verts = 2*G.edgeFinset.card := by rw [he,arcs_univ]
    have := T.card
    omega
  obtain ⟨y,hy,c,hc'⟩ := T.any_defect hg h T.left_in
  exact h.forbid hg T.nonempty (seed_patched_both hb (sees T.left_in) (sees hy) hc')

end Theta
end Equality
