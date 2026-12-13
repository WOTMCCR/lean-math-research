module
public import ThetaIsolation

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  {T : Theta G} {c : V → Bool}

namespace Theta

omit [DecidableEq V] in
lemma shift_paint (hu : T.uniform 3) :
    ∃ c : V → Bool, ∀ p i, i ≤ (T.arm p).k → c ((T.arm p).val i) = period 1 i := by
  apply T.lift_paint (fun _ => period 1)
  · intros;rfl
  · intro p q
    have hp := hu p
    have hq := hu q
    apply Bool.eq_iff_iff.mpr
    simp only [period,decide_eq_true_eq]
    omega

lemma shift_count (hu : T.uniform 3)
    (hc : ∀ p i, i ≤ (T.arm p).k → c ((T.arm p).val i) = period 1 i) (p : Fin 3) :
    (∑ v ∈ (T.arm p).middle, if c v = true then (1:ℕ) else 0) =
      2 * ((T.arm p).k/4) := by
  have hp := hu p
  rw [Spine.sum_middle]
  let f := fun z : ℕ => if 2 ≤ z then (1:ℕ) else 0
  calc
    _ = ∑ i ∈ range ((T.arm p).k-1), f (i%4) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [hc p _ (by omega)]
      simp only [period,decide_eq_true_eq,f]
      split_ifs <;> omega
    _ = _ := by
      rw [show (T.arm p).k-1 = 4*((T.arm p).k/4)+2 by omega, sum_mod4 f]
      simp [f,mul_comm]

lemma shift_total (hu : T.uniform 3)
    (hc : ∀ p i, i ≤ (T.arm p).k → c ((T.arm p).val i) = period 1 i) :
    2 * (paint T.verts c true).card + 5 = T.size := by
  have ha := hc 0 0 (Nat.zero_le _)
  rw [(T.arm 0).start] at ha
  have hb := hc 0 _ (le_refl _)
  rw [(T.arm 0).last] at hb
  have h₀ := hu 0
  have h₁ := hu 1
  have h₂ := hu 2
  have ha' : c T.a = true := ha
  have hb' : c T.b = true := by
    rw [hb]
    simp only [period,decide_eq_true_eq]
    omega
  have hs := T.sum_verts (fun v => if c v = true then 1 else 0)
  rw [shift_count hu hc 0,shift_count hu hc 1,shift_count hu hc 2,
    sum_boole,ite_eq_left ha',ite_eq_left hb'] at hs
  unfold paint size
  simp only [Nat.cast_id] at hs
  omega

omit [DecidableEq V] in
lemma either_shift {i : ℕ} (hi : 0 < i) :
    period 1 (i-1) = true ∨ period 1 (i+1) = true := by
  simp only [period,decide_eq_true_eq]
  omega

lemma shift_sees (hc : ∀ p i, i ≤ (T.arm p).k → c ((T.arm p).val i) = period 1 i)
    {v : V} {p : Fin 3} (h : (T.arm p).Internal v) :
    Sees G (paint T.verts c true) v := by
  obtain ⟨i,hi,hk,rfl⟩ := h
  rcases either_shift hi with hl | hr
  · have ha := (T.arm p).edge (i-1) (by omega)
    rw [show i-1+1=i by omega] at ha
    exact ⟨_,mem_filter.mpr ⟨T.in_verts p (by omega),(hc p (i-1) (by omega)).trans hl⟩,ha.symm⟩
  · exact ⟨_,mem_filter.mpr ⟨T.in_verts p (by omega),(hc p (i+1) (by omega)).trans hr⟩,
      (T.arm p).edge _ hk⟩

variable [DecidableRel G.Adj]

lemma exclude_three (hu : T.uniform 3) (hg : G.Connected) (h : SharpNow G) : False := by
  have hv := T.spanning hg h
  have hm := T.no_extra hg h
  obtain ⟨c,hc⟩ := shift_paint hu
  have hs := shift_total hu hc
  let D := paint T.verts c true
  let u := (T.arm 0).val 1
  let w := (T.arm 0).val ((T.arm 0).k-1)
  have hd : G.totalDominationNumber ≤ (insert u (insert w D)).card := by
    apply domination_le
    intro v
    have hh : v ∈ T.verts := by rw [hv];exact mem_univ _
    rcases mem_verts.mp hh with rfl|rfl|⟨p,hp⟩
    · exact ⟨u,mem_insert_self _ _,(T.arm 0).step_first T.ne⟩
    · exact ⟨w,mem_insert_of_mem (mem_insert_self _ _),(T.arm 0).step_last T.ne⟩
    · exact sees_mono (shift_sees hc hp) (Subset.trans (subset_insert w D) (subset_insert u _))
  have hc₁ := card_insert_le w D
  have hc₂ := card_insert_le u (insert w D)
  change 2*D.card+5=T.size at hs
  unfold SharpNow at h
  omega

lemma necessary (T : Theta G) (hg : G.Connected) (h : SharpNow G) : PureOneTheta G := by
  refine ⟨T,?_,?_,T.no_extra hg h⟩
  · exact (T.residues hg h).resolve_right (fun hu => exclude_three hu hg h)
  · intro v
    exact mem_verts.mp (show v ∈ T.verts by rw [T.spanning hg h]; exact mem_univ _)

end Theta
end Equality
