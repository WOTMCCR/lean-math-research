module
public import ThetaDichotomy
public import ThetaWords
public import ThetaUpper

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  {T : Theta G} {p q r : Fin 3}

namespace Theta

omit [DecidableEq V] in
lemma ring_has_head (T : Theta G) (hne : p ≠ q) :
    (T.ring hne).hasEdge T.a ((T.arm p).val 1) := by
  have h := (T.ring hne).has_first
  change (T.ring hne).hasEdge (T.tour p q 0) (T.tour p q 1) at h
  rwa [T.tour_forward p q (Nat.zero_le _),T.tour_forward p q (T.pos _),(T.arm p).start] at h

lemma obstruction (T : Theta G) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hr : 1 < (T.arm r).k) (h : EdgeCactus G) : False := by
  let C := T.ring hpq
  let D := T.ring (Ne.symm hrp)
  have hd : D.hasEdge ((T.arm r).val 1) (D.vertex (right D.n (D.n-1))) := by
    have he : D.vertex (D.n-1) = (T.arm r).val 1 := by
      change T.tour p r ((T.arm p).k + (T.arm r).k - 1) = _
      rw [T.tour_back p r (by omega)]
      congr 1
      omega
    exact he ▸ D.has_step (i:=D.n-1) (by have := D.size;omega)
  have he := h C D ⟨_,_,T.ring_has_head hpq,T.ring_has_head (Ne.symm hrp)⟩
  have hx := ((he _ _).mpr hd).mem
  obtain ⟨i,hi,e⟩ := C.from_mem hx
  have hh : (T.arm r).Internal ((T.arm r).val 1) := ⟨1,by decide,hr,rfl⟩
  change (T.arm r).val 1 = T.tour p q i at e
  unfold tour at e
  split at e
  · next hs => exact away hh hrp hs e
  · next hs => exact away hh hrq (by omega) e

omit [DecidableEq V] in
lemma not_cactus (T : Theta G) : ¬ EdgeCactus G := by
  classical
  have hs := T.simple 1 2 (by decide)
  by_cases h : 1 < (T.arm 1).k
  · exact T.obstruction (p:=0) (q:=2) (by decide) (by decide) (by decide) h
  · exact T.obstruction (p:=0) (q:=1) (r:=2) (by decide) (by decide) (by decide) (by omega)

end Theta

omit [DecidableEq V] in
theorem cactus_theta : EdgeCactus G ↔ ¬ Nonempty (Theta G) :=
  ⟨fun h ⟨T⟩ => T.not_cactus h,edge_cactus_of_no_theta⟩

variable [DecidableRel G.Adj]

theorem outside_cacti_iff (hg : G.Connected) (hc : ¬ EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ PureOneTheta G := by
  obtain ⟨T⟩ := of_not_not (fun h => hc (edge_cactus_of_no_theta h))
  exact ⟨fun he => T.necessary hg ((sharp_iff hg T.order).mp he),Theta.sufficient hg⟩

/-- The complete classification. No domination or annihilation optimization
is part of the predicates to the right of the equivalence. -/
theorem all_graphs_iff (hg : G.Connected) (hn : 1 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
    (EdgeCactus G ∧ CactusForm G univ) ∨ PureOneTheta G := by
  constructor
  · intro h
    by_cases hc : EdgeCactus G
    · exact .inl ⟨hc,(cactus_iff hg hn hc).mp h⟩
    · exact .inr ((outside_cacti_iff hg hc).mp h)
  · rintro (⟨hc,h⟩|h)
    · exact (cactus_iff hg hn hc).mpr h
    · exact Theta.sufficient hg h

end Equality
