module
public import DegreeShape

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} {U S A P : Finset V} {x y z v : V}

/-- Preserve the induced graph away from z and assign z its new neighbours. -/
def put (G : SimpleGraph V) (z : V) (A : Finset V) : SimpleGraph V where
  Adj x y := (x ≠ z ∧ y ≠ z ∧ G.Adj x y) ∨
    (x = z ∧ y ≠ z ∧ y ∈ A) ∨ (y = z ∧ x ≠ z ∧ x ∈ A)
  symm := ⟨by
    rintro a b (⟨h,k,t⟩|h|h)
    · exact .inl ⟨k,h,t.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨by
    rintro a (⟨_,_,h⟩|⟨e,h,_⟩|⟨e,h,_⟩)
    · exact h.ne rfl
    · exact h e
    · exact h e⟩

variable [DecidableEq V]

instance put_dec (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (A : Finset V) :
    DecidableRel (put G z A).Adj := fun _ _ => by unfold put;dsimp;infer_instance

omit [DecidableEq V] in
lemma diff_fresh (hx : x ∈ U) (hz : z ∉ U) : x ≠ z := fun e => hz (e ▸ hx)

omit [DecidableEq V] in
lemma put_old (hx : x ≠ z) (hy : y ≠ z) : (put G z A).Adj x y ↔ G.Adj x y := by
  simp [put,hx,hy]

omit [DecidableEq V] in
lemma put_new (hx : x ≠ z) : (put G z A).Adj z x ↔ x ∈ A := by
  simp [put,hx]

omit [DecidableEq V] in
lemma put_right (hx : x ≠ z) : (put G z A).Adj x z ↔ x ∈ A :=
  (put G z A).adj_comm x z |>.trans (put_new hx)

omit [DecidableEq V] in
lemma Joined.transfer {H : SimpleGraph V} (hj : Joined G U)
    (he : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → H.Adj x y) : Joined H U := by
  refine ⟨hj.1,?_⟩
  intro S hs hn hp
  obtain ⟨a,ha,b,hb,hnb,hab⟩ := hj.2 _ hs hn hp
  exact ⟨a,ha,b,hb,hnb,he a (hs ha) b hb hab⟩

lemma put_joined (hj : Joined G U) (hz : z ∉ U) (ha : A ⊆ U) (hn : A.Nonempty) :
    Joined (put G z A) (insert z U) := by
  obtain ⟨w,hw⟩ := hn
  have h : Joined (put G z A) U := hj.transfer fun _ hx _ hy =>
    (put_old (diff_fresh hx hz) (diff_fresh hy hz)).mpr
  exact h.insert_vertex hz ⟨w,ha hw,(put_new (diff_fresh (ha hw) hz)).mpr hw⟩

omit [DecidableEq V] in
lemma joined_connected [Fintype V] (hj : Joined G univ) : G.Connected := by
  classical
  obtain ⟨x,hx⟩ := hj.1
  refine G.connected_iff_exists_forall_reachable.mpr ⟨x,?_⟩
  let S := univ.filter (G.Reachable x)
  have hr : x ∈ S := mem_filter.mpr ⟨hx,Reachable.rfl⟩
  have hu : univ ⊆ S := by
    refine hj.closed (subset_univ _) ⟨_,hr⟩ ?_
    intro y hy z hz hyz
    exact mem_filter.mpr ⟨hz,(mem_filter.mp hy).2.trans hyz.reachable⟩
  exact fun z => (mem_filter.mp (hu (mem_univ z))).2

variable [DecidableRel G.Adj]

lemma put_degree (hz : z ∉ U) (ha : A ⊆ U) :
    inside (put G z A) (insert z U) z = A.card := by
  have he : (insert z U).filter ((put G z A).Adj z) = A := by
    ext x
    by_cases hx : x = z
    · subst x
      have hn : z ∉ A := fun h => hz (ha h)
      simp [hn]
    · simp only [mem_filter,mem_insert,hx,false_or,put_new hx]
      exact ⟨And.right,fun h => ⟨ha h,h⟩⟩
  rw [inside,he]

lemma old_degree (hz : z ∉ U) (hx : x ∈ U) :
    inside (put G z A) (insert z U) x =
      inside G U x + (if x ∈ A then 1 else 0) := by
  have he : U.filter ((put G z A).Adj x) = U.filter (G.Adj x) := by
    ext y
    simp only [mem_filter]
    exact and_congr_right fun hy => put_old (diff_fresh hx hz) (diff_fresh hy hz)
  rw [inside_insert _ hz]
  simp only [inside,he,put_new (G:=G) (A:=A) (diff_fresh hx hz),add_comm]

omit [DecidableRel G.Adj] in
lemma see_restrict (hz : z ∉ U) (hx : x ∈ U) {D : Finset V}
    (hd : D ⊆ insert z U) (h : Sees (put G z A) D x) :
    Sees G (D.erase z) x ∨ (x ∈ A ∧ z ∈ D) := by
  obtain ⟨v,hv,hxv⟩ := h
  rcases mem_insert.mp (hd hv) with e|hu
  · subst v
    exact .inr ⟨(put_right (diff_fresh hx hz)).mp hxv,hv⟩
  · have hne := diff_fresh hu hz
    exact .inl ⟨v,mem_erase.mpr ⟨hne,hv⟩,(put_old (diff_fresh hx hz) hne).mp hxv⟩

omit [DecidableRel G.Adj] in
lemma see_new (hz : z ∉ U) {D : Finset V} (hd : D ⊆ insert z U)
    (h : Sees (put G z A) D z) : ∃ a ∈ A, a ∈ D.erase z := by
  obtain ⟨v,hv,ha⟩ := h
  have hu := (mem_insert.mp (hd hv)).resolve_left ha.ne.symm
  exact ⟨v,(put_new (diff_fresh hu hz)).mp ha,mem_erase.mpr ⟨ha.ne.symm,hv⟩⟩

end Equality
