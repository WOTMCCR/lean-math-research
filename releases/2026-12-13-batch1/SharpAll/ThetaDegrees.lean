module
public import ThetaGeometry

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] {T : Theta G} {x y : V} {i : ℕ}

namespace Theta

def heads (T : Theta G) : Finset V := univ.image (fun p => (T.arm p).val 1)
def tails (T : Theta G) : Finset V := univ.image (fun p => (T.arm p).val ((T.arm p).k - 1))
def floorDeg (T : Theta G) (x : V) : ℕ :=
  2 + (if x = T.a then 1 else 0) + (if x = T.b then 1 else 0)

omit [DecidableRel G.Adj] in
lemma card_heads (T : Theta G) : T.heads.card = 3 := by
  unfold heads
  rw [card_image_of_injective]
  · exact card_fin 3
  · intro p q e
    exact of_not_not fun h => T.first_distinct h e

omit [DecidableRel G.Adj] in
lemma card_tails (T : Theta G) : T.tails.card = 3 := by
  unfold tails
  rw [card_image_of_injective]
  · exact card_fin 3
  · intro p q e
    exact of_not_not fun h => T.last_distinct h e

lemma heads_sub (T : Theta G) : T.heads ⊆ T.verts.filter (G.Adj T.a) := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨T.in_verts _ (T.pos p),(T.arm p).step_first T.ne⟩

lemma tails_sub (T : Theta G) : T.tails ⊆ T.verts.filter (G.Adj T.b) := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨T.in_verts p (Nat.sub_le _ _),(T.arm p).step_last T.ne⟩

lemma two_sub (T : Theta G) (p : Fin 3) (hi : 0 < i) (hk : i < (T.arm p).k) :
    {(T.arm p).val (i-1), (T.arm p).val (i+1)} ⊆
      T.verts.filter (G.Adj ((T.arm p).val i)) := by
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl
  · have h := (T.arm p).edge (i-1) (by omega)
    rw [show i-1+1 = i by omega] at h
    exact mem_filter.mpr ⟨T.in_verts p (by omega),h.symm⟩
  · exact mem_filter.mpr ⟨T.in_verts p (by omega),(T.arm p).edge i hk⟩

omit [DecidableRel G.Adj] in
lemma two_card (T : Theta G) (p : Fin 3) (hi : 0 < i) (hk : i < (T.arm p).k) :
    ({(T.arm p).val (i-1), (T.arm p).val (i+1)} : Finset V).card = 2 := by
  have e : (T.arm p).val (i-1) ≠ (T.arm p).val (i+1) := by
    intro he
    have := (T.arm p).inj (i-1) (by omega) (i+1) (by omega) he
    omega
  simp [e]

lemma floor_le (T : Theta G) (x : V) (hx : x ∈ T.verts) :
    T.floorDeg x ≤ inside G T.verts x := by
  rcases mem_verts.mp hx with rfl|rfl|⟨p,h⟩
  · have hh := card_le_card T.heads_sub
    simpa [inside,floorDeg,T.ne,T.card_heads] using hh
  · have hh := card_le_card T.tails_sub
    simpa [inside,floorDeg,T.ne.symm,T.card_tails] using hh
  · simp only [floorDeg, ite_eq_right h.ne_start, ite_eq_right h.ne_last, Nat.add_zero]
    obtain ⟨i,hi,hk,rfl⟩ := h
    rw [← T.two_card p hi hk]
    exact card_le_card (T.two_sub p hi hk)

omit [DecidableRel G.Adj] in
lemma floor_total (T : Theta G) :
    ∑ x ∈ T.verts, T.floorDeg x = 2*(T.verts.card+1) := by
  simp only [floorDeg, sum_add_distrib,sum_const,smul_eq_mul,
    sum_ite_eq',ite_eq_left T.left_in,ite_eq_left T.right_in]
  omega

lemma arc_bound (T : Theta G) : 2*(T.verts.card+1) ≤ arcs G T.verts := by
  rw [← T.floor_total]
  exact sum_le_sum T.floor_le

lemma at_least_two (h : x ∈ T.verts) : 2 ≤ inside G T.verts x := by
  have := T.floor_le x h
  unfold floorDeg at this
  omega

lemma sees (h : x ∈ T.verts) : Sees G T.verts x := by
  have hh := at_least_two h
  unfold inside at hh
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T.verts.filter (G.Adj x)).card by omega)
  exact ⟨_, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩

lemma no_leaf (T : Theta G) (h : T.verts = univ) : (leaves G).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hh := at_least_two (show v ∈ T.verts by rw [h];exact mem_univ _)
  rw [h,inside_full (fun x _ => mem_univ x)] at hh
  have he : G.degree v = 1 := (mem_filter.mp hv).2
  omega

lemma exact_degree (T : Theta G) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (x : V) : inside G T.verts x = T.floorDeg x := by
  have he : ∑ x ∈ T.verts, T.floorDeg x = arcs G T.verts := by
    rw [T.floor_total,T.card, h,arcs_univ,hm]
  exact ((sum_eq_sum_iff_of_le T.floor_le).mp he x (by rw [h];exact mem_univ _)).symm

lemma first_neighbor (T : Theta G) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (hy : G.Adj T.a y) : ∃ p, (T.arm p).val 1 = y := by
  have he := T.exact_degree h hm T.a
  have heq := eq_of_subset_of_card_le T.heads_sub (by
    rw [T.card_heads]
    simpa [inside,floorDeg,T.ne] using he.le)
  have hmem : y ∈ T.heads := heq.symm ▸ mem_filter.mpr ⟨by rw [h];exact mem_univ _,hy⟩
  obtain ⟨p,_,hp⟩ := mem_image.mp hmem
  exact ⟨p,hp⟩

lemma last_neighbor (T : Theta G) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (hy : G.Adj T.b y) : ∃ p, (T.arm p).val ((T.arm p).k-1) = y := by
  have he := T.exact_degree h hm T.b
  have heq := eq_of_subset_of_card_le T.tails_sub (by
    rw [T.card_tails]
    simpa [inside,floorDeg,T.ne.symm] using he.le)
  have hmem : y ∈ T.tails := heq.symm ▸ mem_filter.mpr ⟨by rw [h];exact mem_univ _,hy⟩
  obtain ⟨p,_,hp⟩ := mem_image.mp hmem
  exact ⟨p,hp⟩

lemma middle_neighbor (T : Theta G) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (p : Fin 3) (hi : 0 < i) (hk : i < (T.arm p).k) (hy : G.Adj ((T.arm p).val i) y) :
    y = (T.arm p).val (i-1) ∨ y = (T.arm p).val (i+1) := by
  have he := T.exact_degree h hm ((T.arm p).val i)
  have heq := eq_of_subset_of_card_le (T.two_sub p hi hk) (by
    rw [T.two_card _ hi hk]
    simpa [inside,floorDeg,(T.arm p).ne_start hi hk.le,(T.arm p).ne_last hk] using he.le)
  have hmem : y ∈ T.verts.filter (G.Adj ((T.arm p).val i)) :=
    mem_filter.mpr ⟨by rw [h];exact mem_univ _,hy⟩
  simpa [← heq] using hmem

end Theta
end Equality
