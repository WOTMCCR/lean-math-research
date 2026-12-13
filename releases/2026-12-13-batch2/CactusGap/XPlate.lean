module
public import XSquare

@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph


open CGap
variable {c i : ℕ} {C : Ring (graph c)} {x y : V c}

lemma two_near {x y z w : V c} (hi : i < c) (hx : x ∈ plate c i) (hy : y ∈ plate c i)
    (hz : z ∈ plate c i) (hw : w ∈ plate c i)
    (hxy : (graph c).Adj x y) (hxz : (graph c).Adj x z) (hxw : (graph c).Adj x w) (hne : z ≠ w) :
    y = z ∨ y = w := by
  rw [on_plate] at hx hy hz hw
  change y.val ∈ row c x.val at hxy
  change z.val ∈ row c x.val at hxz
  change w.val ∈ row c x.val at hxw
  have hne' : z.val ≠ w.val := fun h => hne (Fin.ext h)
  simp only [Fin.ext_iff]
  have : x.val = 6*i+1 ∨ x.val = 6*i+2 ∨ x.val = 6*i+3 ∨ x.val = 6*i+4 := by omega
  rcases this with e|e|e|e
  · simp only [e,form1 hi,mem_insert,mem_singleton] at hxy hxz hxw
    omega
  · simp only [e,form2 hi,mem_insert,mem_singleton] at hxy hxz hxw
    omega
  · simp only [e,form3 hi,mem_insert,mem_singleton] at hxy hxz hxw
    omega
  · simp only [e,form4 hi,mem_insert,mem_singleton] at hxy hxz hxw
    omega

lemma edge_plate (hi : i < c) (h : C.verts = plate c i) :
    C.hasEdge x y ↔ x ∈ plate c i ∧ y ∈ plate c i ∧ (graph c).Adj x y := by
  constructor
  · rw [← h]
    rintro ⟨j,hj,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact ⟨C.mem hj,C.mem (right_lt hj),C.edge _ hj⟩
    · exact ⟨C.mem (right_lt hj),C.mem hj,(C.edge _ hj).symm⟩
  · rintro ⟨hx,hy,hxy⟩
    obtain ⟨j,hj,rfl⟩ := C.from_mem (h.symm ▸ hx)
    have hl := left_lt hj
    have hr := right_lt hj
    have hin (j : ℕ) (hj : j < C.n) : C.vertex j ∈ plate c i := h ▸ C.mem hj
    rcases two_near hi hx hy (hin _ hl) (hin _ hr) hxy (C.prev hj) (C.edge _ hj)
      (C.ne hl hr (left_ne_right C.size hj)) with rfl|rfl
    · exact ⟨_,hl,.inr ⟨rfl,by rw [right_left hj]⟩⟩
    · exact C.has_step hj

lemma disjoint_index {j : ℕ} (hx : x ∈ plate c i) (hy : x ∈ plate c j) : i=j := by
  rw [on_plate] at hx hy
  omega

theorem cactus (c : ℕ) : EdgeCactus (graph c) := by
  rintro C D ⟨x,y,hC,hD⟩ u v
  obtain ⟨i,hi,hp⟩ := square C
  obtain ⟨j,hj,hq⟩ := square D
  have e := disjoint_index ((edge_plate hi hp).mp hC).1 ((edge_plate hj hq).mp hD).1
  subst j
  rw [edge_plate hi hp,edge_plate hj hq]

end Gap.Chain
