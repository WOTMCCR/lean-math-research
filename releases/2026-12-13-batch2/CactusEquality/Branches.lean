module
public import RingTools

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} {U H S : Finset V} {x y r : V} {i j : ℕ}

/-- The only possible exit from H inside U is at r. -/
def ClosedOff (G : SimpleGraph V) (U H : Finset V) (r : V) : Prop :=
  ∀ x ∈ H, x ≠ r → ∀ y ∈ U, G.Adj x y → y ∈ H

def track (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) : ℕ :=
  (S.filter (fun x => inside G U x = 1)).card

lemma track_sum [DecidableRel G.Adj] :
    track G U S = ∑ x ∈ S, if inside G U x = 1 then 1 else 0 := by
  simp [track,sum_boole]

lemma track_insert [DecidableEq V] [DecidableRel G.Adj] (hv : x ∉ S) :
    track G U (insert x S) = track G U S + if inside G U x = 1 then 1 else 0 := by
  rw [track_sum,sum_insert hv,track_sum,add_comm]

lemma inside_restrict [DecidableRel G.Adj] (hs : S ⊆ U)
    (h : ∀ y ∈ U, G.Adj x y → y ∈ S) : inside G S x = inside G U x := by
  have he : S.filter (G.Adj x) = U.filter (G.Adj x) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun ⟨hy,ha⟩ => ⟨hs hy,ha⟩,fun ⟨hy,ha⟩ => ⟨h _ hy ha,ha⟩⟩
  rw [inside,he,inside]

lemma inside_mono [DecidableRel G.Adj] (h : S ⊆ U) (x : V) :
    inside G S x ≤ inside G U x := card_le_card (filter_subset_filter _ h)

structure Labels (C : Ring G) (tag : V → ℕ) : Prop where
  lt : ∀ x, tag x < C.n
  fix : ∀ i < C.n, tag (C.vertex i) = i
  cross : ∀ x y, G.Adj x y → tag x ≠ tag y →
        x = C.vertex (tag x) ∧ y = C.vertex (tag y) ∧
          (tag y = left C.n (tag x) ∨ tag y = right C.n (tag x))

lemma get_labels (h : SeparatedCycles G) (C : Ring G) : ∃ tag, Labels C tag := by
  obtain ⟨tag,hl,hf,hc⟩ := h C
  exact ⟨tag,hl,hf,hc⟩

def fiber (U : Finset V) (tag : V → ℕ) (i : ℕ) : Finset V :=
  U.filter (fun x => tag x = i)

variable {C : Ring G} {tag : V → ℕ}

lemma mem_fiber : x ∈ fiber U tag i ↔ x ∈ U ∧ tag x = i := mem_filter

lemma fiber_sub : fiber U tag i ⊆ U := filter_subset _ _

lemma Labels.closed (h : Labels C tag) (U : Finset V) (i : ℕ) :
    ClosedOff G U (fiber U tag i) (C.vertex i) := by
  intro x hx hx' y hy ha
  have ht := (mem_fiber.mp hx).2
  refine mem_fiber.mpr ⟨hy,?_⟩
  by_contra hn
  have he := (h.cross x y ha (fun he => hn (he.symm.trans ht))).1
  rw [ht] at he
  exact hx' he

lemma Labels.sum_fibers (h : Labels C tag) (U : Finset V) (f : V → ℕ) :
    ∑ i ∈ range C.n, ∑ x ∈ fiber U tag i, f x = ∑ x ∈ U, f x := by
  simp only [fiber,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  simp [h.lt x]

lemma Labels.track_sum (h : Labels C tag) (U : Finset V) [DecidableRel G.Adj] :
    ∑ i ∈ range C.n, track G U (fiber U tag i) = leafCount G U := by
  simp_rw [Equality.track_sum]
  rw [h.sum_fibers]
  exact (Equality.track_sum (G:=G) (U:=U) (S:=U)).symm

variable [DecidableEq V]

lemma Labels.root (h : Labels C tag) (hs : C.verts ⊆ U) (hi : i < C.n) :
    C.vertex i ∈ fiber U tag i := mem_fiber.mpr ⟨hs (C.mem hi), h.fix _ hi⟩

lemma Labels.joined (h : Labels C tag) (hu : Joined G U)
    (hs : C.verts ⊆ U) (hi : i < C.n) : Joined G (fiber U tag i) := by
  apply joined_of_root (h.root hs hi)
  intro T ht hne hr
  obtain ⟨x,hx,y,hy,hny,hxy⟩ := hu.2 T (Subset.trans ht fiber_sub) hne
    ⟨_,hs (C.mem hi),hr⟩
  exact ⟨x,hx,y,h.closed _ i x (ht hx) (fun he => hr (he ▸ hx)) _ hy hxy,hny,hxy⟩

lemma Labels.bare (h : Labels C tag) (hu : Joined G U)
    (hs : C.verts ⊆ U) (hi : i < C.n) (hno : ¬C.occupied U i) :
    fiber U tag i = {C.vertex i} := by
  have hr := h.root hs hi
  refine Subset.antisymm ((h.joined hu hs hi).closed (singleton_subset_iff.mpr hr)
    (singleton_nonempty _) ?_) (singleton_subset_iff.mpr hr)
  intro x hx y hy ha
  rw [mem_singleton.mp hx] at ha
  by_cases hcy : y ∈ C.verts
  · obtain ⟨j,hj,rfl⟩ := C.from_mem hcy
    have he := (h.fix _ hj).symm.trans (mem_fiber.mp hy).2
    exact mem_singleton.mpr (congrArg C.vertex he)
  · exact (hno ⟨_,(mem_fiber.mp hy).1,hcy,ha⟩).elim

lemma Labels.external_mem (h : Labels C tag) (hy : y ∈ U) (hny : y ∉ C.verts)
    (hi : i < C.n) (ha : G.Adj (C.vertex i) y) : y ∈ fiber U tag i := by
  refine mem_fiber.mpr ⟨hy,?_⟩
  by_contra hn
  have he := (h.cross _ _ ha (fun e => hn (e.symm.trans (h.fix _ hi)))).2.1
  exact hny (he.symm ▸ C.mem (h.lt y))

lemma Labels.on_cycle (h : Labels C tag) (hi : i < C.n)
    (hy : y ∈ C.verts) (ha : G.Adj (C.vertex i) y) :
    y = C.vertex (left C.n i) ∨ y = C.vertex (right C.n i) := by
  obtain ⟨j,hj,rfl⟩ := C.from_mem hy
  have hne : tag (C.vertex i) ≠ tag (C.vertex j) := by
    rw [h.fix i hi,h.fix j hj]
    exact fun e => ha.ne (congrArg C.vertex e)
  have he := (h.cross _ _ ha hne).2.2
  rw [h.fix i hi,h.fix j hj] at he
  exact he.imp (congrArg C.vertex) (congrArg C.vertex)

variable [DecidableRel G.Adj]

lemma Labels.arc_share (h : Labels C tag) (hs : C.verts ⊆ U)
    (hi : i < C.n) :
    arcs G (fiber U tag i) + 2 ≤ ∑ x ∈ fiber U tag i, inside G U x := by
  let S := fiber U tag i
  have hr : C.vertex i ∈ S := h.root hs hi
  have hh : ∑ x ∈ S, (if x = C.vertex i then 2 else 0 : ℕ) = 2 := by simp [hr]
  change arcs G S + 2 ≤ ∑ x ∈ S, inside G U x
  rw [arcs,← hh,← sum_add_distrib]
  refine sum_le_sum ?_
  intro x _
  split
  · next hx =>
    subst x
    let a := C.vertex (left C.n i)
    let b := C.vertex (right C.n i)
    have ha : a ∉ S := fun hm => left_ne C.size hi
      ((h.fix _ (left_lt hi)).symm.trans (mem_fiber.mp hm).2)
    have hb : b ∉ S := fun hm => right_ne C.size hi
      ((h.fix _ (right_lt hi)).symm.trans (mem_fiber.mp hm).2)
    have hne : a ≠ b := C.ne (left_lt hi) (right_lt hi) (left_ne_right C.size hi)
    have ha' : a ∉ insert b S := fun hm => ha ((mem_insert.mp hm).resolve_left hne)
    have ht : insert a (insert b S) ⊆ U :=
      insert_subset (hs (C.mem (left_lt hi))) (insert_subset (hs (C.mem (right_lt hi))) fiber_sub)
    have hfin := inside_mono (G:=G) ht (C.vertex i)
    rw [inside_insert G ha', inside_insert G hb, ite_eq_left (C.prev hi).symm,
       ite_eq_left (C.edge i hi).symm] at hfin
    omega
  · rw [add_zero]
    exact inside_mono fiber_sub _

lemma Labels.arc_sum (h : Labels C tag) (hs : C.verts ⊆ U) :
    (∑ i ∈ range C.n, arcs G (fiber U tag i)) + 2*C.n ≤ arcs G U := by
  have hh : (∑ i ∈ range C.n, (arcs G (fiber U tag i) + 2)) ≤
      ∑ i ∈ range C.n, ∑ x ∈ fiber U tag i, inside G U x :=
    sum_le_sum (fun i hi => h.arc_share hs (mem_range.mp hi))
  rw [sum_add_distrib,h.sum_fibers] at hh
  simpa [arcs,mul_comm] using hh

end Equality

