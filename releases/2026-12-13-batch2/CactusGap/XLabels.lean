module
public import XTurns

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {U H S : Finset V} {x y r : V} {i j : ℕ}

/-- The only possible exit from H inside U is at r. -/
def ClosedOff (G : SimpleGraph V) (U H : Finset V) (r : V) : Prop :=
  ∀ x ∈ H, x ≠ r → ∀ y ∈ U, G.Adj x y → y ∈ H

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


end CGap

