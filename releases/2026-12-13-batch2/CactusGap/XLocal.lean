module
public import GapTools

@[expose] public section
namespace CGap
open Finset SimpleGraph

open Gap
variable {V : Type*} {G : SimpleGraph V} {U S : Finset V} {v : V}

def Sees (G : SimpleGraph V) (U : Finset V) (x : V) : Prop := ∃ y ∈ U, G.Adj x y

lemma sees_mono (ha : Sees G S v) (hs : S ⊆ U) : Sees G U v := by
  obtain ⟨x,hx,h⟩ := ha
  exact ⟨x,hs hx,h⟩

lemma joined_univ [Fintype V] (h : G.Connected) : Joined G univ := by
  obtain ⟨x⟩ := h.nonempty
  refine ⟨⟨x,mem_univ _⟩,?_⟩
  intro S _ hs hproper
  obtain ⟨y,_,hy⟩ := hproper
  obtain ⟨a,ha,b,hb,h⟩ := crossing h hs ⟨y,hy⟩
  exact ⟨a,ha,b,mem_univ _,hb,h⟩

lemma Joined.closed (h : Joined G U) (hs : S ⊆ U) (hn : S.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ U, G.Adj x y → y ∈ S) : U ⊆ S := by
  intro y hy
  by_contra hny
  obtain ⟨a,ha,b,hb,hnb,hab⟩ := h.2 S hs hn ⟨y,hy,hny⟩
  exact hnb (hc _ ha _ hb hab)

lemma joined_singleton (G : SimpleGraph V) (v : V) : Joined G {v} := by
  refine ⟨singleton_nonempty _,?_⟩
  intro S hs hne hpr
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hny⟩ := hpr
  have he : y = x := (mem_singleton.mp hy).trans (mem_singleton.mp (hs hx)).symm
  exact (hny (he.symm ▸ hx)).elim

variable [DecidableEq V]

lemma joined_of_root {r : V} (hr : r ∈ U)
    (h : ∀ S ⊆ U, S.Nonempty → r ∉ S → ∃ x ∈ S, ∃ y ∈ U, y ∉ S ∧ G.Adj x y) :
    Joined G U := by
  refine ⟨⟨r,hr⟩,?_⟩
  intro S hs hne hpr
  by_cases hrs : r ∈ S
  · obtain ⟨y,hy,hny⟩ := hpr
    obtain ⟨a,ha,b,hb,hnb,hab⟩ := h (U \ S) sdiff_subset
      ⟨y,mem_sdiff.mpr ⟨hy,hny⟩⟩ (fun h => (mem_sdiff.mp h).2 hrs)
    have hbs : b ∈ S := by
      by_contra hn
      exact hnb (mem_sdiff.mpr ⟨hb,hn⟩)
    exact ⟨b,hbs,a,(mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2,hab.symm⟩
  · exact h _ hs hne hrs

lemma Joined.insert_vertex (h : Joined G U) (hv : v ∉ U) (ha : Sees G U v) :
    Joined G (insert v U) := by
  apply joined_of_root (mem_insert_self _ _)
  intro T ht hne hvt
  have ht' : T ⊆ U := by
    intro x hx
    exact (mem_insert.mp (ht hx)).resolve_left (by rintro rfl; exact hvt hx)
  by_cases hu : U ⊆ T
  · obtain ⟨x,hx,ha⟩ := ha
    exact ⟨x,hu hx,v,mem_insert_self _ _,hvt,ha.symm⟩
  · obtain ⟨x,hx,y,hy,hny,hxy⟩ := h.2 T ht' hne (not_subset.mp hu)
    exact ⟨x,hx,y,mem_insert_of_mem hy,hny,hxy⟩


end CGap

