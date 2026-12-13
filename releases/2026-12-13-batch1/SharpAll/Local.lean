module
public import CactusDefs
public import Sharp

@[expose] public section

namespace Equality
open SimpleGraph Finset Total

variable {V : Type*} {G : SimpleGraph V} {U S : Finset V} {v : V}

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

variable [DecidableRel G.Adj]

def budget (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  arcs G S + 2 * leafCount G S

def Strict (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ D, AllSeen G S D → budget G S < 4*D.card

lemma sharp_iff_strict [Fintype V] (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ Strict G univ := by
  have hl : leafCount G univ = (leaves G).card := by
    unfold leafCount leaves
    congr 1
    ext x
    have hi : inside G univ x = G.degree x := inside_full fun v _ => mem_univ _
    simp only [mem_filter,← hi]
    rfl
  rw [sharp_iff hG hn]
  have hb : budget G univ = 2*G.edgeFinset.card + 2*(leaves G).card := by
    rw [budget,arcs_univ,hl]
  constructor
  · intro h D hD
    have := domination_le (D:=D) (G:=G) (fun v => hD.2 v (mem_univ _))
    omega
  · intro h
    obtain ⟨D,hD,hc⟩ := dom_minimum hG (by omega)
    have := h D ⟨subset_univ _,fun v _ => hD v⟩
    omega

omit [DecidableEq V] in
lemma not_strict_pair {A B : Finset V} (ha : AllSeen G U A) (hb : AllSeen G U B)
    (hc : 2*(A.card+B.card) ≤ budget G U) : ¬Strict G U := by
  intro h
  have := h A ha
  have := h B hb
  omega

omit [DecidableEq V] in
lemma inside_ge_two {x y z : V} (hy : y ∈ U) (hz : z ∈ U) (hne : y ≠ z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : 2 ≤ inside G U x :=
  one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,z,mem_filter.mpr ⟨hz,hxz⟩,hne⟩

end Equality
