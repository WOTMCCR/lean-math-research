module
public import CactusEdges
public import Classification

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {H K S : Finset V}
  {C : Ring G} {x y z : V} {i j : ℕ}

lemma Joined.cross_inside (h : Joined G H) (hx : x ∈ H) (hz : z ∈ H)
    (hs : x ∈ S) (hn : z ∉ S) :
    ∃ a ∈ S, ∃ b ∈ H, b ∉ S ∧ G.Adj a b := by
  obtain ⟨a,ha,b,hb,hnb,hab⟩ := h.2 (S ∩ H) inter_subset_right
    ⟨_,mem_inter.mpr ⟨hs,hx⟩⟩ ⟨_,hz,fun hm => hn (mem_inter.mp hm).1⟩
  exact ⟨_,(mem_inter.mp ha).1,b,hb,fun h => hnb (mem_inter.mpr ⟨h,hb⟩),hab⟩

lemma Joined.merge (h : Joined G H) (k : Joined G K) (hz : z ∈ H) (hk : z ∈ K) :
    Joined G (H ∪ K) := by
  apply joined_of_root (mem_union_left K hz)
  intro S hs hne hn
  obtain ⟨x,hx⟩ := hne
  rcases mem_union.mp (hs hx) with hh|hh
  · obtain ⟨a,ha,b,hb,hnb,hab⟩ := h.cross_inside hh hz hx hn
    exact ⟨a,ha,b,mem_union_left K hb,hnb,hab⟩
  · obtain ⟨a,ha,b,hb,hnb,hab⟩ := k.cross_inside hh hk hx hn
    exact ⟨a,ha,b,mem_union_right H hb,hnb,hab⟩

/-- x is the i-th cycle vertex or can be reached from it with only
off-cycle vertices after the first step. -/
def Touches (C : Ring G) (x : V) (i : ℕ) : Prop :=
  i < C.n ∧ (x = C.vertex i ∨ ∃ H, Joined G H ∧ (∀ a ∈ H, a ∉ C.verts) ∧
    x ∈ H ∧ Sees G H (C.vertex i))

lemma Touches.ring (h : Touches C x i) (hx : x ∈ C.verts) : x = C.vertex i := by
  rcases h.2 with he|⟨_,_,hs,hx',_⟩
  · exact he
  · exact (hs x hx' hx).elim

lemma Touches.unique (hG : EdgeCactus G) (hi : Touches C x i) (hj : Touches C x j) :
    i = j := by
  by_cases hc : x ∈ C.verts
  · exact C.inj _ hi.1 _ hj.1 ((hi.ring hc).symm.trans (hj.ring hc))
  obtain ⟨H,hh,hs,hx,ha⟩ := hi.2.resolve_left (fun e => hc (e.symm ▸ C.mem hi.1))
  obtain ⟨K,hk,ht,hx',hb⟩ := hj.2.resolve_left (fun e => hc (e.symm ▸ C.mem hj.1))
  apply Ring.no_detour hG hi.1 hj.1 (hh.merge hk hx hx') _
    (sees_mono ha subset_union_left) (sees_mono hb subset_union_right)
  intro a ha
  exact (mem_union.mp ha).elim (hs a) (ht a)

lemma Touches.next (h : Touches C x i) (ha : G.Adj x y) (hy : y ∉ C.verts) :
    Touches C y i := by
  refine ⟨h.1,.inr ?_⟩
  rcases h.2 with he|⟨H,hh,hs,hx,hc⟩
  · subst x
    exact ⟨{y},joined_singleton _ _,by simpa using hy,mem_singleton_self _,
      y,mem_singleton_self _,ha⟩
  · by_cases hh' : y ∈ H
    · exact ⟨H,hh,hs,hh',hc⟩
    refine ⟨insert y H,hh.insert_vertex hh' ⟨_,hx,ha.symm⟩,?_,
      mem_insert_self _ _,sees_mono hc (subset_insert _ _)⟩
    intro a h
    rcases mem_insert.mp h with rfl|h
    · exact hy
    · exact hs _ h

variable [Fintype V]

lemma touches_all (hG : G.Connected) (C : Ring G) (x : V) : ∃ i, Touches C x i := by
  classical
  let S := univ.filter (fun y => ∃ i, Touches C y i)
  have hc : C.verts ⊆ S := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := C.from_mem hy
    exact mem_filter.mpr ⟨mem_univ _,i,hi,.inl rfl⟩
  have hcl : ∀ a ∈ S, ∀ b ∈ univ, G.Adj a b → b ∈ S := by
    intro a ha b hb hab
    by_cases h : b ∈ C.verts
    · exact hc h
    obtain ⟨i,hi⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨hb,i,hi.next hab h⟩
  have hs := (joined_univ hG).closed (subset_univ S) ⟨_,hc C.zero_in⟩ hcl
  exact (mem_filter.mp (hs (mem_univ x))).2

theorem EdgeCactus.separated (h : EdgeCactus G) (hG : G.Connected) : SeparatedCycles G := by
  intro C
  choose tag ht using touches_all hG C
  refine ⟨tag,fun x => (ht x).1,?_,?_⟩
  · intro i hi
    exact Touches.unique h (ht _) ⟨hi,.inl rfl⟩
  · intro x y ha hne
    have hx : x ∈ C.verts := by
      by_contra hnx
      exact hne (Touches.unique h (ht x) ((ht y).next ha.symm hnx))
    have hy : y ∈ C.verts := by
      by_contra hny
      exact hne (Touches.unique h ((ht x).next ha hny) (ht y))
    have he := (ht x).ring hx
    have hf := (ht y).ring hy
    refine ⟨he,hf,Ring.no_chord h (ht x).1 (ht y).1 ?_⟩
    rwa [← he,← hf]

/-- Problem 5.1: reduction characterization for ordinary connected cacti,
including K₂. The terminal tree threshold is the known DHH criterion. -/
theorem cactus_classification [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 1 < Fintype.card V) (hc : EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ Reduction G univ :=
  separated_classification hG hn (hc.separated hG)

end Equality
