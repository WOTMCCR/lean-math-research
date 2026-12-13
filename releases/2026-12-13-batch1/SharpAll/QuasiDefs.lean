module
public import AllGraphs

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V}

/-- For connected G, G is not a tree, and deleting one vertex leaves
a connected acyclic induced graph. Meeting all rings means precisely
that none survives the deletion. -/
def NontrivialQuasi (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  Nonempty (Ring G) ∧ ∃ z, Joined G (univ.erase z) ∧ ∀ C : Ring G, z ∈ C.verts

/-- The two unicyclic alternatives: a bare cycle not divisible by four,
or one terminal 2 mod 4 cycle reducing in one step to a leaf-coded tree. -/
def OneRingForm (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Prop :=
  EdgeCactus G ∧
    ((∃ C : Ring G, C.verts = univ ∧ C.n % 4 ≠ 0) ∨
      ∃ C : Ring G, C.terminal univ ∧ C.n % 4 = 2 ∧
        (∀ D : Ring G, ¬ D.verts ⊆ C.prune univ) ∧
        ∃ P : Finset V, LeafCode G (C.prune univ) P)

variable [Fintype V] [DecidableEq V]

lemma Ring.no_delete_root {C : Ring G} (ht : C.terminal univ) :
    ¬Joined G (univ.erase (C.vertex 0)) := by
  intro hj
  obtain ⟨x,hx,hx',_⟩ := ht.2.1
  have hs : univ \ C.verts ⊆ univ.erase (C.vertex 0) := by
    intro y hy
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ C.zero_in),mem_univ _⟩
  obtain ⟨v,hv,w,hw,hn,ha⟩ := hj.2 _ hs ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
    ⟨_,mem_erase.mpr ⟨C.first_edge.ne.symm,mem_univ _⟩,fun h => (mem_sdiff.mp h).2 C.one_in⟩
  exact hn ((mem_insert.mp (Ring.prune_out ht hv (mem_univ _) ha)).resolve_left
    (mem_erase.mp hw).1)

variable [DecidableRel G.Adj]

lemma Ring.quasi_prune {C : Ring G} (hq : NontrivialQuasi G) (ht : C.terminal univ) :
    ∀ D : Ring G, ¬ D.verts ⊆ C.prune univ := by
  obtain ⟨z,hj,hz⟩ := hq.2
  have hn : z ≠ C.vertex 0 := fun e => Ring.no_delete_root ht (e ▸ hj)
  intro D hs
  have he : z = C.vertex 1 := by
    rcases mem_insert.mp (hs (hz D)) with he|he
    · exact he
    · exact ((mem_sdiff.mp ((mem_insert.mp he).resolve_left hn)).2 (hz C)).elim
  obtain ⟨i,hi,hz'⟩ := D.from_mem (hz D)
  have h := D.inside_lower hs hi
  rw [← hz',he,Ring.degree_leaf ht] at h
  omega

omit [Fintype V] in
lemma acyclic_code {U : Finset V} (h : CactusForm G U) (ha : ∀ D : Ring G, ¬D.verts ⊆ U) :
    ∃ P : Finset V, LeafCode G U P := by
  cases h with
  | tree _ _ P hp => exact ⟨P,hp⟩
  | cycle C he _ => exact (ha _ he.subset).elim
  | attach C ht _ _ => exact (ha C ht.1).elim

lemma single_ring (hq : NontrivialQuasi G) (hc : EdgeCactus G)
    (h : CactusForm G univ) : OneRingForm G := by
  refine ⟨hc,?_⟩
  cases h with
  | tree _ ha _ _ =>
    obtain ⟨C⟩ := hq.1
    exact (ha C (subset_univ _)).elim
  | cycle C he hl => exact .inl ⟨C,he,hl⟩
  | attach C ht hl hrec =>
    have ha := Ring.quasi_prune hq ht
    exact .inr ⟨C,ht,hl,ha,acyclic_code hrec ha⟩

lemma OneRingForm.form (hg : G.Connected) (h : OneRingForm G) : CactusForm G univ := by
  rcases h.2 with ⟨C,he,hl⟩|⟨C,ht,hl,ha,P,hp⟩
  · exact .cycle C he hl
  · exact .attach C ht hl (.tree (Ring.joined_prune (joined_univ hg) ht) ha P hp)

/-- Hua–Hua–Klavžar–Xu, question following Theorem 1.2.
No recursive reduction remains on the right. -/
theorem quasi_iff (hg : G.Connected) (hq : NontrivialQuasi G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      OneRingForm G ∨ PureOneTheta G := by
  have hn : 1 < Fintype.card V := by
    obtain ⟨C⟩ := hq.1
    have hh := card_le_univ C.verts
    rw [C.card] at hh
    exact C.one_lt.trans_le hh
  rw [all_graphs_iff hg hn]
  exact ⟨fun h => h.imp_left (fun hh => single_ring hq hh.1 hh.2),
    fun h => h.imp_left (fun hh => ⟨hh.1,hh.form hg⟩)⟩

end Equality
