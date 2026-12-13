module
public import Expansion
public import TreeEnd
public import RingPatterns

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U : Finset V}

/-- Every sharp cactus reduces to a tight tree or is itself a bare cycle. -/
lemma reduction_of_strict (hG : SeparatedCycles G) (hu : Joined G U) (h : Strict G U) :
    Reduction G U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hcy : ∃ C : Ring G, C.verts ⊆ U
    · obtain ⟨C,hs⟩ := hcy
      by_cases he : C.verts = U
      · exact .cycle C he (strict_cycle hG hu hs h)
      obtain ⟨i,hi,hoc⟩ := C.exists_occupied hu hs he
      let D := C.rotate i hi
      have hd : D.verts ⊆ U := by change (C.rotate i hi).verts ⊆ U; rwa [C.rotate_verts hi]
      have h₀ : D.occupied U 0 := (C.rotate_occupied_zero hi).mpr hoc
      obtain ⟨hl,ht⟩ := strict_occupied hG hu hd h h₀
      have hlt : D.prune U ⊂ U := by
        refine ⟨Ring.prune_sub hd,?_⟩
        intro hsub
        have := card_le_card hsub
        have := Ring.prune_size hd
        have := D.size
        omega
      exact .attach D ht hl (ih _ hlt (Ring.joined_prune hu ht) ((Ring.strict_prune hG ht hl).mp h))
    · have hn : ∀ C : Ring G, ¬C.verts ⊆ U := fun C hh => hcy ⟨C,hh⟩
      exact .tree ((tight_iff hu hn).mpr h)

lemma Reduction.strict (hG : SeparatedCycles G) (hr : Reduction G U) : Strict G U := by
  induction hr with
  | tree h => exact (tight_iff h.1 h.2.1).mp h
  | cycle C he hl => rw [← he];exact C.strict_bare hG hl
  | attach C ht hl _ ih => exact (Ring.strict_prune hG ht hl).mpr ih

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma two_members {D : Finset V} (hu : U.Nonempty) (h : AllSeen G U D) : 2 ≤ D.card := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨x,hx,_⟩ := h.2 _ hv
  obtain ⟨y,hy,ha⟩ := h.2 _ (h.1 hx)
  exact one_lt_card.mpr ⟨x,hx,y,hy,ha.ne⟩

variable [Fintype V]

lemma two_sharp (hG : G.Connected) (hn : Fintype.card V = 2) :
    G.totalDominationNumber = G.annihilationNumber + 1 ∧ Strict G univ := by
  have hu := joined_univ hG
  have hne : 1 < Fintype.card V := by omega
  have hcard : (univ : Finset V).card = 2 := by rwa [card_univ]
  have hcy : ∀ C : Ring G, ¬ C.verts ⊆ univ := by
    intro C hs
    have hc := card_le_card hs
    rw [C.card,hcard] at hc
    exact (by have := C.size;omega : False)
  have ht := tree_arcs hu hcy
  have hstrict : Strict G univ := by
    intro D hD
    have hb := two_members hu.1 hD
    have hl : leafCount G univ ≤ (univ : Finset V).card := card_le_card (filter_subset _ _)
    unfold budget
    omega
  refine ⟨?_,hstrict⟩
  obtain ⟨x,hx⟩ := hu.1
  have hw : ∑ w ∈ ({x} : Finset V), G.degree w ≤ G.edgeFinset.card := by
    simpa using G.degree_le_card_edgeFinset x
  have ha := annihilation_of_subset G hw
  rw [card_singleton] at ha
  have he := annihilation_edge_bound hG hne
  have hl : (leaves G).card ≤ (univ : Finset V).card := card_le_card (subset_univ _)
  have hg := domination_le_card hG hne
  obtain ⟨D,hD,hc⟩ := dom_minimum hG hne
  have hh := two_members hu.1 (D:=D) ⟨subset_univ _,fun v _ => hD v⟩
  rw [arcs_univ] at ht
  omega

theorem separated_classification (hG : G.Connected) (hn : 1 < Fintype.card V)
    (hc : SeparatedCycles G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ Reduction G univ := by
  have h : G.totalDominationNumber = G.annihilationNumber + 1 ↔ Strict G univ := by
    by_cases hn' : 2 < Fintype.card V
    · exact sharp_iff_strict hG hn'
    obtain ⟨hg,hs⟩ := two_sharp hG (by omega)
    exact ⟨fun _ => hs,fun _ => hg⟩
  exact h.trans ⟨reduction_of_strict hc (joined_univ hG),Reduction.strict hc⟩

end Equality
