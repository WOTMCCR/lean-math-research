module
public import XBalance
public import GapArcs

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}


variable [DecidableRel G.Adj] [Fintype V]

omit [DecidableEq V] in
lemma deg_univ (x : V) : deg G univ x = G.degree x :=
  Gap.inside_full fun _ _ => mem_univ _

def Touched (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : V → Ink) :=
  ∀ v ∈ U, k v ≠ .two → deg G U v < G.degree v

lemma Touched.down (h : Touched G U k) (hb : Block G U D r) (hl : 0 < deg G D r) (s : Sig) :
    Touched G (U \ D) (repaint k r s) := by
  intro v hv hne
  have hv' := (mem_sdiff.mp hv).1
  by_cases he : v = r
  · subst v
    have hm : deg G U r ≤ deg G univ r :=
      card_le_card (filter_subset_filter _ (subset_univ U))
    rw [deg_univ,deg_split hb.sub] at hm
    omega
  · rw [repaint,ite_eq_right he] at hne
    have hm := h v hv' hne
    rw [deg_split hb.sub] at hm
    omega

lemma LastRing.rare_of (hc : SeparatedCycles G) (h : LastRing C U) (ht : Touched G U k)
    (hz : (turnRing C k).1.info.2 = 0) : C.verts ∈ rare G := by
  have hi := pure_scan_le (word C k) (C.n-2) (by change (turnRing C k).1.info.2 < 3;omega)
  have hs0 : (turnRing C k).1.info.2 = (C.n-2+1)%3 := hi.1
  have hs := C.size
  classical
  unfold rare
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),C,rfl,by omega,_,C.zero_in,?_⟩
  intro v hv hne
  have hp := (Ring.path_or_zero hv).resolve_right hne
  have he : k v = .one := by
    obtain ⟨i,hi',rfl⟩ := Ring.from_path hp
    exact hi.2 i hi'
  have hm := ht v (h.1 hv) (by simp [he])
  rw [h.degree hc hp] at hm
  omega

noncomputable def leftIn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  (rare G).filter (fun S => S ⊆ U)

lemma left_mono (hu : T ⊆ U) : leftIn G T ⊆ leftIn G U := by
  intro S hS
  obtain ⟨hS,hs⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨hS,hs.trans hu⟩

lemma Paint.rare_le (hc : SeparatedCycles G) {z : ℕ} {L : ℕ → ℕ}
    (h : Paint G U k z L) (ht : Touched G U k) : z ≤ (leftIn G U).card := by
  induction h with
  | last => exact Nat.zero_le _
  | @leaf U x r k z L h _ ih =>
    have hh := ht.down h.block (by rw [h.degree.1];decide) (leafSig (k x))
    rw [sdiff_singleton_eq_erase] at hh
    exact (ih hh).trans (card_le_card (left_mono (erase_subset x U)))
  | @ring U C k z L h _ ih =>
    have hh := ht.down h.block (by rw [C.root_degree hc];decide) (turnRing C k).1.info.1
    specialize ih hh
    have hs := left_mono (G:=G) (T:=U \ C.pathSet) (U:=U) sdiff_subset
    unfold mark
    split
    · next hz =>
      have hlt : leftIn G (U \ C.pathSet) ⊂ leftIn G U := by
        refine ⟨hs,fun hsub => ?_⟩
        have hh' := (mem_filter.mp (hsub (mem_filter.mpr ⟨h.rare_of hc ht hz,h.1⟩))).2
        have hp : C.tailAt 0 ∈ C.pathSet := Ring.path_mem (Nat.zero_le _)
        exact (mem_sdiff.mp (hh' (C.path_sub hp))).2 hp
      have := card_lt_card hlt
      omega
    · simpa using ih.trans (card_le_card hs)

end CGap
