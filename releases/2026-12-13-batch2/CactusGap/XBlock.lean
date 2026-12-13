module
public import XLeaf

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

structure Block (G : SimpleGraph V) (U D : Finset V) (r : V) : Prop where
  sub : D ⊆ U
  nonempty : D.Nonempty
  root : r ∈ U \ D
  exits : ∀ x ∈ D, ∀ y ∈ U, G.Adj x y → y ∈ D ∨ y = r

lemma Block.closed (h : Block G U D r) (hx : x ∈ U \ D) (hn : x ≠ r)
    (hy : y ∈ U) (ha : G.Adj x y) : y ∈ U \ D :=
  mem_sdiff.mpr ⟨hy,fun he => hn ((h.exits y he _ (mem_sdiff.mp hx).1 ha.symm).resolve_left
    (mem_sdiff.mp hx).2)⟩

lemma Block.joined (h : Block G U D r) (hu : Joined G U) : Joined G (U \ D) := by
  apply joined_of_root h.root
  intro T ht hne hr
  obtain ⟨x,hx,y,hy,hny,ha⟩ := hu.2 T (Subset.trans ht sdiff_subset) hne
    ⟨_,(mem_sdiff.mp h.root).1,hr⟩
  exact ⟨x,hx,y,h.closed (ht hx) (fun e => hr (e ▸ hx)) hy ha,hny,ha⟩

lemma Block.strict (h : Block G U D r) : U \ D ⊂ U := by
  obtain ⟨v,hv⟩ := h.nonempty
  exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨v,h.sub hv,fun he => (mem_sdiff.mp he).2 hv⟩

lemma Thin.block (h : Thin G U x r) : Block G U {x} r := by
  refine ⟨singleton_subset_iff.mpr h.1,singleton_nonempty _,mem_sdiff.mpr
    ⟨h.2.1,fun e => h.2.2.1.ne.symm (mem_singleton.mp e)⟩,?_⟩
  intro z hz v hv ha
  exact .inr (h.2.2.2 v hv ((mem_singleton.mp hz) ▸ ha))

namespace Ring

omit [DecidableEq V] in
lemma end_lt (C : Ring G) : C.n-2+1 < C.n := by have := C.size;omega
omit [DecidableEq V] in
lemma path_lt (hi : i ≤ C.n-2) : i+1 < C.n := lt_of_le_of_lt (by omega) C.end_lt
lemma path_mem (hi : i ≤ C.n-2) : C.tailAt i ∈ C.pathSet :=
  mem_image_of_mem _ (mem_range.mpr (by omega))

lemma from_path (hx : x ∈ C.pathSet) : ∃ i ≤ C.n-2, x = C.tailAt i := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hx
  exact ⟨i,by have := mem_range.mp hi;omega,he.symm⟩

omit [DecidableEq V] in
lemma ori_ne (hi : i ≤ C.n-2) : C.tailAt i ≠ C.vertex 0 :=
  C.ne (path_lt hi) C.zero_lt (by omega)

omit [DecidableEq V] in
lemma tail_inj (hi : i ≤ C.n-2) (hj : j ≤ C.n-2) (he : C.tailAt i = C.tailAt j) : i = j := by
  have := C.inj _ (path_lt hi) _ (path_lt hj) he
  omega

omit [DecidableEq V] in
lemma tail_on (C : Ring G) : Set.InjOn C.tailAt (↑(range (C.n-2+1)) : Set ℕ) := by
  intro i hi j hj he
  exact tail_inj (by have := mem_range.mp hi;omega) (by have := mem_range.mp hj;omega) he

lemma path_card (C : Ring G) : C.pathSet.card = C.n-2+1 := by
  rw [pathSet,card_image_of_injOn C.tail_on,card_range]

lemma zero_off (C : Ring G) : C.vertex 0 ∉ C.pathSet := by
  intro h
  obtain ⟨i,hi,he⟩ := from_path h
  exact ori_ne hi he.symm

lemma path_sub (C : Ring G) : C.pathSet ⊆ C.verts := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := from_path hv
  exact C.mem (path_lt hi)

lemma path_or_zero (hx : x ∈ C.verts) : x ∈ C.pathSet ∨ x = C.vertex 0 := by
  obtain ⟨i,hi,rfl⟩ := C.from_mem hx
  cases i with
  | zero => exact .inr rfl
  | succ i => exact .inl (path_mem (i:=i) (by omega))

omit [DecidableEq V] in
lemma end_ne (C : Ring G) : C.tailAt 0 ≠ C.tailAt (C.n-2) := by
  have := C.size
  intro he
  have := tail_inj (by omega) le_rfl he
  omega

end Ring

lemma LastRing.block (h : LastRing C U) : Block G U C.pathSet (C.vertex 0) := by
  refine ⟨Subset.trans C.path_sub h.1,⟨C.tailAt 0,Ring.path_mem (by omega)⟩,
    mem_sdiff.mpr ⟨h.1 C.zero_in,C.zero_off⟩,?_⟩
  intro v hv y hy ha
  apply Ring.path_or_zero
  obtain ⟨i,hi,rfl⟩ := Ring.from_path hv
  by_contra hh
  exact h.2 _ (Ring.path_lt hi) (by omega) ⟨y,hy,hh,ha⟩

variable [DecidableRel G.Adj]

theorem color (hc : SeparatedCycles G) (hu : Joined G U) (k : V → Ink) :
    ∃ z L, Paint G U k z L := by
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    by_cases h : 1 < U.card
    · obtain ⟨x,hx⟩ := hu.1
      rcases get_tip hc hu hx h with ⟨y,r,ht,_⟩|⟨C,ht,_⟩
      · have hp := ht.block.strict
        have hj := ht.block.joined hu
        rw [sdiff_singleton_eq_erase] at hp hj
        obtain ⟨_,_,hh⟩ := ih _ hp hj (newLeaf k y r)
        exact ⟨_,_,.leaf ht hh⟩
      · obtain ⟨_,_,hh⟩ := ih _ ht.block.strict (ht.block.joined hu) (newRing C k)
        exact ⟨_,_,.ring ht hh⟩
    · have he := card_pos.mpr hu.1
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card=1 by omega)
      exact ⟨_,_,.last v k⟩

end CGap
