module
public import Compression

@[expose] public section

namespace Equality.Ring
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {C : Ring G}
  {U D : Finset V} {i : ℕ}

def good (i : ℕ) : Prop := i%4 = 0 ∨ i%4 = 3
instance decGood (i : ℕ) : Decidable (good i) := by unfold good;infer_instance

def palette (C : Ring G) : Finset V := ((range C.n).filter good).image C.vertex

lemma palette_mem (hi : i < C.n) (hp : good i) : C.vertex i ∈ C.palette :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi,hp⟩)

lemma palette_sub (C : Ring G) : C.palette ⊆ C.verts :=
  (image_mono C.vertex) (filter_subset _ _)

lemma palette_card (hl : C.n%4 = 2) : C.palette.card ≤ 2*(C.n/4)+1 := by
  apply le_trans card_image_le
  have he : ((range C.n).filter good).card = ∑ i ∈ range C.n,
      (if i%4 = 0 ∨ i%4 = 3 then 1 else 0 : ℕ) := by
    rw [sum_boole]
    rfl
  rw [he]
  conv_lhs => rw [show C.n = 4*(C.n/4)+2 by omega]
  rw [sum_mod4 (fun i => if i = 0 ∨ i = 3 then 1 else 0)]
  simp
  omega

lemma palette_off (hl : C.n%4 = 2) (hi : i < C.n) (hne : i ≠ 0) :
    Sees G C.palette (C.vertex i) := by
  have hx : good (left C.n i) ∨ good (right C.n i) := by
    unfold good left right
    split_ifs <;> omega
  rcases hx with hp | hp
  · exact ⟨_,palette_mem (left_lt hi) hp,C.prev hi⟩
  · exact ⟨_,palette_mem (right_lt hi) hp,C.edge _ hi⟩

lemma expand (ht : C.terminal U) (hl : C.n%4 = 2) (hD : AllSeen G (C.prune U) D) :
    ∃ A, AllSeen G U A ∧ A.card ≤ D.card + 2*(C.n/4) := by
  refine ⟨D ∪ C.palette,⟨union_subset (Subset.trans hD.1 (prune_sub ht.1))
    (Subset.trans C.palette_sub ht.1),?_⟩,?_⟩
  · intro x hx
    by_cases hp : x ∈ C.prune U
    · exact sees_mono (hD.2 x hp) subset_union_left
    have hc : x ∈ C.verts := by
      by_contra hn
      exact hp (C.kept (mem_sdiff.mpr ⟨hx,hn⟩))
    obtain ⟨i,hi,rfl⟩ := C.from_mem hc
    exact sees_mono (palette_off hl hi (fun he => hp (he.symm ▸ C.retained U))) subset_union_right
  · obtain ⟨x,hx,ha⟩ := hD.2 _ (C.leaf U)
    have hr := leaf_only ht (hD.1 hx) ha
    have hpos : 0 < (D ∩ C.palette).card :=
      card_pos.mpr ⟨C.vertex 0,mem_inter.mpr ⟨hr ▸ hx,palette_mem C.zero_lt (by decide)⟩⟩
    have hcount := card_union_add_card_inter D C.palette
    have hsize := palette_card hl
    omega

lemma strict_prune [DecidableRel G.Adj] (hG : SeparatedCycles G)
    (ht : C.terminal U) (hl : C.n%4 = 2) :
    Strict G U ↔ Strict G (C.prune U) := by
  have hb := budget_prune hG ht
  constructor
  · intro h D hD
    obtain ⟨A,hA,hc⟩ := expand ht hl hD
    have := h A hA
    omega
  · intro h D hD
    obtain ⟨A,hA,hc⟩ := compress hG ht hl hD
    have := h A hA
    omega

end Equality.Ring
