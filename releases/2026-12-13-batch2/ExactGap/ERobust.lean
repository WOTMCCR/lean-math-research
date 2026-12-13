module
public import ETile

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

def Robust (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : Prop :=
  ∀ J : Finset V, Disjoint S J → edgesBetween G S J ≤ 3 →
    ∃ U ⊆ S, U.card = size G k S ∧
      (∀ v ∈ U, inside G U v + inside G J v + 2 ≤ k v) ∧
        edgesBetween G U J ≤ edgesBetween G S J - 2

structure Rigid (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : Prop where
  eq : val G k S = 4
  labels : ∀ x ∈ S, k x ≤ 1 ∨ k x = 3
  tiling : Tiling G k S
  robust : Robust G k S

def SI (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (n : ℕ) : Prop :=
  ∀ T : Finset V, T.card < n → Valid G k T → Tight G T 1 → 3 ≤ val G k T → Rigid G k T

omit [DecidableEq V] in
lemma monotone_edges (G : SimpleGraph V) [DecidableRel G.Adj] (hs : A ⊆ B) (J : Finset V) :
    edgesBetween G A J ≤ edgesBetween G B J :=
  sum_le_sum_of_subset hs

omit [DecidableEq V] in
lemma no_neighbor (hz : edgesBetween G A B = 0) (hx : x ∈ A) :
    inside G B x = 0 := Nat.eq_zero_of_le_zero ((edge_at hx).trans hz.le)

lemma small_rigid (hs : S.card ≤ 1) (hh : 3 ≤ val G k S) : Rigid G k S := by
  by_cases h0 : S = ∅
  · subst S;unfold val at hh; rw [phi_empty] at hh;omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp
    (show S.card = 1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0);omega)
  have hh' : val G k {x} = wt (k x) - 18*size G k {x} := by
    simp [val,phi,arcs,bill,inside_self]
  have hk : k x ≤ 1 := by
    by_contra! hn
    have hf : Fits G k {x} := by
      intro y hy
      rw [mem_singleton.mp hy,inside_self]
      omega
    have h := hf.le_size (Subset.refl _)
    rw [card_singleton] at h
    have := bound_wt (k x)
    omega
  have hw : wt (k x) = 4 := ite_eq_left hk
  refine ⟨by omega,fun y hy => Or.inl ((mem_singleton.mp hy).symm ▸ hk),bead G hk,?_⟩
  intro J _ _
  exact ⟨∅,empty_subset _,by rw [card_empty];omega,by simp,by simp [edgesBetween]⟩

lemma robust_join (ha : Robust G k A) (hb : Robust G k B)
    (hd : Disjoint A B) (hc : edgesBetween G A B = 1)
    (he : size G k S = size G k A + size G k B) (hu : A ∪ B = S) (hj : Disjoint S J)
    (hl : edgesBetween G A J ≤ 1) (ht : edgesBetween G S J ≤ 3) :
    ∃ U ⊆ S, U.card = size G k S ∧
      (∀ v ∈ U, inside G U v + inside G J v + 2 ≤ k v) ∧
        edgesBetween G U J ≤ edgesBetween G S J - 2 := by
  subst S
  have ⟨hja,hjb⟩ := disjoint_union_left.mp hj
  rw [edges_union _ hd] at ht
  obtain ⟨U,hU,cU,fU,eU⟩ := ha (B ∪ J) (disjoint_union_right.mpr ⟨hd,hja⟩)
    (by rw [edges_union_right _ hjb,hc];omega)
  obtain ⟨W,hW,cW,fW,eW⟩ := hb J hjb (by omega)
  rw [edges_union_right _ hjb,edges_union_right _ hjb,hc] at eU
  have hzero : edgesBetween G U W = 0 := by
    rw [edges_comm]
    have := monotone_edges G hW U
    rw [edges_comm G B U] at this
    omega
  have hd' := Disjoint.mono hU hW hd
  refine ⟨U ∪ W,union_subset_union hU hW,by rw [card_union_of_disjoint hd',he,cU,cW],?_,?_⟩
  · intro v hv
    rw [inside_union _ hd']
    rcases mem_union.mp hv with hv|hv
    · have := fU v hv
      rw [inside_union _ hjb] at this
      have := inside_mono (G:=G) hW v
      omega
    · have := fW v hv
      rw [edges_comm] at hzero
      rw [no_neighbor hzero hv];omega
  · rw [edges_union _ hd',edges_union _ hd]
    omega

end Gap.Order.Three
