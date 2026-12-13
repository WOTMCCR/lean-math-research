module
public import OStar

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {F : Finset V}

lemma Star.rebuild (st : Star G k S A T R) (hf : F ⊆ R) (hc : F.card = 2)
    (h₀ : arcs G A = 0)
    (h₁ : edgesBetween G A F = edgesBetween G A R)
    (h₂ : ∀ v ∈ F, k v = 4 ∧ inside G A v = 3)
    (h₃ : ∀ v ∈ F, inside G R v = 0) :
    4 + size G (reduced G k A) R ≤ size G k S := by
  obtain ⟨U,hu,hp,hsize⟩ := optimal G (reduced G k A) R
  have hr : R ⊆ S := by rw [st.rest];exact sdiff_subset
  have hd : Disjoint A R := by
    rw [st.rest];exact Disjoint.mono_left st.part disjoint_sdiff_self_right
  have hU : U ⊆ R \ F := by
    intro v hv
    refine mem_sdiff.mpr ⟨hu hv,?_⟩
    intro hm
    have he := hp v hv
    rw [reduced,(h₂ v hm).1,(h₂ v hm).2] at he
    omega
  have hout : edgesBetween G A (R \ F) = 0 := by
    have he := edges_union_right G (show Disjoint F (R \ F) from disjoint_sdiff_self_right) A
    rw [union_sdiff_of_subset hf,h₁] at he
    omega
  have hfit : Fits G k U := by
    intro v hv
    exact (hp v hv).trans (Nat.sub_le _ _)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by rw [st.card];decide)
  let B := A.erase v
  have hB : B ⊆ A := erase_subset _ _
  have hcard : B.card = 2 := by unfold B;rw [card_erase_of_mem hv,st.card]
  have hba : Disjoint B R := Disjoint.mono_left hB hd
  have hbf : Disjoint B F := Disjoint.mono_right hf hba
  have hfu : Disjoint F U := Disjoint.mono_right hU disjoint_sdiff_self_right
  have hj : Disjoint (B ∪ F) U :=
    disjoint_union_left.mpr ⟨Disjoint.mono_right hu hba,hfu⟩
  have hcross : ∀ x ∈ B ∪ F, ∀ y ∈ U, ¬G.Adj x y := by
    intro x hx y hy
    rcases mem_union.mp hx with hx|hx
    · exact no_cut hout x (hB hx) y (hU hy)
    · exact inside_zero (h₃ x hx) (hu hy)
  have hnew : Fits G k (B ∪ F) := by
    intro x hx
    rw [inside_union G hbf]
    rcases mem_union.mp hx with hx|hx
    · have hzero : inside G B x = 0 := by
        have hh : inside G A x ≤ arcs G A := edge_at (G:=G) (B:=A) (hB hx)
        have := inside_mono (G:=G) hB x
        omega
      have := inside_le_card G F x
      rw [st.degA x (hB hx)]
      omega
    · have := inside_mono (G:=G) hf x
      have := h₃ x hx
      have := inside_le_card G B x
      rw [(h₂ x hx).1]
      omega
  have hs : B ∪ F ⊆ S := union_subset (hB.trans (st.part.trans st.sub)) (hf.trans hr)
  have hh := union_free hs (hu.trans hr) hj hnew hfit hcross
  rw [card_union_of_disjoint hbf,hcard,hc,hsize] at hh
  exact hh

lemma Star.cost (st : Star G k S A T R) :
    val 4 G k S ≤ val 4 G (reduced G k A) R + 208 -
      5*(12 + (edgesBetween G A R:ℤ)) + 14*edgesBetween G A R +
      10*(fringe G k A R).card -
      72*((size G k S:ℤ)-size G (reduced G k A) R) := by
  have hd : Range 4 := ⟨by decide,by decide⟩
  have hh := loss_total hd G k A R
  have he := phi_split G k (wt 4) (price 4) (pay 4) st.sub
  rw [← st.rest,st.payT,st.tot,st.outer] at he
  unfold rate price at hh
  unfold price pay at he
  unfold val price pay
  rw [he]
  unfold phi
  omega

end Gap.Order.Mid
