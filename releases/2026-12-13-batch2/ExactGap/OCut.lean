module
public import OPack

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def Stable (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) : Prop :=
  ∀ X Y, Disjoint X Y → X ∪ Y = S → arcs G A + arcs G B ≤ arcs G X + arcs G Y

lemma stable_exists (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ Stable G S A B := by
  obtain ⟨A,ha,hmin⟩ := exists_min_image S.powerset (fun X => arcs G X + arcs G (S \ X))
    ⟨∅,mem_powerset.mpr (empty_subset S)⟩
  have hs := mem_powerset.mp ha
  refine ⟨A,S \ A,disjoint_sdiff_self_right,union_sdiff_of_subset hs,?_⟩
  intro X Y hd he
  have hx : X ⊆ S := he ▸ subset_union_left
  have hy : S \ X = Y := by
    rw [← he,union_sdiff_cancel_left hd]
  simpa only [hy] using hmin X (mem_powerset.mpr hx)

lemma Stable.swap (hm : Stable G S A B) : Stable G S B A := by
  intro X Y hd he
  rw [Nat.add_comm]
  exact hm X Y hd he

lemma Stable.side (hm : Stable G S A B) (hd : Disjoint A B) (hu : A ∪ B = S) (v : V) (hv : v ∈ A) :
    2 * inside G A v ≤ inside G S v := by
  have hn : v ∉ B := Finset.disjoint_left.mp hd hv
  have hd' : Disjoint (A.erase v) (insert v B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hx
    exact (mem_insert.mp hx').elim h₁ (Finset.disjoint_left.mp hd h₂)
  have hu' : A.erase v ∪ insert v B = S := by
    rw [union_insert,← insert_union,insert_erase hv,hu]
  have h := hm _ _ hd' hu'
  rw [arcs_erase G hv,arcs_insert G hn] at h
  rw [← hu,inside_union G hd]
  omega

lemma half (h : Valid G k S) (hh : ∀ x ∈ S, 3 ≤ k x) : S.card ≤ 2 * size G k S := by
  obtain ⟨A,B,hd,he,hm⟩ := stable_exists G S
  have aux (X Y : Finset V) (h₁ : Disjoint X Y) (h₂ : X ∪ Y = S) (h₃ : Stable G S X Y) :
      X.card ≤ size G k S := by
    have hs : X ⊆ S := h₂ ▸ subset_union_left
    apply Fits.le_size _ hs
    intro x hx
    have := h₃.side h₁ h₂ x hx
    have := h x (hs hx)
    have := hh x (hs hx)
    omega
  have hA := aux A B hd he hm
  have hB := aux B A hd.symm ((union_comm B A).trans he) hm.swap
  rw [← he,card_union_of_disjoint hd]
  rw [he]
  omega

end Gap.Order
