module
public import WDomain
public import HRead

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


lemma tri_card (v : IJ n) (c : Cell) : (tri v c).card = 2 := by
  rcases c with (b|⟨⟩)
  · cases b <;> simp [tri,base,mid,top]
  · simp [tri,mid,top]

lemma entry_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j : Row n) :
    (entry G j).card = 2 := by
  rcases j with ⟨⟨x,y⟩,(⟨_,c⟩|⟨a,b⟩)⟩
  · exact tri_card _ _
  have h₁ : (Sum.inl x : PointSet n) ≠ base (x,y) := by simp [base]
  have h₂ : (Sum.inl y : PointSet n) ≠ base (x,y) := by simp [base]
  by_cases h : x ≠ y ∧ ¬G.Adj x y
  · cases a <;> cases b <;> simp [entry,h,tri_card]
  · cases a <;> cases b <;> simp [entry,h,h₁,h₂,tri_card]

lemma exists_code (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ P, encodes G P := by
  let pt := Fintype.equivFin (PointSet n)
  let ix := Fintype.equivFin (Row n)
  let P : Input := {
    n := Fintype.card (PointSet n)
    m := Fintype.card (Row n)
    line := fun j => (entry G (ix.symm j)).image pt
    proper := fun j => by rw [card_image_of_injective _ pt.injective,entry_card] }
  refine ⟨P,pt,ix,fun j => ?_⟩
  change (entry G (ix.symm (ix j))).image pt = _
  rw [Equiv.symm_apply_apply]

variable {P : Input}

lemma code_n (h : encodes G P) : P.n = n+n*n*3 := by
  obtain ⟨pt,_,_⟩ := h
  have hh := Fintype.card_congr pt
  simp [PointSet,IJ,Cell] at hh
  exact hh.symm

lemma code_m (h : encodes G P) : P.m = n*n*((n-1)*3+4) := by
  obtain ⟨_,ix,_⟩ := h
  have hh := Fintype.card_congr ix
  simp [Row,IJ,Subrow,Cell] at hh
  exact hh.symm

lemma proper (h : encodes G P) (j : Fin P.m) : (P.line j).card = 2 := by
  obtain ⟨pt,ix,e⟩ := h
  obtain ⟨w,rfl⟩ := ix.surjective j
  rw [e,card_image_of_injective _ pt.injective,entry_card]

def cover (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (PointSet n)) : Prop :=
  ∀ j, ∃ v ∈ entry G j, v ∈ T

lemma cover_iff (pt : PointSet n ≃ Fin P.n) (ix : Row n ≃ Fin P.m)
    (e : ∀ j, P.line (ix j) = (entry G j).image pt)
    (T : Finset (PointSet n)) : hits P (T.image pt) ↔ cover G T := by
  constructor
  · intro h j
    obtain ⟨w,hw,ht⟩ := h (ix j)
    rw [e] at hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨u,hu,he⟩ := mem_image.mp ht
    exact ⟨v,hv,pt.injective he ▸ hu⟩
  · intro h j
    obtain ⟨i,rfl⟩ := ix.surjective j
    obtain ⟨v,hv,hw⟩ := h i
    rw [e]
    exact ⟨_,mem_image_of_mem pt hv,mem_image_of_mem pt hw⟩

end WG
