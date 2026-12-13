module
public import HDomain
public import HHit

@[expose] public section
namespace HG.Mask
open Finset SimpleGraph

variable {n : ℕ} {L : Labels n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


lemma labels (n : ℕ) : Nonempty (Labels n) :=
  ⟨⟨Fintype.equivFinOfCardEq (by simp [Raw]),Fintype.equivFinOfCardEq (by simp [Slot])⟩⟩

lemma exactly_two (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (j : Fin (encode L G).m) : ((encode L G).line j).card = 2 := by
  change ((pair G (L.ix.symm j)).image L.pt).card = 2
  rw [card_image_of_injective _ L.pt.injective]
  rcases L.ix.symm j with b|⟨⟨x,y⟩,b⟩
  · simp [pair,anchor,partner]
  · by_cases h : x ≠ y ∧ ¬G.Adj x y
    · cases b
      · simp [pair,h,anchor]
      · simp [pair,h]
    · cases b <;> simp [pair,h,anchor]

lemma attain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ S, clique G S ∧ S.card = width G := by
  have h : (univ.powerset.filter (clique G)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [clique]⟩⟩
  obtain ⟨S,hS,hs⟩ := exists_mem_eq_sup _ h Finset.card
  exact ⟨S,(mem_filter.mp hS).2,hs.symm⟩

lemma greatest {S : Finset (Fin n)} (h : clique G S) : S.card ≤ width G :=
  Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩)

def cover (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Raw n)) : Prop :=
  ∀ j, ∃ v ∈ pair G j, v ∈ T

lemma read_cover (T : Finset (Raw n)) :
    hits (encode L G) (T.image L.pt) ↔ cover G T := by
  constructor
  · intro h j
    obtain ⟨w,hw,ht⟩ := h (L.ix j)
    change w ∈ (pair G (L.ix.symm (L.ix j))).image L.pt at hw
    rw [Equiv.symm_apply_apply] at hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨z,hz,e⟩ := mem_image.mp ht
    exact ⟨v,hv,L.pt.injective e ▸ hz⟩
  · intro h j
    obtain ⟨v,hv,ht⟩ := h (L.ix.symm j)
    exact ⟨L.pt v,mem_image.mpr ⟨v,hv,rfl⟩,mem_image.mpr ⟨v,ht,rfl⟩⟩

lemma covered (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ T, cover G T ∧ T.card = tau (encode L G) := by
  obtain ⟨S,hS,hs⟩ := optimum (encode L G)
  let T : Finset (Raw n) := S.image L.pt.symm
  have ht : T.image L.pt = S := by
    unfold T
    rw [image_image]
    simp
  refine ⟨T,(read_cover (L:=L) _).mp ?_,?_⟩
  · rwa [ht]
  · unfold T
    rw [card_image_of_injective _ L.pt.symm.injective,hs]

end HG.Mask
