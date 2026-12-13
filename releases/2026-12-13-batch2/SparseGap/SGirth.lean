module
public import SRing
public import SPort

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {V : Type} [Fintype V] {J : SimpleGraph V} [DecidableRel J.Adj]

lemma no_tip {U : Finset (Full J)} (hd : thick (complete J) U)
    (x : Fringe J) : Sum.inr x ∉ U := by
  intro hx
  obtain ⟨y,_,z,_,e,f,h⟩ := hd _ hx
  have hh (v : Full J) (he : (complete J).Adj (.inr x) v) : v = .inl x.1 := by
    cases v with
    | inl v => exact congrArg Sum.inl (Eq.symm he)
    | inr w => exact False.elim he
  exact h ((hh _ e).trans (hh _ f).symm)

lemma strip {U : Finset (Full J)} (hd : thick (complete J) U)
    (hn : U.Nonempty) : ∃ S, thick J S ∧ S.Nonempty ∧ S.card ≤ U.card := by
  classical
  let S := univ.filter fun x : V => Sum.inl x ∈ U
  have toCore {x : Full J} (hx : x ∈ U) : ∃ v ∈ S, x = .inl v := by
    cases x with
    | inl v => exact ⟨v,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    | inr w => exact (no_tip hd w hx).elim
  refine ⟨S,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,e,f,h⟩ := hd _ (mem_filter.mp hx).2
    obtain ⟨y,hy',rfl⟩ := toCore hy
    obtain ⟨z,hz',rfl⟩ := toCore hz
    exact ⟨y,hy',z,hz',e,f,fun a => h (congrArg Sum.inl a)⟩
  · obtain ⟨w,hw⟩ := hn
    obtain ⟨v,hv,_⟩ := toCore hw
    exact ⟨v,hv⟩
  · exact card_le_card_of_injOn Sum.inl (fun _ h => (mem_filter.mp h).2)
      (Sum.inl_injective.injOn)

lemma high_girth {U : Finset (Full B.core)} (hd : thick B.out U)
    (hn : U.Nonempty) : 6*B.R-2 ≤ U.card := by
  obtain ⟨S,hs,hu,hc⟩ := strip hd hn
  by_cases hr : ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j
  · have := any_ring hs hr
    unfold H at this
    omega
  · exact (no_ring hs hu hr).trans hc

end SG
