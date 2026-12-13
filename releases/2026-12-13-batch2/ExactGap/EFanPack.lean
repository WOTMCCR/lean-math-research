module
public import EFanStats

@[expose] public section
namespace Gap.Fan
open Finset SimpleGraph
variable {c t : ℕ}

open Gap.Order

def up (c t : ℕ) (x : Chain.V c) : V c t := ⟨x.val,by have := x.isLt;omega⟩

lemma inj (c t : ℕ) : Function.Injective (up c t) := by
  intro x y h
  exact Fin.ext (congrArg (fun w : V c t => w.val) h)

lemma inside_pull (P : Finset (Chain.V c)) {U : Finset (V c t)}
    (hp : ∀ v ∈ P, up c t v ∈ U) (v : Chain.V c) :
    inside (Chain.graph c) P v ≤ inside (graph c t) U (up c t v) := by
  unfold inside
  rw [← card_image_of_injective _ (inj c t)]
  apply card_le_card
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hp _ hx,(same v.isLt x.isLt).mpr hv⟩

variable {U : Finset (V c t)}

lemma old_omissions (hf : Fits (graph c t) (fun x => (graph c t).degree x) U) :
    (U.filter (fun x => x.val ≠ 0 ∧ x.val < 6*c+2)).card ≤ 2*c := by
  let P := univ.filter (fun v : Chain.V c => v.val ≠ 0 ∧ up c t v ∈ U)
  have hu (v : Chain.V c) (hv : v ∈ P) : up c t v ∈ U := (mem_filter.mp hv).2.2
  have hs : U.filter (fun x => x.val ≠ 0 ∧ x.val < 6*c+2) ⊆ P.image (up c t) := by
    intro x hx
    obtain ⟨hx,h₀,h₁⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨⟨x.val,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₀,hx⟩,rfl⟩
  have hb := card_le_card hs
  rw [card_image_of_injective _ (inj c t)] at hb
  have hp : Fits (Chain.graph c) (fun v => (Chain.graph c).degree v) P := by
    intro v hv
    have hi := inside_pull P hu v
    have hd := hf _ (hu v hv)
    have hz : v.val ≠ 0 := (mem_filter.mp hv).2.1
    have hh : (graph c t).degree (up c t v) = (Chain.graph c).degree v := by
      rw [degree,Chain.degree]
      change level c t v.val = _
      rw [level,ite_eq_right hz,ite_eq_left v.isLt]
    apply (Nat.add_le_add_right hi 2).trans
    exact hd.trans_eq hh
  have h := hp.le_size (subset_univ _)
  have hh := omit_max (Chain.graph c) univ
  rw [Fintype.card_fin] at hh
  have := Chain.lower c
  omega

lemma tip_omissions (hf : Fits (graph c t) (fun x => (graph c t).degree x) U) :
    (U.filter (fun x => ¬(x.val ≠ 0 ∧ x.val < 6*c+2))).card ≤ 1 := by
  let G := graph c t
  let L := U.filter (fun x => ¬(x.val ≠ 0 ∧ x.val < 6*c+2))
  have he (x : V c t) (hx : x ∈ L) : x.val = 0 ∨ x.val = 6*c+2 := by
    obtain ⟨hu,hh⟩ := mem_filter.mp hx
    have hm : 2 ≤ G.degree x := (Nat.le_add_left _ _).trans (hf x hu)
    unfold G at hm
    rw [degree,level] at hm
    split_ifs at hm <;> omega
  have ha (x : V c t) (hx : x ∈ L) (y : V c t) (hy : y ∈ L)
      (hz : x.val = 0) (hc : y.val = 6*c+2) : False := by
    have h : G.Adj x y := by
      change y.val ∈ row c t x.val
      rw [hz,hc,at_zero]
      simp
    have hi := inside_pos_iff.mpr (show ∃ v ∈ U, G.Adj x v from ⟨y,(mem_filter.mp hy).1,h⟩)
    have hh : inside G U x + 2 ≤ G.degree x := hf _ (mem_filter.mp hx).1
    have hm : G.degree x = 2 := by unfold G;rw [degree,hz,level,ite_eq_left rfl]
    omega
  change L.card ≤ 1
  apply le_of_not_gt
  intro h
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h
  have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have := he x hx
  have := he y hy
  by_cases h₀ : x.val = 0
  · exact ha _ hx _ hy h₀ (by omega)
  · exact ha _ hy _ hx (by omega) (by omega)

lemma lower (c t : ℕ) : 4*c+4+t ≤ (graph c t).kDominationNumber 2 := by
  obtain ⟨U,hf,hc⟩ := Order.Three.pack_exists (graph c t)
  rw [Fintype.card_fin] at hc
  have := old_omissions hf
  have := tip_omissions hf
  have hh := card_filter_add_card_filter_not (s:=U) (fun x => x.val ≠ 0 ∧ x.val < 6*c+2)
  omega

lemma build (r t : ℕ) :
    (graph (3*r) t).Connected ∧
    (graph (3*r) t).kDominationNumber 2 = (graph (3*r) t).annihilationNumber+1+r := by
  have ha := Order.Three.ann_generic (connected (3*r) t) (by rw [Fintype.card_fin];omega)
  rw [total,loose,twos] at ha
  have hd := lower (3*r) t
  have he := Gap.upper (connected (3*r) t) (by rw [Fintype.card_fin];omega)
  rw [total,Fintype.card_fin] at he
  exact ⟨connected _ _,by omega⟩

lemma padding (n r : ℕ) (hn : 18*r+5 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card+1 = n+3*r ∧
      G.kDominationNumber 2 = G.annihilationNumber+1+r := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = 6*(3*r)+5+t by omega]
  exact ⟨graph (3*r) t,inferInstance,(build r t).1,by rw [total];omega,(build r t).2⟩

end Gap.Fan
