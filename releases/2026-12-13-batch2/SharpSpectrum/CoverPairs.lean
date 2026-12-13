module
public import CoverBasics
@[expose] public section

namespace Mixed
open Finset

variable {V : Type*} [DecidableEq V]

lemma incident_structure {F : Finset (Finset V)} {x y : V} {T : Finset V}
    (h : x ≠ y) (hp : ({x,y} : Finset V) ∈ F)
    (hc : price (incidence F x) ≤ 3) (ht : T ∈ F) (hx : x ∈ T) (hy : y ∉ T) :
    T.card ≠ 2 ∧ ∀ e ∈ F, x ∈ e → e = {x,y} ∨ e = T := by
  let P : Finset V := {x,y}
  have hPx : x ∈ P := by simp [P]
  have hPy : y ∈ P := by simp [P]
  have hPT : P ≠ T := by intro he; exact hy (he ▸ hPy)
  have hin : P ∈ incidence F x := mem_filter.mpr ⟨hp,hPx⟩
  have hti : T ∈ (incidence F x).erase P :=
    mem_erase.mpr ⟨hPT.symm,mem_filter.mpr ⟨ht,hx⟩⟩
  have hpr : price (incidence F x) =
      charge P + (charge T + price (((incidence F x).erase P).erase T)) := by
    rw [← price_insert (notMem_erase _ _),insert_erase hti,
        ← price_insert (notMem_erase _ _),insert_erase hin]
  have hpc : charge P = 2 := by simp [charge,P,h]
  have hcT : charge T ≥ 1 := by unfold charge; split <;> omega
  have hz : ((incidence F x).erase P).erase T = ∅ :=
    card_eq_zero.mp (by have := card_le_price (((incidence F x).erase P).erase T); omega)
  refine ⟨?_,?_⟩
  · intro he
    have hq : charge T = 2 := by simp [charge,he]
    omega
  · intro e he hxe
    by_cases hem : e = P
    · exact Or.inl hem
    right
    by_contra het
    have hw : e ∈ ((incidence F x).erase P).erase T :=
      mem_erase.mpr ⟨het,mem_erase.mpr ⟨hem,mem_filter.mpr ⟨he,hxe⟩⟩⟩
    rw [hz] at hw
    exact notMem_empty _ hw

lemma pair_step {X : Finset V} {F : Finset (Finset V)}
    (hf : Valid X F) (ih : InductiveBound X) (hc : ∀ z ∈ X, price (incidence F z) ≤ 3)
    {x y : V} (hne : x ≠ y) (hp : ({x,y} : Finset V) ∈ F) :
    Solves X F := by
  let P : Finset V := {x,y}
  let G := F.filter (fun e => x ∉ e ∧ y ∉ e)
  let Y := X \ P
  have hsub : P ⊆ X := (hf _ hp).1
  have hpX : x ∈ X := hsub (by simp [P])
  have hqX : y ∈ X := hsub (by simp [P])
  have hlt : Y ⊂ X := by
    apply (ssubset_iff_of_subset sdiff_subset).mpr
    exact ⟨x,hpX,by simp [P]⟩
  have hsz : Y.card + 2 = X.card := by
    dsimp [Y]
    have hcard : P.card = 2 := by simp [P,hne]
    have := card_le_card hsub
    rw [card_sdiff_of_subset hsub]
    omega
  have hv : Valid Y G := by
    intro e he
    obtain ⟨hef,hx,hy⟩ := mem_filter.mp he
    refine ⟨fun z hz => mem_sdiff.mpr ⟨(hf _ hef).1 hz,?_⟩,(hf _ hef).2⟩
    simp only [P,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hx hz
    · exact hy hz
  have hpg : P ∉ G := by simp [G,P]
  have hpc : charge P = 2 := by simp [charge,P,hne]
  have hgf : G ⊆ F := filter_subset _ _
  have hpf : insert P G ⊆ F := insert_subset hp hgf
  have hprice : price G + 2 ≤ price F := by
    have hm := price_mono hpf
    rw [price_insert hpg,hpc] at hm
    omega
  have easy (z : V) (hz : ∀ e ∈ F, e ∉ G → z ∈ e) : Solves X F := by
    obtain ⟨D,hd,hD⟩ := ih Y hlt G hv
    refine ⟨insert z D,?_,?_⟩
    · intro e he
      by_cases heG : e ∈ G
      · obtain ⟨w,hw,hw'⟩ := hd e heG
        exact ⟨w,mem_insert_of_mem hw,hw'⟩
      exact ⟨z,mem_insert_self _ _,hz e he heG⟩
    · have := card_insert_le z D
      omega
  by_cases hxe : ∀ e ∈ F, e ∉ G → x ∈ e
  · exact easy x hxe
  by_cases hye : ∀ e ∈ F, e ∉ G → y ∈ e
  · exact easy y hye
  push Not at hxe hye
  obtain ⟨T,ht,htg,hyt⟩ := hye
  obtain ⟨U,hu,hug,hxu⟩ := hxe
  have hxt : x ∈ T := by
    by_contra h
    exact htg (mem_filter.mpr ⟨ht,h,hyt⟩)
  have hyu : y ∈ U := by
    by_contra h
    exact hug (mem_filter.mpr ⟨hu,hxu,h⟩)
  obtain ⟨htc,hts⟩ := incident_structure hne hp (hc x hpX) ht hxt hyt
  have hpy : ({y,x} : Finset V) ∈ F := by rw [pair_comm]; exact hp
  obtain ⟨huc,hus⟩ := incident_structure hne.symm hpy (hc y hqX) hu hyu hxu
  rw [pair_comm y x] at hus
  let J := T.erase x ∪ U.erase y
  have hj : J ⊆ Y := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hzx,hzt⟩ := mem_erase.mp hz
      have hzy : z ≠ y := by rintro rfl; exact hyt hzt
      exact mem_sdiff.mpr ⟨(hf _ ht).1 hzt, by simp [P,hzx,hzy]⟩
    · obtain ⟨hzy,hzu⟩ := mem_erase.mp hz
      have hzx : z ≠ x := by rintro rfl; exact hxu hzu
      exact mem_sdiff.mpr ⟨(hf _ hu).1 hzu, by simp [P,hzx,hzy]⟩
  have hjc : 2 ≤ J.card := by
    have hm : (T.erase x).card ≤ J.card := card_le_card subset_union_left
    have := (hf _ ht).2
    rw [card_erase_of_mem hxt] at hm
    omega
  have hv' : Valid Y (insert J G) := by
    intro e he; rcases mem_insert.mp he with rfl|he
    · exact ⟨hj,hjc⟩
    · exact hv e he
  have hcost : price (insert J G) + 2 ≤ price F := by
    have hTP : T ≠ P := by intro h; apply hyt; rw [h]; simp [P]
    have hUP : U ≠ P := by intro h; apply hxu; rw [h]; simp [P]
    have hUT : U ≠ T := by intro h; apply hxu; rw [h]; exact hxt
    have ht' : T ∉ insert P G := by simp [hTP,htg]
    have hu' : U ∉ insert T (insert P G) := by simp [hUT,hUP,hug]
    have hm := price_mono (insert_subset hu (insert_subset ht hpf))
    rw [price_insert hu',price_insert ht',price_insert hpg,hpc] at hm
    have hw := price_insert_le G J
    have ht1 : charge T = 1 := by simp [charge,htc]
    have hu1 : charge U = 1 := by simp [charge,huc]
    have hj2 : charge J ≤ 2 := by unfold charge;split <;> omega
    omega
  obtain ⟨D,hd,hD⟩ := ih Y hlt _ hv'
  obtain ⟨w,hw,hwJ⟩ := hd J (mem_insert_self _ _)
  have lift (z : V) (hz : z ∈ P)
      (ct : ∃ v ∈ insert z D, v ∈ T) (cu : ∃ v ∈ insert z D, v ∈ U) : Solves X F := by
    refine ⟨insert z D,?_,?_⟩
    · intro e he
      by_cases hex : x ∈ e
      · rcases hts e he hex with rfl|rfl
        · exact ⟨z,mem_insert_self _ _,hz⟩
        · exact ct
      by_cases hey : y ∈ e
      · rcases hus e he hey with rfl|rfl
        · exact ⟨z,mem_insert_self _ _,hz⟩
        · exact cu
      obtain ⟨v,hv₁,hv₂⟩ := hd e (mem_insert_of_mem (mem_filter.mpr ⟨he,hex,hey⟩))
      exact ⟨v,mem_insert_of_mem hv₁,hv₂⟩
    · have := card_insert_le z D
      omega
  rcases mem_union.mp hwJ with ht'|hu'
  · exact lift y (by simp [P]) ⟨w,mem_insert_of_mem hw,(mem_erase.mp ht').2⟩
      ⟨y,mem_insert_self _ _,hyu⟩
  · exact lift x (by simp [P]) ⟨x,mem_insert_self _ _,hxt⟩
      ⟨w,mem_insert_of_mem hw,(mem_erase.mp hu').2⟩
end Mixed
