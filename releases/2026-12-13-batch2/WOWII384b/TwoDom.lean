module
public import Distinct
@[expose] public section

/-! The sensor closed neighborhoods and the last core vertex's closed
neighborhood partition the vertices. The equality case of hitting every
cell once would force the wrong set. -/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum.Layout

variable (L : Layout)

def owner : L.V → Option L.I
  | .inl i => some i
  | .inr (.inl x) => some x.1.1
  | .inr (.inr _) => none

def witness : Option L.I → L.V
  | none => L.core L.last
  | some i => L.sensor i

lemma owner_witness (j : Option L.I) : L.owner (L.witness j) = j := by cases j <;> rfl

lemma same_cell (j : Option L.I) (z : L.V) (h : L.G.Adj (L.witness j) z) : L.owner z = j := by
  rcases j with _ | i
  · rcases z with k | y | c
    · exact (L.adj_core_sensor _ _ h).elim
    · exact (not_le_of_gt (L.rank_bound y) ((L.adj_core_sat _ _).mp h)).elim
    · rfl
  · rcases z with k | y | c
    · exact (L.adj_sensor_sensor _ _ h).elim
    · exact congrArg some ((L.adj_sensor_sat _ _).mp h)
    · exact (L.adj_sensor_core _ _ h).elim

lemma γ_lower (D : Finset L.V) (hD : L.G.IsKDominating 2 D) :
    Fintype.card L.I + 2 ≤ D.card := by
  have hcover : D.image L.owner = univ := by
    apply eq_univ_of_forall
    intro j
    by_cases hj : L.witness j ∈ D
    · exact mem_image.mpr ⟨_,hj,L.owner_witness j⟩
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hD _ hj))
    obtain ⟨hv,hav⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨v,hv,L.same_cell _ v hav⟩
  by_contra! hlt
  have he : (D.image L.owner).card = D.card := by
    have hc : (D.image L.owner).card ≤ D.card := card_image_le
    rw [hcover,card_univ,Fintype.card_option] at hc ⊢
    omega
  have hinj := card_image_iff.mp he
  have hall (j : Option L.I) : L.witness j ∈ D := by
    by_contra hn
    obtain ⟨v,hv,u,hu,hne⟩ := one_lt_card.mp (hD _ hn)
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact hne (hinj hv hu ((L.same_cell j _ hv').trans (L.same_cell j _ hu').symm))
  have honly (v : L.V) (hv : v ∈ D) : v = L.witness (L.owner v) :=
    hinj hv (hall _) (L.owner_witness _).symm
  let first : L.Core := ⟨0,Nat.succ_pos _⟩
  have hf : L.core first ∉ D := by
    intro hh
    have heq : L.core first = L.core L.last := honly _ hh
    have hz : 0 = L.M := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj heq))
    have := L.mass_lower
    omega
  have hx (v : L.V) (hv : v ∈ D.filter (L.G.Adj (L.core first))) : v = L.core L.last := by
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have h := honly v hv
    rcases ho : L.owner v with _ | i
    · rw [ho] at h
      exact h
    · rw [ho] at h
      rw [h] at hv'
      exact (L.adj_core_sensor _ _ hv').elim
  obtain ⟨v,hv,u,hu,hne⟩ := one_lt_card.mp (hD _ hf)
  exact hne ((hx v hv).trans (hx u hu).symm)

lemma γ_upper : L.G.kDominationNumber 2 ≤ Fintype.card L.I + 2 := by
  let c₀ : L.Core := ⟨0,Nat.succ_pos _⟩
  let c₁ : L.Core := ⟨1, by have := L.mass_lower; omega⟩
  let D := insert (L.core c₀) (insert (L.core c₁) (univ.image L.sensor))
  have h₀ : L.core c₀ ∈ D := mem_insert_self _ _
  have h₁ : L.core c₁ ∈ D := mem_insert_of_mem (mem_insert_self _ _)
  have hs (i : L.I) : L.sensor i ∈ D :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem L.sensor (mem_univ i)))
  have hd : L.G.IsKDominating 2 D := by
    intro z hz
    rcases z with i | x | j
    · exact (hz (hs i)).elim
    · apply one_lt_card.mpr
      refine ⟨_,mem_filter.mpr ⟨h₀,?_⟩,_,mem_filter.mpr ⟨hs x.1.1,?_⟩,?_⟩
      · exact (L.adj_sat_core _ _).mpr (Nat.zero_le _)
      · exact (L.adj_sat_sensor _ _).mpr rfl
      · simp [core,sensor]
    · have h₀' : j ≠ c₀ := fun he => hz (he.symm ▸ h₀)
      have h₁' : j ≠ c₁ := fun he => hz (he.symm ▸ h₁)
      apply one_lt_card.mpr
      exact ⟨_,mem_filter.mpr ⟨h₀,(L.adj_core_core _ _).mpr h₀'⟩,
        _,mem_filter.mpr ⟨h₁,(L.adj_core_core _ _).mpr h₁'⟩,
        (L.adj_core_core c₀ c₁).mpr (by intro h; have : (0:ℕ)=1 := congrArg Fin.val h; omega)
          |>.ne⟩
  have hub : L.G.kDominationNumber 2 ≤ D.card := Nat.sInf_le ⟨_,hd,rfl⟩
  apply hub.trans
  have h₂ := card_insert_le (L.core c₀) (insert (L.core c₁) (univ.image L.sensor))
  have h₃ := card_insert_le (L.core c₁) (univ.image L.sensor)
  have h₄ : (univ.image L.sensor).card ≤ Fintype.card L.I := card_image_le.trans_eq card_univ
  unfold D
  omega

theorem γ_eq : L.G.kDominationNumber 2 = Fintype.card L.I + 2 := by
  apply le_antisymm L.γ_upper
  have hn : {n | ∃ D : Finset L.V, L.G.IsKDominating 2 D ∧ D.card = n}.Nonempty := by
    exact ⟨_,univ,fun v hv => (hv (mem_univ v)).elim,rfl⟩
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem hn
  exact (L.γ_lower D hD).trans_eq he

end TriangleSpectrum.Layout
