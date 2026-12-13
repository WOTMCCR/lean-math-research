import Strict402

/-! A second counting pass: each maximum-degree vertex must account for
almost one full unit of overlap, after normalization by the total domination number. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem pressure (T : Finset α) (ht : G.IsTotalDominating T) :
    Fintype.card α + ∑ x, surplus G T x + ((T \ small G T) \ maxLayer G).card ≤
      (T.card - (small G T).card) * G.maxDegree + 2 * (small G T).card := by
  have row (x : α) : 1 + surplus G T x = ∑ t ∈ T, if G.Adj x t then 1 else 0 := by
    obtain ⟨t,htu,hxt⟩ := ht x
    have pos : 0 < (T.filter (G.Adj x)).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨htu,hxt⟩⟩
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one,surplus,count]
    rw [Nat.add_comm,Nat.sub_add_cancel pos]
  have col (t : α) : ∑ x, (if G.Adj x t then (1:ℕ) else 0) = G.degree t := by
    have f : univ.filter (fun x => G.Adj x t) = G.neighborFinset t := by
      ext x
      simp [adj_comm]
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one,f,card_neighborFinset_eq_degree]
  have e : Fintype.card α + ∑ x, surplus G T x = ∑ t ∈ T, G.degree t := by
    have h := sum_congr (s₁:=univ) rfl (fun x _ => row x)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_one,sum_comm] at h
    exact h.trans (sum_congr rfl (fun t _ => col t))
  rw [e]
  let L := small G T
  let H := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have hg : ∑ t ∈ H, (G.degree t + if t ∉ maxLayer G then 1 else 0) ≤
      ∑ _ ∈ H, G.maxDegree := by
    apply sum_le_sum
    intro t _
    have h := G.degree_le_maxDegree t
    split
    · rename_i e
      have ne : G.degree t ≠ G.maxDegree := fun neq => e (mem_filter.mpr ⟨mem_univ _,neq⟩)
      omega
    · omega
  have he : H.filter (fun t => t ∉ maxLayer G) = H \ maxLayer G := by
    ext t
    simp
  have hl : ∑ t ∈ L, G.degree t = ∑ _ ∈ L, (2:ℕ) :=
    sum_congr rfl (fun _ h => (mem_filter.mp h).2)
  have hs : H.card = T.card - L.card := card_sdiff_of_subset sub
  rw [sum_add_distrib,← sum_filter,he,sum_const,smul_eq_mul,Nat.mul_one,sum_const,smul_eq_mul,hs] at hg
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at hl
  rw [← sum_sdiff sub, hl]
  change ∑ t ∈ H, G.degree t + 2*L.card + (H \ maxLayer G).card ≤ (T.card-L.card)*G.maxDegree + 2*L.card
  omega


theorem large_cost (T K : Finset α) (ht : G.IsTotalDominating T) (ht20 : 20 ≤ T.card)
    (hk : K ⊆ maxLayer G)
    (hc : ∀ x ∈ maxLayer G, T.card ≤ Cutoff402.count G T x + 16) :
    Fintype.card α + (T.card - (small G T).card) + K.card*(T.card-18) ≤
      (T.card - (small G T).card) * G.maxDegree + 2 * (small G T).card := by
  let R := T \ small G T
  let H := maxLayer G
  let U := (R ∩ H) \ K
  have d : Disjoint U K := by
    exact disjoint_left.mpr fun _ h hh => (mem_sdiff.mp h).2 hh
  have cu : U.card ≤ ∑ x ∈ U, surplus G T x := by
    have h : ∑ _ ∈ U, (1:ℕ) ≤ ∑ x ∈ U, surplus G T x := by
      apply sum_le_sum
      intro x hx
      have e := hc x (mem_inter.mp (mem_sdiff.mp hx).1).2
      unfold surplus
      omega
    simpa only [sum_const,smul_eq_mul,Nat.mul_one] using h
  have ck : K.card*(T.card-17) ≤ ∑ x ∈ K, surplus G T x := by
    have h : ∑ _ ∈ K, (T.card-17) ≤ ∑ x ∈ K, surplus G T x := by
      apply sum_le_sum
      intro x hx
      have e := hc x (hk hx)
      unfold surplus
      omega
    simpa only [sum_const,smul_eq_mul] using h
  have h : ∑ x ∈ U ∪ K, surplus G T x ≤ ∑ x, surplus G T x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union d] at h
  have cover : R ⊆ (R \ H) ∪ (U ∪ K) := by
    intro x hx
    by_cases e : x ∈ H
    · apply mem_union_right
      by_cases k : x ∈ K
      · exact mem_union_right _ k
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,e⟩,k⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  have cn := (card_le_card cover).trans (card_union_le _ _)
  have ctu := card_union_le U K
  have cr : R.card = T.card - (small G T).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have pk : K.card*(T.card-17)=K.card*(T.card-18)+K.card := by
    rw [←Nat.mul_succ,show (T.card-18).succ=T.card-17 by omega]
  have p := pressure G T ht
  change Fintype.card α + ∑ x, surplus G T x + (R \ H).card ≤ _ at p
  omega

theorem five_outside (T : Finset α) (ht : G.IsTotalDominating T) (ht20 : 20 ≤ T.card)
    (hc : ∀ x ∈ maxLayer G, x ∉ T → T.card ≤ Cutoff402.count G T x + 4)
    (h : 5 ≤ (maxLayer G \ T).card) :
    Fintype.card α + 4*(T.card - (small G T).card) ≤
      (T.card - (small G T).card) * G.maxDegree + 25 := by
  obtain ⟨K,hk,hcK⟩ := exists_subset_card_eq h
  have ck : ∑ _ ∈ K, (T.card-5) ≤ ∑ x ∈ K, surplus G T x := by
    apply sum_le_sum
    intro x hx
    have e := hc x (mem_sdiff.mp (hk hx)).1 (mem_sdiff.mp (hk hx)).2
    unfold surplus
    omega
  have hsum : ∑ x ∈ K, surplus G T x ≤ ∑ x, surplus G T x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_const,smul_eq_mul,hcK] at ck
  have p := resources G T ht
  have l : (small G T).card ≤ T.card := card_filter_le _ _
  omega

theorem elementary {n d r j : ℕ} (hn : 50000 ≤ n) (hd : j ≤ d)
    (h : n+j*r ≤ r*d+60) : Nat.sqrt (20*n)+j ≤ d+5*r := by
  have sq : 20*(r*(d-j)) ≤ (d-j+5*r)^2 := by
    have e : 20*((r:ℤ)*(↑(d-j):ℤ)) ≤ ((↑(d-j):ℤ)+5*r)^2 := by
      nlinarith [sq_nonneg ((↑(d-j):ℤ)-5*r)]
    exact_mod_cast e
  have ub : 20*n ≤ (d-j+5*r)^2 + 1200 := by
    have e : r*(d-j)+r*j=r*d := by rw [←Nat.mul_add,Nat.sub_add_cancel hd]
    rw [Nat.mul_comm j r] at h
    omega
  have large : 1000 ≤ Nat.sqrt (20*n) := Nat.le_sqrt.mpr (by omega)
  have s : Nat.sqrt (20*n) ≤ d-j+5*r := by
    by_contra! bad
    have u : d-j+5*r+1 ≤ Nat.sqrt (20*n) := bad
    have t := Nat.sqrt_le' (20*n)
    have e : Nat.sqrt (20*n) ≤ Nat.sqrt (20*n)*(Nat.sqrt (20*n)-(d-j+5*r)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have e' : (d-j+5*r)*Nat.sqrt (20*n) ≥ (d-j+5*r)*(d-j+5*r) :=
      Nat.mul_le_mul_left _ bad.le
    have ze : Nat.sqrt (20*n)*(Nat.sqrt (20*n)-(d-j+5*r)) +
        Nat.sqrt (20*n)*(d-j+5*r) = Nat.sqrt (20*n)*Nat.sqrt (20*n) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel bad.le]
    have w : 601 ≤ d-j+5*r := by
      by_contra! small
      nlinarith [Nat.mul_le_mul small.le small.le]
    nlinarith [Nat.mul_le_mul_left (d-j+5*r) u]
  omega

#print axioms pressure
#print axioms large_cost
#print axioms five_outside
#print axioms elementary
end Fine402
