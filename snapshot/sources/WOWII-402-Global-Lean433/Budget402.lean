import Local402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem size_limit {n d r j : ℕ} (hn : 50000 ≤ n) (hd : j ≤ d)
    (h : n+j*r ≤ r*d+95) : Nat.sqrt (20*n)+j ≤ d+5*r := by
  have sq : 20*(r*(d-j)) ≤ (d-j+5*r)^2 := by
    have e : 20*((r:ℤ)*(↑(d-j):ℤ)) ≤ ((↑(d-j):ℤ)+5*r)^2 := by
      nlinarith [sq_nonneg ((↑(d-j):ℤ)-5*r)]
    exact_mod_cast e
  have ub : 20*n ≤ (d-j+5*r)^2 + 1900 := by
    have e : r*(d-j)+r*j=r*d := by rw [←Nat.mul_add,Nat.sub_add_cancel hd]
    rw [Nat.mul_comm j r] at h
    omega
  have large : 1000 ≤ Nat.sqrt (20*n) := Nat.le_sqrt.mpr (by omega)
  have s : Nat.sqrt (20*n) ≤ d-j+5*r := by
    by_contra! bad
    have u : d-j+5*r+1 ≤ Nat.sqrt (20*n) := bad
    have t := Nat.sqrt_le' (20*n)
    have v := Nat.pow_le_pow_left (show d-j+5*r ≤ Nat.sqrt (20*n)-1 by omega) 2
    have e : Nat.sqrt (20*n)-1+1 = Nat.sqrt (20*n) := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) e]
  omega

theorem peak_cost (T : Finset α) (ht : G.IsTotalDominating T)
    (hL : (small G T).card = 0) :
    Fintype.card α + ∑ x, surplus G T x + (T \ maxLayer G).card ≤ T.card*G.maxDegree := by
  have p := pressure G T ht
  rw [card_eq_zero.mp hL,sdiff_empty,card_empty,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] at p
  exact p

theorem two_internal (T : Finset α) (ht : G.IsTotalDominating T)
    (ht20 : 20 ≤ T.card) (hL : (small G T).card = 0)
    (hh : (maxLayer G).card ≤ 3)
    (p : ∀ x ∈ maxLayer G, T.card ≤ Cutoff402.count G T x + 16)
    (many : 2 ≤ (T ∩ maxLayer G).card) :
    Fintype.card α + (2+(maxLayer G).card)*T.card ≤ T.card*G.maxDegree+95 := by
  let H := maxLayer G
  obtain ⟨u,v,hu,hv,hn⟩ := one_lt_card_iff.mp many
  let A := T.filter (G.Adj u)
  let B := T.filter (G.Adj v)
  let C := (A ∩ B) \ H
  have pa : T.card ≤ A.card+16 := p u (mem_inter.mp hu).2
  have pb : T.card ≤ B.card+16 := p v (mem_inter.mp hv).2
  have e : T.card ≤ C.card+35 := by
    have c := card_union_add_card_inter A B
    have d : (A ∪ B).card ≤ T.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have j := le_card_sdiff H (A ∩ B)
    change H.card ≤ 3 at hh
    change T.card ≤ ((A ∩ B) \ H).card +35
    omega
  have sc : C.card ≤ ∑ x ∈ C, surplus G T x := by
    have c : ∑ _ ∈ C, (1:ℕ) ≤ ∑ x ∈ C, surplus G T x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨xa,xb⟩ := mem_inter.mp (mem_sdiff.mp hx).1
      have s : 1 < Cutoff402.count G T x := one_lt_card_iff.mpr
        ⟨u,v,mem_filter.mpr ⟨(mem_inter.mp hu).1,(mem_filter.mp xa).2.symm⟩,
          mem_filter.mpr ⟨(mem_inter.mp hv).1,(mem_filter.mp xb).2.symm⟩,hn⟩
      unfold surplus
      omega
    simpa using c
  have sh : H.card*(T.card-17) ≤ ∑ x ∈ H, surplus G T x := by
    have c : ∑ _ ∈ H, (T.card-17) ≤ ∑ x ∈ H, surplus G T x := by
      apply sum_le_sum
      intro x hx
      have h := p x hx
      unfold surplus
      omega
    simpa using c
  have su : ∑ x ∈ C ∪ H, surplus G T x ≤ ∑ x, surplus G T x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union (disjoint_left.mpr (fun _ hx hh => (mem_sdiff.mp hx).2 hh))] at su
  change (∑ x ∈ C, surplus G T x) + (∑ x ∈ H, surplus G T x) ≤ ∑ x, surplus G T x at su
  have cost := peak_cost G T ht hL
  have low := le_card_sdiff H T
  change Fintype.card α + ∑ x, surplus G T x + (T \ H).card ≤ T.card*G.maxDegree at cost
  change H.card ≤ 3 at hh
  change Fintype.card α + (2+H.card)*T.card ≤ T.card*G.maxDegree+95
  rw [Nat.mul_sub] at sh
  rw [Nat.add_mul]
  omega

theorem tight_cost (T : Finset α) (ht : G.IsTotalDominating T)
    (ht20 : 20 ≤ T.card) (hL : (small G T).card = 0)
    (δ : 2 ≤ G.minDegree) (hi : (I G).card=0) (hx : (X G).card=0)
    (hΔ : 3 ≤ G.maxDegree) {b : ℕ} (hb : b ≤ 1)
    (h : 4*G.kDominationNumber 2 + G.maxDegree = 2*Fintype.card α + 3*T.card + b)
    (hh : (maxLayer G).card = 2+b)
    (p : ∀ x ∈ maxLayer G, T.card ≤ Cutoff402.count G T x + 16)
    (few : (T ∩ maxLayer G).card ≤ 1) :
    Fintype.card α + (3+b)*T.card ≤ T.card*G.maxDegree+7 := by
  let H := maxLayer G
  let E := H \ T
  have hf : (T \ H).card + (T ∩ H).card = T.card := card_sdiff_add_card_inter T H
  have he : E.card + (T ∩ H).card = H.card := by
    rw [inter_comm];exact card_sdiff_add_card_inter H T
  change (T ∩ H).card ≤ 1 at few
  change H.card = 2+b at hh
  have cp (z : α) (hz : z ∈ E) : 2 ≤ Cutoff402.count G T z := by
    have := p z (mem_sdiff.mp hz).1
    omega
  have se : E.card*(T.card+b-2) ≤ ∑ x ∈ E, surplus G T x := by
    have c : ∑ _ ∈ E, (T.card+b-2) ≤ ∑ x ∈ E, surplus G T x := by
      apply sum_le_sum
      intro z hz
      have h' := ex_count G T ht δ hi hL hΔ h z hz (cp z hz)
      unfold surplus
      omega
    simpa using c
  have su : ∑ x ∈ E ∪ T, surplus G T x ≤ ∑ x, surplus G T x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union (disjoint_left.mpr (fun _ hx hh => (mem_sdiff.mp hx).2 hh))] at su
  change (∑ x ∈ E, surplus G T x) + (∑ x ∈ T, surplus G T x) ≤ ∑ x, surplus G T x at su
  have cost := peak_cost G T ht hL
  change Fintype.card α + ∑ x, surplus G T x + (T \ H).card ≤ T.card*G.maxDegree at cost
  by_cases zero : (T ∩ H).card = 0
  · have eq : E.card = 2+b := by omega
    rw [eq] at se
    interval_cases b <;> omega
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have h' := in_count G T ht δ hi hx hL hΔ h z hz (cp z hz) u (mem_inter.mp hu).2
  change T.card+1+b ≤ Cutoff402.count G T u + 3*E.card at h'
  have sa := parity G T ht u (mem_inter.mp hu).1 (b:=b) (by omega)
  have eq : E.card = 1+b := by omega
  rw [eq] at se
  interval_cases b <;> omega

#print axioms size_limit
#print axioms peak_cost
#print axioms two_internal
#print axioms tight_cost
end Fine402
