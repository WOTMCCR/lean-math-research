import Budget402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem five_refined (T : Finset α) (ht : G.IsTotalDominating T) (ht20 : 20 ≤ T.card)
    (hc : ∀ x ∈ maxLayer G, x ∉ T → T.card ≤ Cutoff402.count G T x + 5)
    (h : 5 ≤ (maxLayer G \ T).card) :
    Fintype.card α + 5*(T.card - (small G T).card) ≤
      (T.card - (small G T).card) * G.maxDegree + 30 := by
  obtain ⟨K,hk,hcK⟩ := exists_subset_card_eq h
  have ck : ∑ _ ∈ K, (T.card-6) ≤ ∑ x ∈ K, surplus G T x := by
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


def q (n : ℕ) := Nat.sqrt (20*n)
def tau (n : ℕ) := (q n + 5)/10
def fits (n : ℕ) := n+5*(tau n)^2 ≤ tau n*q n + 7

theorem best (n t : ℕ) (h : n+5*t^2 ≤ t*q n + 7) : fits n := by
  let a := tau n
  have hi : q n ≤ 10*a+5 := by unfold a tau;omega
  have lo : 10*a ≤ q n+5 := by unfold a tau;omega
  change n+5*a^2 ≤ a*q n + 7
  rcases lt_trichotomy t a with lt|eq|gt
  · have h₁ : 5*a+5*t ≤ q n := by omega
    have mul := Nat.mul_le_mul_left (a-t) h₁
    have at' : a-t+t=a := Nat.sub_add_cancel lt.le
    have h₂ := congrArg (fun x => x*(5*a+5*t)) at'
    have h₃ := congrArg (fun x => x*q n) at'
    nlinarith
  · rwa [←eq]
  · have h₁ : q n ≤ 5*a+5*t := by omega
    have mul := Nat.mul_le_mul_left (t-a) h₁
    have ta : t-a+a=t := Nat.sub_add_cancel gt.le
    have h₂ := congrArg (fun x => x*(5*a+5*t)) ta
    have h₃ := congrArg (fun x => x*q n) ta
    nlinarith

theorem necessary (hc : G.Connected) (hn : 50000 ≤ Fintype.card α) (δ : 2 ≤ G.minDegree)
    (bad : 2*Fintype.card α + 4*rhs G =
      4 * G.kDominationNumber 2 + Nat.sqrt (20*Fintype.card α) + 3) :
    fits (Fintype.card α) := by
  unfold rhs at bad
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hΔ : 3 ≤ G.maxDegree
  swap
  · obtain ⟨T,ht,htc,_⟩ := total_min G hc
    have h := degree_budget G T ht
    have low := Nat.mul_le_mul_left (T.card - (small G T).card) (show G.maxDegree ≤ 2 by omega)
    have cnt : (small G T).card ≤ T.card := card_filter_le _ _
    have b := total_bound G hc
    have weak : Nat.sqrt (20*Fintype.card α) ≤ 2 * Fintype.card α := by
      have sq : 20*Fintype.card α ≤ (2*Fintype.card α)^2 := by nlinarith
      simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt sq
    omega
  obtain ⟨T,ht,htc,ht2⟩ := total_min G hc
  have q := quadratic (by omega) hΔ (degree_budget G T ht)
  have cnt : (small G T).card ≤ T.card := card_filter_le _ _

  let l := (small G T).card
  let r := T.card-l
  have rt : r+l=T.card := Nat.sub_add_cancel cnt
  have q' : Nat.sqrt (20*Fintype.card α) ≤ G.maxDegree+5*r+3*l := q
  have ext (w : α) (hw : w ∈ maxLayer G) (hwt : w ∉ T) :
      G.maxDegree + 5*r + 3*l + T.card + 7*(I G).card + 8*(X G).card ≤
        Nat.sqrt (20*Fintype.card α) + Cutoff402.count G T w + 5 := by
    have e := absent G T ht δ hΔ w hw hwt
    change 4 * G.kDominationNumber 2 + G.maxDegree ≤
      2*Fintype.card α + 2*T.card + 2 + (I G).card + 2*l + Cutoff402.count G T w at e
    omega
  have sint (inc : maxLayer G ⊆ T) :
      4*G.kDominationNumber 2 + G.maxDegree + 5*r + 3*l ≤
      2*Fintype.card α + 8*T.card + (I G).card + (X G).card := by
    have e := inside G T ht δ inc
    change 4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 3*T.card +
      (I G).card + (X G).card + 2*l at e
    omega
  have size : G.maxDegree+5*r+3*l+7*(I G).card+7*(X G).card ≤
      Nat.sqrt (20*Fintype.card α)+5 := by
    by_cases inc : maxLayer G ⊆ T
    · have h := sint inc
      omega
    obtain ⟨z,hz,hzt⟩ := not_subset.mp inc
    have h := ext z hz hzt
    have c : Cutoff402.count G T z ≤ T.card := card_filter_le _ _
    omega
  have hi : (I G).card = 0 := by omega
  have hx : (X G).card = 0 := by omega
  have weak : 30*Nat.sqrt (20*Fintype.card α) ≤ Fintype.card α := by
    by_contra! lt
    have hlt := Nat.mul_self_lt_mul_self_iff.mpr lt
    have hsq := Nat.sqrt_le' (20*Fintype.card α)
    nlinarith [Nat.mul_le_mul_left (Fintype.card α) hn]
  have nb : Fintype.card α ≤ T.card * G.maxDegree := by
    rw [← rt,Nat.add_mul]
    have e := Nat.mul_le_mul_left l hΔ
    have h : Fintype.card α ≤ r*G.maxDegree+2*l := degree_budget G T ht
    omega
  have ht20 : 20 ≤ T.card := by
    by_contra! lt
    have := Nat.mul_le_mul_right G.maxDegree (show T.card ≤ 19 by omega)
    omega
  have hd5 : 5 ≤ G.maxDegree := by
    by_contra! lt
    have := Nat.mul_le_mul_left T.card (show G.maxDegree ≤ 4 by omega)
    omega
  have base : 4*G.kDominationNumber 2 + G.maxDegree + 5*r ≤
      2*Fintype.card α + 8*T.card ∨
      (4*G.kDominationNumber 2 + G.maxDegree + 5*r =
       2*Fintype.card α + 8*T.card + 1 ∧ 3 ≤ (maxLayer G).card) := by
    by_cases p : 4*G.kDominationNumber 2 + G.maxDegree + 5*r ≤
        2*Fintype.card α + 8*T.card
    · exact Or.inl p
    have ni : ¬ maxLayer G ⊆ T := by
      intro inc
      have := sint inc
      omega
    obtain ⟨z,hz,hzt⟩ := not_subset.mp ni
    exact Or.inr (three_peaks G T ht δ hΔ hi hx ht20 (lt_of_not_ge p) z hz hzt)
  have few : (maxLayer G \ T).card ≤ 4 := by
    by_contra! many
    have e : Fintype.card α + 5*r ≤ r*G.maxDegree+30 := five_refined G T ht ht20
      (fun w hw hwt => by have := ext w hw hwt;omega) many
    have b : Nat.sqrt (20*Fintype.card α)+5 ≤ G.maxDegree+5*r :=
      elementary hn (by omega) (by omega)
    omega
  have p : ∀ x ∈ maxLayer G, T.card ≤ Cutoff402.count G T x + 16 := by
    intro x h
    have a := all_peaks G T ht δ hΔ hx x h
    change 4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 2*T.card +
      (I G).card + 2*l + 3*(maxLayer G \ T).card + Cutoff402.count G T x at a
    omega
  have ge2 := min_peaks G hc hx (fun z => by
    obtain ⟨x,_,hzx⟩ := ht z
    exact ⟨x,hzx⟩)
  have ad : Nat.sqrt (20*Fintype.card α)+3 ≤ G.maxDegree+5*r := by
    obtain ⟨K,hk,ck⟩ := exists_subset_card_eq ge2
    have a : Fintype.card α + r + K.card*(T.card-18) ≤ r*G.maxDegree+2*l :=
      large_cost G T K ht ht20 hk p
    rw [ck] at a
    exact elementary hn (by omega) (by omega)
  have hl : l = 0 := by omega
  let b := G.maxDegree + 5*T.card - (Nat.sqrt (20*Fintype.card α)+3)
  have hb : b ≤ 1 := by unfold b;omega
  have eq : G.maxDegree + 5*T.card = Nat.sqrt (20*Fintype.card α)+3+b := by unfold b;omega
  have ge : 2+b ≤ (maxLayer G).card := by omega
  have hh : (maxLayer G).card = 2+b := by
    by_contra! h
    obtain ⟨K,hk,ck⟩ := exists_subset_card_eq (show 3+b ≤ (maxLayer G).card by omega)
    have a : Fintype.card α + r + K.card*(T.card-18) ≤ r*G.maxDegree+2*l :=
      large_cost G T K ht ht20 hk p
    rw [ck] at a
    have e : Fintype.card α + (4+b)*r ≤ r*G.maxDegree+95 := by
      rcases (show b=0 ∨ b=1 by omega) with e|e <;> rw [e] at a ⊢ <;> omega
    have c := size_limit hn (by omega) e
    omega
  have small_in : (T ∩ maxLayer G).card ≤ 1 := by
    by_contra! h
    have e := two_internal G T ht ht20 hl (by omega) p h
    have c := size_limit hn (by omega) e
    omega
  have c := tight_cost G T ht ht20 hl δ hi hx hΔ hb (by omega) hh p small_in
  apply best _ T.card
  unfold Fine402.q
  nlinarith [congrArg (fun x => T.card*x) eq]

#print axioms five_refined
#print axioms best
#print axioms necessary
end Fine402
