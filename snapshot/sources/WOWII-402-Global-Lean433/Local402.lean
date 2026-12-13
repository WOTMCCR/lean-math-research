import Plus402

/-! A local budget and the parity correction at a single internal maximum. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

omit [Fintype α] in
theorem handshake (T : Finset α) : ∃ m : ℕ, ∑ x ∈ T, Cutoff402.count G T x = 2*m := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z T hz ih =>
    obtain ⟨m,e⟩ := ih
    refine ⟨m + Cutoff402.count G T z,?_⟩
    have step (x : α) :
        Cutoff402.count G (insert z T) x = Cutoff402.count G T x + if G.Adj z x then 1 else 0 := by
      unfold Cutoff402.count
      rw [filter_insert]
      by_cases h : G.Adj x z
      · rw [if_pos h,if_pos h.symm,card_insert_of_notMem (by simp [hz])]
      rw [if_neg h,if_neg (fun t => h t.symm),add_zero]
    have self : Cutoff402.count G (insert z T) z = Cutoff402.count G T z := by
      rw [step];simp
    rw [sum_insert hz,self]
    have h := sum_congr (s₁:=T) rfl (fun x _ => step x)
    rw [sum_add_distrib,e,←sum_filter,sum_const,smul_eq_mul,Nat.mul_one] at h
    rw [h]
    change Cutoff402.count G T z + (2*m + Cutoff402.count G T z) = 2*(m + Cutoff402.count G T z)
    omega

omit [Fintype α] in
theorem parity (T : Finset α) (ht : G.IsTotalDominating T) (u : α) (hu : u ∈ T)
    {b : ℕ} (p : T.card ≤ Cutoff402.count G T u + 2 + 2*b) :
    T.card ≤ (∑ x ∈ T, surplus G T x) + 2 + 2*b := by
  obtain ⟨m,e⟩ := handshake G T
  have row (x : α) : surplus G T x + 1 = Cutoff402.count G T x := by
    obtain ⟨y,hy,hxy⟩ := ht x
    exact Nat.sub_add_cancel (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩)
  have t := sum_congr (s₁:=T) rfl (fun x _ => row x)
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,e] at t
  have q := single_le_sum (f:=surplus G T) (s:=T) (fun _ _ => Nat.zero_le _) hu
  have c := row u
  omega

theorem strict_union (T E : Finset α) (ht : G.IsTotalDominating T)
    (δ : 2 ≤ G.minDegree) (hi : (I G).card=0) (hL : (small G T).card=0)
    (hΔ : 3 ≤ G.maxDegree) (sub : E ⊆ maxLayer G \ T)
    (z : α) (he : z ∈ E) (cp : 2 ≤ Cutoff402.count G T z) :
    4*G.kDominationNumber 2 + (free G (T ∪ E)).card <
      2*Fintype.card α + 2*T.card + 2*E.card := by
  let S := T ∪ E
  let A := S.erase z
  have hz := (mem_sdiff.mp (sub he)).2
  have ts : T ⊆ A := fun x h => mem_erase.mpr ⟨by rintro rfl;exact hz h,mem_union_left _ h⟩
  have ta : G.IsTotalDominating A := by
    intro x
    obtain ⟨y,h,hxy⟩ := ht x
    exact ⟨y,ts h,hxy⟩
  have ins : insert z A = S := insert_erase (mem_union_right _ he)
  have c : 2 ≤ Cutoff402.count G A z :=
    cp.trans (card_le_card (filter_subset_filter _ ts))
  have no : (small G S).card = 0 := by
    have su : small G S ⊆ small G T := by
      intro x hx
      obtain ⟨hxs,h2⟩ := mem_filter.mp hx
      rcases mem_union.mp hxs with e|e
      · exact mem_filter.mpr ⟨e,h2⟩
      have := (mem_filter.mp (mem_sdiff.mp (sub e)).1).2
      omega
    exact Nat.eq_zero_of_le_zero ((card_le_card su).trans hL.le)
  have r := strict_residual G δ ta z (notMem_erase _ _) c hi (by rw [ins]; exact no)
  rw [ins] at r
  have sz : S.card ≤ T.card+E.card := card_union_le _ _
  change 4*G.kDominationNumber 2 + (free G S).card < _
  omega

theorem ex_count (T : Finset α) (ht : G.IsTotalDominating T)
    (δ : 2 ≤ G.minDegree) (hi : (I G).card=0) (hL : (small G T).card=0)
    (hΔ : 3 ≤ G.maxDegree) {b : ℕ}
    (h : 4*G.kDominationNumber 2 + G.maxDegree = 2*Fintype.card α + 3*T.card + b)
    (z : α) (he : z ∈ maxLayer G \ T) (cp : 2 ≤ Cutoff402.count G T z) :
    T.card+b ≤ Cutoff402.count G T z + 1 := by
  let E := ({z} : Finset α)
  let S := T ∪ E
  obtain ⟨hz,hzt⟩ := mem_sdiff.mp he
  have r := strict_union G T E ht δ hi hL hΔ (singleton_subset_iff.mpr he) z (mem_singleton_self _) cp
  have sz : E.card = 1 := card_singleton _
  have hsub : G.neighborFinset z ⊆ T.filter (G.Adj z) ∪ free G S := by
    intro y hy
    have hzy := (G.mem_neighborFinset _ _).mp hy
    by_cases e : y ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨e,hzy⟩)
    have ny : y ∉ S := fun hs => (mem_union.mp hs).elim e (fun a => hzy.ne (mem_singleton.mp a).symm)
    obtain ⟨u,hu,hyu⟩ := ht y
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ny⟩,
      one_lt_card_iff.mpr ⟨z,u,mem_filter.mpr ⟨mem_union_right _ (mem_singleton_self _),hzy.symm⟩,
        mem_filter.mpr ⟨mem_union_left _ hu,hyu⟩,fun q => hzt (q.symm ▸ hu)⟩⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree,(mem_filter.mp hz).2] at hu
  change 4*G.kDominationNumber 2 + (free G S).card < _ at r
  unfold Cutoff402.count
  omega

theorem in_count (T : Finset α) (ht : G.IsTotalDominating T)
    (δ : 2 ≤ G.minDegree) (hi : (I G).card=0) (hx : (X G).card=0)
    (hL : (small G T).card=0) (hΔ : 3 ≤ G.maxDegree) {b : ℕ}
    (h : 4*G.kDominationNumber 2 + G.maxDegree = 2*Fintype.card α + 3*T.card + b)
    (z : α) (he : z ∈ maxLayer G \ T) (cp : 2 ≤ Cutoff402.count G T z)
    (w : α) (hw : w ∈ maxLayer G) :
    T.card+1+b ≤ Cutoff402.count G T w + 3*(maxLayer G \ T).card := by
  let H := maxLayer G
  let E := H \ T
  let S := T ∪ E
  have r := strict_union G T E ht δ hi hL hΔ Subset.rfl z he cp
  have cov : G.neighborFinset w ⊆ T.filter (G.Adj w) ∪ E ∪ free G S := by
    intro y hy
    have hwy := (G.mem_neighborFinset _ _).mp hy
    by_cases hys : y ∈ S
    · rcases mem_union.mp hys with hy'|hy'
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy',hwy⟩))
      · exact mem_union_left _ (mem_union_right _ hy')
    have sc : H ⊆ S := by
      intro x ha
      by_cases h' : x ∈ T
      · exact mem_union_left _ h'
      exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h'⟩)
    obtain ⟨u,hu,huw,hyu⟩ := other G hx y w hw hwy.symm
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hys⟩,
      one_lt_card_iff.mpr ⟨u,w,mem_filter.mpr ⟨sc hu,hyu⟩,
        mem_filter.mpr ⟨sc hw,hwy.symm⟩,huw⟩⟩)
  have co := (card_le_card cov).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree,(mem_filter.mp hw).2] at co
  have cu := card_union_le (T.filter (G.Adj w)) E
  change 4*G.kDominationNumber 2 + (free G S).card < _ at r
  change T.card+1+b ≤ (T.filter (G.Adj w)).card + 3*E.card
  omega

#print axioms handshake
#print axioms parity
#print axioms strict_union
#print axioms ex_count
#print axioms in_count
end Fine402
