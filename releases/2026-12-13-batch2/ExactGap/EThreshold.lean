module
public import EHigh
public import EASharp

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable [Fintype V]

lemma sharp_middle (hG : G.Connected) (hn : 2 < Fintype.card V)
    (hi : ∃ v, 3 ≤ G.degree v) {d : ℕ} (hd : Mid.Range d) :
    bill (unit d) (fun v => G.degree v) univ ≤
      18*(d:ℤ)*size G (fun v => G.degree v) univ + (17-3*(d:ℤ)) := by
  by_cases h6 : 6 ≤ d
  · let R := univ.filter (fun x => 2 ≤ G.degree x)
    have hr : R.Nonempty := by
      obtain ⟨v,hv⟩ := hi
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    have hh := Mid.slack_bound hd h6 (actual_valid G R) (fun _ hv => (mem_filter.mp hv).2) hr
    rw [mid_edge hG hn (R:=R) rfl hd]
    have he := size_mono G (fun v => G.degree v) (subset_univ R)
    have hle := mul_le_mul_of_nonneg_left
      (show (size G (fun v => G.degree v) R:ℤ) ≤ size G (fun v => G.degree v) univ by exact_mod_cast he)
      hd.pay_pos.le
    unfold Mid.val phi Mid.allowance Mid.pay at hh
    unfold Mid.pay at hle
    have := hd.hi
    omega
  have := middle hG hn hd
  omega

lemma cap_rigid (hG : G.Connected)
    (hp : 54*(size G (fun v => G.degree v) univ:ℤ) + 9 ≤
      bill (unit 3) (fun v => G.degree v) univ) :
    Three.Rigid G (fun v => G.degree v) univ := by
  apply Three.rigid (Tight.of_connected hG) (actual_valid G univ)
  have hu (v : V) (_ : v ∈ univ) :
      unit 3 (G.degree v) ≤ 3 * Three.wt (G.degree v) - 6 * (inside G univ v:ℤ) := by
    rw [inside_full (fun _ _ => mem_univ _)]
    unfold unit Three.wt
    split_ifs <;> omega
  have hh := sum_le_sum hu
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum] at hh
  unfold bill at hp
  unfold Three.val phi arcs bill
  dsimp only at hp ⊢
  omega

lemma sharp_cutoff (hG : G.Connected) (hn : 2 < Fintype.card V)
    {r : ℕ} (ho : Fintype.card V ≤ 18*r+3)
    (hg : G.annihilationNumber+1+r ≤ G.kDominationNumber 2)
    {d : ℕ} (hd : 3 ≤ d) (hi : ∃ v, 3 ≤ G.degree v)
    (hl : ∀ x ∈ S, G.degree x ≤ d) (hh : ∀ x ∉ S, d ≤ G.degree x)
    (hk : S.card = G.annihilationNumber + 1) :
    Three.Rigid G (fun v => G.degree v) univ := by
  have hs : G.edgeFinset.card < ∑ v ∈ S, G.degree v := by
    by_contra! he
    have := annihilation_of_subset G he
    omega
  have hp (v : V) (_ : v ∈ univ) :
      (G.degree v - d) + d + (if v ∈ S then G.degree v else 0) =
        G.degree v + (if v ∈ S then d else 0) := by
    by_cases hx : v ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx]
      have := hl v hx
      omega
    · rw [ite_eq_right hx,ite_eq_right hx]
      have := hh v hx
      omega
  have heq := sum_congr rfl hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    hk,G.sum_degrees_eq_twice_card_edges] at heq
  have hu := omit_max G univ
  have ht : (excess G d univ:ℤ) + (Fintype.card V:ℤ)*d + ((∑ v ∈ S, G.degree v):ℕ) =
      2*G.edgeFinset.card + ((G.annihilationNumber:ℤ)+1)*d := by
    unfold excess;exact_mod_cast heq
  have hm : (G.edgeFinset.card:ℤ)+1 ≤ ((∑ v ∈ S, G.degree v):ℕ) := by omega
  have h₁ : (d:ℤ)*((G.kDominationNumber 2:ℤ)+size G (fun v => G.degree v) univ) ≤ d*(Fintype.card V:ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (show (Fintype.card V:ℤ) ≤ 18*r+3 by exact_mod_cast ho)
    (show 0 ≤ (d:ℤ) by omega)
  have h₄ := mul_le_mul_of_nonneg_left
    (show (G.annihilationNumber:ℤ)+1+r ≤ G.kDominationNumber 2 by exact_mod_cast hg)
    (show 0 ≤ (d:ℤ) by omega)
  have hb : 18*(d:ℤ)*size G (fun v => G.degree v) univ + (18-3*(d:ℤ)) ≤
      bill (unit d) (fun v => G.degree v) univ := by
    rw [account]
    linarith only [ht,hm,h₁,h₃,h₄]
  by_cases h₅ : d = 3
  · subst d
    apply cap_rigid hG
    omega
  by_cases h₆ : 9 ≤ d
  · have := sharp_wide hG hn h₆
    omega
  have := sharp_middle hG hn hi (d:=d) ⟨by omega,by omega⟩
  omega

theorem threshold_rigid (hG : G.Connected) {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 ≤ Fintype.card V) (ho : Fintype.card V ≤ 18*r+3)
    (hg : G.annihilationNumber+1+r ≤ G.kDominationNumber 2) :
    Three.Rigid G (fun v => G.degree v) univ := by
  have hbound := upper hG hn
  have hn' : 2 < Fintype.card V := by omega
  have hsize := omit_max G univ
  obtain ⟨S,hk,hs⟩ := least_degrees G
    (show G.annihilationNumber + 1 ≤ Fintype.card V by omega)
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun v => G.degree v) (card_pos.mp (by omega))
  by_cases hd : G.degree x ≤ 2
  · have := low hG hn' hs (fun y hy => (hmax y hy).trans hd) hk
    omega
  have hd' : 3 ≤ G.degree x := by omega
  exact sharp_cutoff hG hn' ho hg hd' ⟨x,hd'⟩ hmax (fun v hv => hs x hx v hv) hk

end Gap.Order
