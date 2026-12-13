module
public import DegreeTallies

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {D E : Multiset ℕ} {l r d n : ℕ}

def fronds (l r d : ℕ) : Multiset ℕ :=
  Multiset.replicate l 1 + Multiset.replicate r 3 +
    Multiset.replicate (l+5*r+4*d) 2

lemma count_buds (i l r d : ℕ) :
    (fronds l r d).count i = l*unitAt i 1 + r*unitAt i 3 + (l+5*r+4*d)*unitAt i 2 := by
  simp [fronds,Multiset.count_replicate,unitAt,mul_ite]

lemma card_buds (l r d : ℕ) : (fronds l r d).card = 2*l+6*r+4*d := by
  simp [fronds]
  omega

lemma sum_buds (l r d : ℕ) : (fronds l r d).sum = 3*l+13*r+8*d := by
  simp [fronds,Multiset.sum_replicate]
  omega

lemma bag_degrees (h : ∀ k ∈ D, 0 < k) :
    3*D.card ≤ D.sum+2*D.count 1+D.count 2 := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a D ih =>
    have ha := h a (by simp)
    have hh := ih (fun k hk => h _ (by simp [hk]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons,Multiset.count_cons]
    split_ifs <;> omega

lemma split_profile (h : ∀ k ∈ D, 0 < k) (hc : D.card = 3*l+7*r+4*d)
    (he : D.sum+2 = 2*(D.card+r)) (hl : D.count 1 = l) (ht : r ≤ D.count 3) :
    ∃ H : Multiset ℕ, D = H + fronds l r d ∧ H.card = l+r ∧
      H.sum + 2 = 3*H.card ∧ ∀ k ∈ H, 2 ≤ k := by
  have hb := bag_degrees h
  have hs : fronds l r d ≤ D := by
    rw [Multiset.le_iff_count]
    intro k
    rw [fronds,Multiset.count_add,Multiset.count_add,Multiset.count_replicate,
      Multiset.count_replicate,Multiset.count_replicate]
    split_ifs <;> first | subst k;omega | omega
  let H := D - fronds l r d
  have hd : D = H + fronds l r d := (tsub_add_cancel_of_le hs).symm
  have hcard := congrArg Multiset.card hd
  have hsum := congrArg Multiset.sum hd
  rw [Multiset.card_add,card_buds] at hcard
  rw [Multiset.sum_add,sum_buds] at hsum
  refine ⟨H,hd,by omega,by omega,?_⟩
  intro k hk
  have hpos := h k (hd.symm ▸ Multiset.mem_add.mpr (.inl hk))
  have hc₁ : H.count 1 = 0 := by
    have hh := congrArg (Multiset.count 1) hd
    simp [fronds,Multiset.count_replicate] at hh
    omega
  by_contra hlt
  have heq : k = 1 := by omega
  subst k
  have := Multiset.one_le_count_iff_mem.mpr hk
  omega

lemma uniform_twos (h : ∀ k ∈ D, 2 ≤ k) (he : D.sum = 2*D.card) :
    D = Multiset.replicate D.card 2 := by
  have aux (E : Multiset ℕ) (ha : ∀ k ∈ E, 2 ≤ k) : 2*E.card ≤ E.sum := by
    induction E using Multiset.induction_on with
    | empty => simp
    | cons k E ih =>
      have := ha k (by simp)
      have := ih (fun k hk => ha _ (by simp [hk]))
      rw [Multiset.card_cons,Multiset.sum_cons]
      omega
  refine Multiset.eq_replicate.mpr ⟨rfl,?_⟩
  intro k hk
  have hk₂ := h k hk
  obtain ⟨E,rfl⟩ := Multiset.exists_cons_of_mem hk
  have := aux E (fun k hk => h _ (by simp [hk]))
  rw [Multiset.card_cons,Multiset.sum_cons] at he
  omega

lemma no_ones (h : ∀ k ∈ D, 0 < k) (hl : D.count 1 = 0) : ∀ k ∈ D, 2 ≤ k := by
  intro k hk
  have := h k hk
  have hn : k ≠ 1 := by
    rintro rfl
    have := Multiset.one_le_count_iff_mem.mpr hk
    omega
  omega

lemma theta_bag (h : ∀ k ∈ D, 0 < k) (hl : D.count 1 = 0)
    (he : D.sum = 2*D.card+2) (ht : D.count 3 = 2) :
    D = Multiset.replicate (D.card-2) 2 + Multiset.replicate 2 3 := by
  have hs : Multiset.replicate 2 3 ≤ D := Multiset.le_count_iff_replicate_le.mp ht.ge
  let E := D - Multiset.replicate 2 3
  have hd : D = E + Multiset.replicate 2 3 := (tsub_add_cancel_of_le hs).symm
  have hc := congrArg Multiset.card hd
  have hu := congrArg Multiset.sum hd
  rw [Multiset.card_add,Multiset.card_replicate] at hc
  rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul] at hu
  have hx : ∀ k ∈ E, 2 ≤ k := fun k hk =>
    no_ones h hl k (hd.symm ▸ Multiset.mem_add.mpr (.inl hk))
  have hb := uniform_twos hx (by omega)
  rw [show D.card-2 = E.card by omega,← hb]
  exact hd

end Equality
