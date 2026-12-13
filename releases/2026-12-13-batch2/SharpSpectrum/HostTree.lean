module
public import DegreeBags

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [Fintype V] [DecidableEq V] {D : Multiset ℕ}

lemma scaled_lo {k : ℕ} (h : ∀ x ∈ D, k ≤ x) : k*D.card ≤ D.sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a D ih =>
    have := ih (fun x hx => h _ (by simp [hx]))
    have := h a (by simp)
    rw [Multiset.card_cons,Multiset.sum_cons,mul_add,mul_one]
    omega

lemma scaled_hi {k : ℕ} (h : ∀ x ∈ D, x ≤ k) : D.sum ≤ k*D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a D ih =>
    have := ih (fun x hx => h _ (by simp [hx]))
    have := h a (by simp)
    rw [Multiset.card_cons,Multiset.sum_cons,mul_add,mul_one]
    omega

lemma tree_remove (hn : 1 < D.card) (hp : ∀ k ∈ D, 0 < k)
    (he : D.sum+2 = 2*D.card) :
    ∃ (k : ℕ) (E : Multiset ℕ), D = 1 ::ₘ (k+1) ::ₘ E ∧
      (1 < (k ::ₘ E).card → ∀ i ∈ k ::ₘ E, 0 < i) ∧
      (k ::ₘ E).sum+2 = 2*(k ::ₘ E).card := by
  have h1 : 1 ∈ D := by
    by_contra hno
    have h₂ : ∀ x ∈ D, 2 ≤ x := by
      intro x hx
      have hh := hp x hx
      have : x ≠ 1 := fun e => hno (e ▸ hx)
      omega
    have := scaled_lo h₂
    omega
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem h1
  rw [Multiset.sum_cons,Multiset.card_cons] at he
  rw [Multiset.card_cons] at hn
  have ha : ∃ x ∈ R, 1 < R.card → 1 < x := by
    by_contra! h
    by_cases hr : 1 < R.card
    · have hh := scaled_hi (k:=1) (fun x hx => (h x hx).2)
      omega
    · have hh := scaled_hi (k:=0) (fun x hx => (hr (h x hx).1).elim)
      omega
  obtain ⟨x,hx,hk⟩ := ha
  have hx' := hp x (by simp [hx])
  obtain ⟨E,rfl⟩ := Multiset.exists_cons_of_mem hx
  obtain _|k := x
  · omega
  refine ⟨k,E,rfl,?_,?_⟩
  · intro h i hi
    rcases Multiset.mem_cons.mp hi with rfl|hi
    · rw [Multiset.card_cons] at h hk
      omega
    · exact hp _ (by simp [hi])
  · rw [Multiset.sum_cons,Multiset.card_cons] at he ⊢
    omega

lemma tree_on_room {D : Multiset ℕ} (hroom : D.card ≤ Fintype.card V) (hn : 0 < D.card)
    (hp : 1 < D.card → ∀ k ∈ D, 0 < k) (he : D.sum+2 = 2*D.card) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (U : Finset V),
      Joined G U ∧ U.card = D.card ∧ ∀ i, tally G U i = D.count i := by
  classical
  by_cases h : 1 < D.card
  · obtain ⟨k,E,rfl,hk,hE⟩ := tree_remove h (hp h) he
    have hs : (k ::ₘ E).card < (1 ::ₘ (k+1) ::ₘ E).card := by
      simp [Multiset.card_cons]
    obtain ⟨G,dec,U,hj,hc,ht⟩ := tree_on_room (D:=k ::ₘ E) (by omega) (by simp) hk hE
    obtain ⟨z,hz⟩ := size_of_room (U:=U) (by omega)
    obtain ⟨x,hx,hd⟩ := tally_positive (G:=G) (U:=U) (i:=k)
      (by rw [ht,Multiset.count_cons_self];omega)
    refine ⟨put G z {x},inferInstance,insert z U,
      put_joined hj hz (singleton_subset_iff.mpr hx) (singleton_nonempty _),?_,?_⟩
    · rw [card_insert_of_notMem hz,hc];simp
    intro i
    have ht' := tally_one (G:=G) hz hx i
    rw [hd,ht,Multiset.count_cons] at ht'
    rw [Multiset.count_cons,Multiset.count_cons]
    simp only [unitAt,eq_comm (a:=k) (b:=i),eq_comm (a:=1) (b:=i),
      eq_comm (a:=k+1) (b:=i)] at ht'
    omega
  · obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp (show D.card = 1 by omega)
    simp only [Multiset.sum_singleton,Multiset.card_singleton] at he
    have e : a = 0 := by omega
    subst a
    obtain ⟨z,_⟩ := size_of_room (U:=(∅:Finset V)) (by rw [card_empty];omega)
    refine ⟨⊥,inferInstance,{z},joined_singleton _ _,by simp,?_⟩
    intro i
    simp [tally,inside,unitAt,Multiset.count_singleton,eq_comm]
termination_by D.card

lemma lower_simple (hp : ∀ k ∈ D, 2 ≤ k) :
    (D.map (·-1)).sum+D.card = D.sum ∧
    (D.map (·-1)).map (·+1) = D ∧ ∀ k ∈ D.map (·-1), 0 < k := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a D ih =>
    have hs := hp a (by simp)
    obtain ⟨he,hm,hl⟩ := ih (fun k hk => hp _ (by simp [hk]))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,hm,
      show a-1+1 = a by omega]
    exact ⟨by omega,trivial,by
      intro k hk
      rcases Multiset.mem_cons.mp hk with rfl|h
      · omega
      · exact hl _ h⟩

end Equality
