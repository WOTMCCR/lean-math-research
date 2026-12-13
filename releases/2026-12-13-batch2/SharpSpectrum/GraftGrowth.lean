module
public import Blossom
public import GraftNormal
public import GraftProjection

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {D E : Multiset ℕ} {l r d : ℕ}

lemma Blossom.step (h : Blossom G U D (l+1) r d) (hr : U.card+4 ≤ Fintype.card V)
    (t : Bool) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (W : Finset V),
     Blossom H W D (if t then l else l+1) (if t then r+1 else r) (if t then d else d+1) := by
  obtain ⟨F⟩ := Fresh4.exists_four hr
  have h₁ : 0 < tally G U 1 := by
    rw [h.profile,Multiset.count_add,count_buds]
    simp [unitAt]
  obtain ⟨x,hx,hx1⟩ := tally_positive h₁
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U.filter (G.Adj x)).card from
    lt_of_lt_of_le (by decide : 0 < 1) hx1.ge)
  obtain ⟨hy,hxy⟩ := mem_filter.mp hy
  have hy2 := (h.tips _ hx hx1 _ hy hxy).1
  refine ⟨F.update G x y t,inferInstance,F.W,F.joined h.joined hx hy,?_,?_,
      F.normal hx hy hxy hx1 h.tips,?_⟩
  · rw [F.card,h.size]
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  · intro i
    have hs := F.tally_change (t:=t) hx hy hxy hx1 hy2 i
    rw [h.profile,Multiset.count_add,count_buds] at hs
    rw [Multiset.count_add,count_buds]
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at hs ⊢ <;> linarith only [hs]
  · intro D hD
    obtain ⟨E,hE,hc⟩ := F.project hx hy hxy hx1 hD
    have := h.cost E hE
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem blossom_exists (hroom : 3*l+7*r+4*d ≤ Fintype.card V) (hc : D.card = l+r)
    (hn : 2 ≤ D.card) (hp : ∀ k ∈ D, 2 ≤ k) (hs : D.sum+2 = 3*D.card) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (U : Finset V), Blossom G U D l r d := by
  induction r generalizing l with
  | zero =>
    induction d with
    | zero =>
      rw [show l = D.card by omega]
      exact blossom_base (by omega) hn hp hs
    | succ d ih =>
      obtain ⟨G,dec,U,h⟩ := ih (by omega)
      obtain _|k := l
      · omega
      exact h.step (by rw [h.size];omega) false
  | succ r ih =>
    obtain ⟨G,dec,U,h⟩ := ih (l:=l+1) (by omega) (by omega)
    exact h.step (by rw [h.size];omega) true

/-- Case 3: prescribed multiset, including every large degree. -/
theorem realize_fringed (hcard : E.card = Fintype.card V) (h : ∀ k ∈ E, 0 < k)
    (hl : E.count 1 = l) (he : E.sum+2 = 2*(E.card+r))
    (hn : 2 ≤ l+r) (hc : E.card = 3*l+7*r+4*d) (ht : r ≤ E.count 3) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ degreeMultiset G = E ∧
        G.totalDominationNumber = G.annihilationNumber+1 := by
  obtain ⟨D,hd,hb,hs,hp⟩ := split_profile h hc he hl ht
  obtain ⟨G,dec,U,ha⟩ := blossom_exists (V:=V) (l:=l) (r:=r) (d:=d) (by omega) hb
    (by omega) hp hs
  have hu : U = univ := eq_univ_of_card U (by rw [ha.size,← hc,hcard])
  subst U
  have hj := joined_connected ha.joined
  have hdeg : degreeMultiset G = E := by
    rw [hd,Multiset.ext]
    intro i
    rw [← tally_full,ha.profile]
  refine ⟨G,dec,hj,hdeg,?_⟩
  have h₀ : 2 < Fintype.card V := by omega
  rw [sharp_iff hj h₀]
  obtain ⟨D',hD',hsize⟩ := dom_minimum hj (by omega)
  have hk := ha.cost D' ⟨subset_univ _,fun x _ => hD' x⟩
  obtain ⟨_,hm,hL,_⟩ := degree_data (G:=G)
  rw [hdeg] at hm hL
  omega

end Equality
