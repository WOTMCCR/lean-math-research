module
public import SComplete

@[expose] public section
namespace SG
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

variable {D : Finset (Full J)} {S : Finset V}

lemma all_tips (h : (complete J).IsKDominating 2 D)
    (x : Fringe J) : Sum.inr x ∈ D := by
  by_contra hh
  have hle : D.filter ((complete J).Adj (.inr x)) ⊆ (complete J).neighborFinset (.inr x) :=
    fun _ hw => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2
  have ht := card_le_card hle
  rw [card_neighborFinset_eq_degree,deg_tip] at ht
  have := h _ hh
  omega

def lifted (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) : Finset (Full J) :=
  (S.image Sum.inl)ᶜ

lemma lift_card (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) :
    (lifted J S).card + S.card = Fintype.card (Fringe J) + Fintype.card V := by
  unfold lifted
  have he := card_compl_add_card (S.image (Sum.inl : V → Full J))
  rw [card_image_of_injective _ Sum.inl_injective] at he
  simpa only [Full,Fintype.card_sum,Nat.add_comm (Fintype.card (Fringe J))] using he

lemma project (hd : (complete J).IsKDominating 2 D) :
    ∃ S, lifted J S = D := by
  let S := univ.filter fun v : V => Sum.inl v ∉ D
  use S
  ext x
  cases x with
  | inl v => simp [lifted,S]
  | inr w => simp [lifted,all_tips hd w]

lemma remainder (h : ∀ v, J.degree v ≤ 3) (v : V) :
    ((lifted J S).filter ((complete J).Adj (.inl v))).card +
      (S.filter (J.Adj v)).card = 3 := by
  let T := (complete J).neighborFinset (.inl v)
  have ha : (lifted J S).filter ((complete J).Adj (.inl v)) =
      T.filter fun w => w ∈ lifted J S := by
    ext w; simp [T,and_comm]
  have hb : (S.filter (J.Adj v)).image (Sum.inl : V → Full J) =
      T.filter fun w => w ∉ lifted J S := by
    ext w
    cases w <;> simp [T,lifted,and_comm]
    all_goals intro _; rfl
  rw [ha,← card_image_of_injective (S.filter (J.Adj v)) (@Sum.inl_injective V (Fringe J)),
    hb,card_filter_add_card_filter_not]
  exact (card_neighborFinset_eq_degree _ _).trans (deg_core h v)

lemma lift_iff (h : ∀ v, J.degree v ≤ 3) :
    (complete J).IsKDominating 2 (lifted J S) ↔ diss J S := by
  constructor
  · intro hd x hx y hy z hz he hf
    have hn : Sum.inl x ∉ lifted J S := by simp [lifted,hx]
    have ha := hd _ hn
    have hb := remainder (S:=S) h x
    have hc : (S.filter (J.Adj x)).card ≤ 1 := by omega
    exact card_le_one.mp hc y (mem_filter.mpr ⟨hy,he⟩) z (mem_filter.mpr ⟨hz,hf⟩)
  · intro hd x hx
    cases x with
    | inr w => simp [lifted] at hx
    | inl x =>
      simp [lifted] at hx
      have hc : (S.filter (J.Adj x)).card ≤ 1 := by
        apply card_le_one.mpr
        intro y hy z hz
        exact hd x hx y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2
      have hb := remainder (S:=S) h x
      omega

lemma exact_g (h : ∀ v, J.degree v ≤ 3) {d : ℕ} (hb : best J d) :
    (complete J).kDominationNumber 2 + d = Fintype.card (Fringe J) + Fintype.card V := by
  have hg : ∃ D, (complete J).IsKDominating 2 D ∧ D.card = (complete J).kDominationNumber 2 :=
    Nat.sInf_mem (s:={n | ∃ D, (complete J).IsKDominating 2 D ∧ D.card = n})
      ⟨_,univ,by intro v hv; exact (hv (mem_univ v)).elim,rfl⟩
  obtain ⟨D,hd,he⟩ := hg
  obtain ⟨S,rfl⟩ := project hd
  have lo := hb.1 _ ((lift_iff h).mp hd)
  have hc := lift_card J S
  obtain ⟨U,hu,hU⟩ := hb.2
  have ht := lift_card J U
  have up : (complete J).kDominationNumber 2 ≤ (lifted J U).card :=
    Nat.sInf_le (s:={n | ∃ D, (complete J).IsKDominating 2 D ∧ D.card = n})
      ⟨_,(lift_iff h).mpr hu,rfl⟩
  omega

end SG
