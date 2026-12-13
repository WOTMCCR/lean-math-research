module
public import HRead

@[expose] public section
namespace HG.Mask
open Finset SimpleGraph

variable {n : ℕ} {L : Labels n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


def lift (S : Finset (Fin n)) (f : Bool → Bool) : Finset (Raw n) :=
  Sᶜ.image Sum.inl ∪ univ.image (fun b => Sum.inr (b,f b))

lemma lift_size (S : Finset (Fin n)) (f : Bool → Bool) :
    (lift S f).card + S.card = n+2 := by
  have hi : Function.Injective (fun b => (Sum.inr (b,f b) : Raw n)) := by
    intro a b h
    simp at h
    exact h.1
  have hd : Disjoint (Sᶜ.image (Sum.inl : Fin n → Raw n))
      (univ.image fun b => Sum.inr (b,f b)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    simp at hw
  rw [lift,card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ hi,card_univ,Fintype.card_bool,card_compl,Fintype.card_fin]
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  omega

lemma build {S : Finset (Fin n)} (hs : clique G S) :
    cover G (lift S (fun _ => false)) := by
  have ha (b : Bool) : anchor b ∈ lift S (fun _ => false) :=
    mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
  have hv (x : Fin n) (hx : x ∉ S) : Sum.inl x ∈ lift S (fun _ => false) :=
    mem_union_left _ (mem_image.mpr ⟨x,mem_compl.mpr hx,rfl⟩)
  rintro (b|⟨⟨i,j⟩,b⟩)
  · exact ⟨anchor b,by simp [pair],ha b⟩
  by_cases h : i ≠ j ∧ ¬G.Adj i j
  · cases b with
    | false => exact ⟨anchor true,by simp [pair,h],ha _⟩
    | true =>
      by_cases hi : i ∈ S
      · have hj : j ∉ S := fun hj => h.2 (hs _ hi _ hj h.1)
        exact ⟨.inl j,by simp [pair,h],hv _ hj⟩
      · exact ⟨.inl i,by simp [pair,h],hv _ hi⟩
  · cases b with
    | false => exact ⟨anchor false,by simp [pair,h],ha _⟩
    | true => exact ⟨anchor true,by simp [pair,h],ha _⟩

lemma decode {T : Finset (Raw n)} (ht : cover G T) :
    n+2 ≤ T.card + width G := by
  let S := univ.filter fun i : Fin n => Sum.inl i ∉ T
  have hs : clique G S := by
    intro i hi j hj hne
    by_contra hna
    obtain ⟨v,hv,hw⟩ := ht (.inr ((i,j),true))
    have h : i ≠ j ∧ ¬G.Adj i j := ⟨hne,hna⟩
    simp [pair,h] at hv
    rcases hv with rfl|rfl
    · exact (mem_filter.mp hi).2 hw
    · exact (mem_filter.mp hj).2 hw
  let f := fun b => if anchor b ∈ T then false else true
  have hl : lift S f ⊆ T := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      simpa [S] using hi
    · obtain ⟨b,_,rfl⟩ := mem_image.mp hv
      by_cases hb : anchor b ∈ T
      · simp only [f,ite_eq_left hb]
        exact hb
      · obtain ⟨v,hv,hw⟩ := ht (.inl b)
        rw [pair,mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact (hb hw).elim
        · simp only [f,ite_eq_right hb]
          exact hw
  have hm := greatest hs
  have hu := card_le_card hl
  have := lift_size S f
  omega

lemma transform (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    tau (encode L G) + width G = n+2 := by
  obtain ⟨S,hs,he⟩ := attain G
  have hu := lower_tau ((read_cover (L:=L) _).mpr (build hs))
  rw [card_image_of_injective _ L.pt.injective] at hu
  have hc := lift_size S (fun _ => false)
  obtain ⟨T,ht,he'⟩ := covered L G
  have hl := decode ht
  omega

end HG.Mask
