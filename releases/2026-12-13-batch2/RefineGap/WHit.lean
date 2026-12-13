module
public import WPairs

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


def tick (T : Finset (PointSet n)) (w : PointSet n) : ℕ := if w ∈ T then 1 else 0

def free (T : Finset (PointSet n)) : Finset (Fin n) :=
  univ.filter fun x => Sum.inl x ∉ T

def cost (T : Finset (PointSet n)) (ij : IJ n) :=
  tick T (base ij)+tick T (mid ij)+tick T (top ij)

lemma capsplit (T : Finset (PointSet n)) :
    T.card + (free T).card = n + ∑ ij, cost T ij := by
  have hm : T.card = ∑ i, tick T i := by simp [tick]
  rw [hm,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h (ij : IJ n) : (∑ c : Cell, tick T (.inr (ij,c))) = cost T ij := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_unique]
    change tick T (mid ij) + tick T (base ij) + tick T (top ij) = _
    unfold cost
    omega
  have hf : (∑ i : Fin n, tick T (.inl i)) + (free T).card = n := by
    unfold tick free
    rw [sum_boole,Nat.cast_id,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  simp_rw [h]
  omega

lemma min_cost (hn : 2 ≤ n) {T : Finset (PointSet n)} (ht : cover G T) (ij : IJ n) :
    2 ≤ cost T ij := by
  let j : Fin (n-1) := ⟨0,by omega⟩
  have hh (c : Cell) : ∃ v ∈ tri ij c, v ∈ T := ht (ij,.inl (j,c))
  have h₁ := hh (.inl false)
  have h₂ := hh (.inl true)
  have h₃ := hh (.inr ())
  simp [tri] at h₁ h₂ h₃
  unfold cost tick
  split_ifs <;> first | omega | tauto

lemma free_clique {T : Finset (PointSet n)} (ht : cover G T) : Mask.clique G (free T) := by
  intro i hi j hj hne
  by_contra hna
  obtain ⟨v,hv,hw⟩ := ht ((i,j),.inr (true,true))
  have h : i ≠ j ∧ ¬G.Adj i j := ⟨hne,hna⟩
  simp [entry,h] at hv
  rcases hv with rfl|rfl
  · exact (mem_filter.mp hi).2 hw
  · exact (mem_filter.mp hj).2 hw

lemma cover_lower (hn : 2 ≤ n) {T : Finset (PointSet n)} (ht : cover G T) :
    n+n*n*2 ≤ T.card+Mask.width G := by
  have hc := capsplit T
  have hu := Mask.greatest (free_clique ht)
  have hs : (∑ _ : IJ n, 2) ≤ ∑ ij, cost T ij :=
    sum_le_sum fun ij _ => min_cost hn ht ij
  rw [sum_const,card_univ,smul_eq_mul,show Fintype.card (IJ n)=n*n by simp [IJ]] at hs
  omega

def usePt (U : Finset (Fin n)) : PointSet n → Prop
  | .inl i => i ∉ U
  | .inr (_,c) => c ≠ .inl true

instance (U : Finset (Fin n)) : DecidablePred (usePt U) := by
  rintro (i|⟨ij,c⟩) <;> simp only [usePt] <;> infer_instance

def chosen (U : Finset (Fin n)) := univ.filter (usePt U)

lemma chosen_size (U : Finset (Fin n)) :
    (chosen U).card + U.card = n+n*n*2 := by
  have hm : free (chosen U) = U := by ext; simp [free,chosen,usePt]
  have hc (ij : IJ n) : cost (chosen U) ij = 2 := by
    simp [cost,tick,chosen,base,mid,top,usePt]
  have hh := capsplit (chosen U)
  rw [hm] at hh
  simpa only [hc,sum_const,card_univ,IJ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] using hh

lemma chosen_cover {U : Finset (Fin n)} (hu : Mask.clique G U) : cover G (chosen U) := by
  have ht (ij : IJ n) (c : Cell) : ∃ v ∈ tri ij c, v ∈ chosen U := by
    rcases c with (b|⟨⟩)
    · cases b <;> exact ⟨base ij,by simp [tri],by simp [chosen,base,usePt]⟩
    · exact ⟨top ij,by simp [tri],by simp [chosen,top,usePt]⟩
  rintro ⟨⟨i,j⟩,(⟨_,c⟩|⟨a,b⟩)⟩
  · exact ht _ _
  by_cases h : i ≠ j ∧ ¬G.Adj i j
  · cases a <;> cases b <;> simp only [entry,ite_eq_left h,ite_true,Bool.false_eq_true,ite_false]
    · exact ht _ _
    · exact ht _ _
    · exact ht _ _
    · by_cases hi : i ∈ U
      · have hj : j ∉ U := fun hj => h.2 (hu _ hi _ hj h.1)
        exact ⟨.inl j,by simp,by simp [chosen,usePt,hj]⟩
      · exact ⟨.inl i,by simp,by simp [chosen,usePt,hi]⟩
  · cases a <;> cases b <;> simp only [entry,ite_eq_right h,ite_false,Bool.false_eq_true,ite_true]
    · exact ⟨base (i,j),by simp,by simp [chosen,base,usePt]⟩
    · exact ⟨base (i,j),by simp,by simp [chosen,base,usePt]⟩
    · exact ht _ _
    · exact ht _ _

lemma transform {P : Input} (hn : 2 ≤ n) (h : encodes G P) :
    tau P + Mask.width G = n+n*n*2 := by
  obtain ⟨pt,ix,e⟩ := h
  obtain ⟨U,hu,hw⟩ := Mask.attain G
  have hh := chosen_cover hu
  have he := lower_tau ((cover_iff pt ix e _).mpr hh)
  rw [card_image_of_injective _ pt.injective] at he
  have hc := chosen_size U
  obtain ⟨S,hs,hS⟩ := optimum P
  have ht : (S.image pt.symm).image pt = S := by
    rw [image_image]
    simp
  have hi : cover G (S.image pt.symm) := (cover_iff pt ix e _).mp (by rwa [ht])
  have hl := cover_lower hn hi
  rw [card_image_of_injective _ pt.symm.injective] at hl
  omega

end WG
