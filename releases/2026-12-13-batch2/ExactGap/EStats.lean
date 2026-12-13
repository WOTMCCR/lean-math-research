module
public import ERows
public import EDemand

@[expose] public section
namespace Gap.Tip
open Finset SimpleGraph
variable {c t : ℕ}

def level (c t i : ℕ) : ℕ :=
  if i=0 then 3+t
  else if i < 6*c+2 then if Chain.outer c i then 1 else 3
  else if i < 6*c+4 then 2 else 1

lemma row_count {i : ℕ} (hi : i < 6*c+4+t) : (row c t i).card = level c t i := by
  by_cases h0 : i=0
  · subst i
    have hs : range (6*c+2) ⊆ range (6*c+4+t) := range_mono (by omega)
    have hu : 1 ∉ range (6*c+4+t) \ range (6*c+2) := by
      simp only [mem_sdiff,mem_range]; omega
    rw [row,level,ite_eq_left rfl,ite_eq_left rfl,card_insert_of_notMem hu,card_sdiff_of_subset hs,
      card_range,card_range]
    omega
  rw [level,ite_eq_right h0]
  by_cases hs : i < 6*c+2
  · rw [old t h0 hs,ite_eq_left hs,Chain.row_card hs]
  rw [ext_row (by omega),ite_eq_right hs]
  split_ifs <;> try omega
  all_goals rfl

lemma degree (v : V c t) : (graph c t).degree v = level c t v.val := by
  have he : ((graph c t).neighborFinset v).image Fin.val = row c t v.val := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_neighborFinset _ _ _).mp hx
    · intro hy
      exact mem_image.mpr ⟨⟨y,(bounded v.isLt hy).1⟩,(mem_neighborFinset _ _ _).mpr hy,rfl⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,card_neighborFinset_eq_degree,row_count v.isLt] at hc
  exact hc

lemma tail_sum {F : ℕ → ℕ} {n l a : ℕ} (hf : ∀ i, n ≤ i → i < n+l → F i = a) :
    ∑ i ∈ range (n+l), F i = (∑ i ∈ range n, F i) + l*a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,sum_range_succ,hf _ (by omega) (by omega),ih (by
      intro i hi hu; exact hf _ hi (by omega)),Nat.succ_mul,Nat.add_assoc]

lemma distribution (c t : ℕ) (F : ℕ → ℕ) :
    ∑ v, F ((graph c t).degree v) = F (3+t) + c*(4*F 3 + 2*F 1) + F 1 + F 2 + F 2 + t*F 1 := by
  let f := fun i => F (level c t i)
  have h (i : ℕ) (hi : i < c) :
      f (6*i+1)+f (6*i+2)+f (6*i+3)+f (6*i+4)+f (6*i+5)+f (6*i+6) = 4*F 3 + 2*F 1 := by
    have hh (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 6) :
        f (6*i+j) = if j ≤ 4 then F 3 else F 1 := by
      unfold f level
      split_ifs <;> try rfl
      all_goals unfold Chain.outer at *;omega
    rw [hh 1 (by decide) (by decide),hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),
      hh 4 (by decide) (by decide),hh 5 (by decide) (by decide),hh 6 (by decide) (by decide)]
    norm_num
    omega
  have hs : ∑ v, F ((graph c t).degree v) = ∑ i ∈ range (6*c+4+t), f i := by
    simp only [degree]
    exact Fin.sum_univ_eq_sum_range f _
  have ht : ∀ i, 6*c+4 ≤ i → i < 6*c+4+t → f i = F 1 := by
    intro i hl hu
    unfold f level
    split_ifs <;> first | rfl | omega
  have hz : f 0 = F (3+t) := by simp [f,level]
  have hl : f (6*c+1) = F 1 := by
    unfold f level
    rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by unfold Chain.outer;omega)]
  have ha (x : ℕ) (hh' : 6*c+2 ≤ x) (he : x < 6*c+4) : f x = F 2 := by
    unfold f level
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left he]
  rw [hs,tail_sum ht,show 6*c+4 = 6*c+2+1+1 by omega,sum_range_succ,sum_range_succ,
    Chain.blocks f _ h,hz,hl,ha _ (by omega) (by omega),ha _ (by omega) (by omega)]

lemma total (c t : ℕ) : (graph c t).edgeFinset.card = 7*c+4+t := by
  have h := distribution c t (fun x => x)
  rw [sum_degrees_eq_twice_card_edges] at h
  omega

lemma loose (c t : ℕ) : (leaves (graph c t)).card = 2*c+1+t := by
  have h := distribution c t (fun d => if d=1 then 1 else 0)
  rw [sum_boole,Nat.cast_id,ite_eq_right (by omega : 3+t ≠ 1)] at h
  unfold leaves
  simp only [ite_true,ite_false,show ¬ (3:ℕ)=1 by decide,show ¬ (2:ℕ)=1 by decide] at h
  omega

lemma twos (c t : ℕ) : (univ.filter (fun v => (graph c t).degree v = 2)).card = 2 := by
  have h := distribution c t (fun d => if d=2 then 1 else 0)
  rw [sum_boole,Nat.cast_id,ite_eq_right (by omega : 3+t ≠ 2)] at h
  simpa using h

end Gap.Tip
