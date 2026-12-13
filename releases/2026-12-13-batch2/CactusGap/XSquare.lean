module
public import GapDemand
public import XTests

@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph


open CGap
variable {c i : ℕ} {C : Ring (graph c)} {x y : V c}

lemma not_outer (C : Ring (graph c)) (i : ℕ) (hi : i < C.n) : ¬ outer c (C.vertex i).val := by
  intro h
  have hd : (graph c).degree (C.vertex i) = 1 := by rw [degree,ite_eq_left h]
  exact C.ne (left_lt hi) (right_lt hi) (left_ne_right C.size hi)
    (leaf_unique hd (C.prev hi) (C.edge _ hi))

lemma skip_four {a b z : ℕ} (hz : z ∈ row c b) (ho : ¬ outer c z) (h : a < z) :
    ∀ i < c, a = 6*i+3 → b ≠ 6*i+4 := by
  intro i hi he hb
  rw [hb,form4 hi,mem_insert,mem_insert,mem_singleton] at hz
  unfold outer at ho
  omega

lemma base_of {a b t : ℕ} (ha : a < 6*c+2) (ho : ¬ outer c a)
    (hb : b ∈ row c a) (ht : t ∈ row c a) (hb' : ¬ outer c b) (ht' : ¬ outer c t)
    (hba : a < b) (hta : a < t) (hne : b ≠ t)
    (hf : ∀ i < c, a = 6*i+3 → b ≠ 6*i+4)
    (hg : ∀ i < c, a = 6*i+3 → t ≠ 6*i+4) :
    ∃ i < c, a = 6*i+1 ∧
      ((b = 6*i+2 ∧ t = 6*i+4) ∨ (b = 6*i+4 ∧ t = 6*i+2)) := by
  unfold outer at ho hb' ht'
  rcases index ha with rfl|rfl|⟨i,hi,rfl|rfl|rfl|rfl|rfl|rfl⟩
  · omega
  · omega
  · simp only [form1 hi,mem_insert,mem_singleton] at hb ht
    exact ⟨i,hi,rfl,by omega⟩
  · simp only [form2 hi,mem_insert,mem_singleton] at hb ht
    omega
  · simp only [form3 hi,mem_insert,mem_singleton] at hb ht
    specialize hf i hi rfl
    specialize hg i hi rfl
    omega
  · simp only [form4 hi,mem_insert,mem_singleton] at hb ht
    omega
  · omega
  · omega

lemma opposite_of {a b : ℕ} (hi : i < c)
    (ha : a = 6*i+2 ∨ a = 6*i+4) (hb : b ∈ row c a) (ho : ¬ outer c b)
    (hne : b ≠ 6*i+1) : b = 6*i+3 := by
  unfold outer at ho
  rcases ha with rfl|rfl
  · simp only [form2 hi,mem_insert,mem_singleton] at hb
    omega
  · simp only [form4 hi,mem_insert,mem_singleton] at hb
    omega

def plate (c i : ℕ) : Finset (V c) :=
  univ.filter fun x => 6*i+1 ≤ x.val ∧ x.val ≤ 6*i+4

lemma on_plate : x ∈ plate c i ↔ 6*i+1 ≤ x.val ∧ x.val ≤ 6*i+4 := by simp [plate]

lemma least_square (C : Ring (graph c))
    (hm : ∀ j < C.n, (C.vertex 0).val ≤ (C.vertex j).val) :
    ∃ i < c, C.verts = plate c i := by
  have hn := C.size
  have h0 := C.zero_lt
  have h1 := C.one_lt
  have h2 : 2 < C.n := by omega
  have h4 : C.n-1 < C.n := by omega
  have h3 : C.n-2 < C.n := by omega
  have ha : (graph c).Adj (C.vertex 0) (C.vertex (C.n-1)) := by
    simpa [left] using C.prev h0
  have he (j k : ℕ) (hj : j < C.n) (hk : k < C.n) (hne : j ≠ k) :
      (C.vertex j).val ≠ (C.vertex k).val :=
    fun h => C.ne hj hk hne (Fin.ext h)
  have h12 : (graph c).Adj (C.vertex 1) (C.vertex 2) := by
    have h := C.edge 1 h1
    rwa [show right C.n 1 = 2 by unfold right;split <;> omega] at h
  have h43 : (graph c).Adj (C.vertex (C.n-1)) (C.vertex (C.n-2)) := by
    have h := C.prev h4
    rwa [show left C.n (C.n-1) = C.n-2 by unfold left;split <;> omega] at h
  obtain ⟨i,hi,ha0,hbt⟩ := base_of (C.vertex 0).isLt (not_outer C 0 h0)
    (b:=(C.vertex 1).val) (t:=(C.vertex (C.n-1)).val) C.first_edge ha
    (not_outer C 1 h1) (not_outer C _ h4)
    (lt_of_le_of_ne (hm _ h1) (he _ _ h0 h1 (by omega)))
    (lt_of_le_of_ne (hm _ h4) (he _ _ h0 h4 (by omega))) (he _ _ h1 h4 (by omega))
    (skip_four (z:=(C.vertex 2).val) h12 (not_outer C _ h2)
      (lt_of_le_of_ne (hm _ h2) (he _ _ h0 h2 (by omega))))
    (skip_four (z:=(C.vertex (C.n-2)).val) h43 (not_outer C _ h3)
      (lt_of_le_of_ne (hm _ h3) (he _ _ h0 h3 (by omega))))
  have hb := opposite_of hi (a:=(C.vertex 1).val) (by omega) h12
    (not_outer C _ h2) (by rw [← ha0];exact he _ _ h2 h0 (by omega))
  have ht := opposite_of hi (a:=(C.vertex (C.n-1)).val) (by omega) h43
    (not_outer C _ h3) (by rw [← ha0];exact he _ _ h3 h0 (by omega))
  have hs := C.inj _ h2 _ h3 (Fin.ext (hb.trans ht.symm))
  have hN : C.n=4 := by omega
  rw [show C.n-1=3 by omega] at hbt
  refine ⟨i,hi,?_⟩
  ext x
  rw [on_plate]
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := C.from_mem hx
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  · intro hx
    have : x = C.vertex 0 ∨ x = C.vertex 1 ∨ x = C.vertex 2 ∨ x = C.vertex 3 := by
      simp only [Fin.ext_iff]
      omega
    rcases this with rfl|rfl|rfl|rfl <;> exact C.mem (by omega)

lemma square (C : Ring (graph c)) : ∃ i < c, C.verts = plate c i := by
  obtain ⟨v,hv,hmin⟩ := exists_min_image C.verts Fin.val ⟨_,C.zero_in⟩
  obtain ⟨i,hi,rfl⟩ := C.from_mem hv
  have h := least_square (C.rotate i hi) (by
    intro j hj
    rw [C.rotate_zero hi]
    apply hmin
    rw [← C.rotate_verts hi]
    exact (C.rotate i hi).mem hj)
  rwa [C.rotate_verts hi] at h

end Gap.Chain
