module
public import ERows

@[expose] public section
namespace Gap.Tip
open Finset SimpleGraph
variable {c t : ℕ}

open Chain (hit)
variable {D : Finset (V c t)}

/-- At most one row entry outside a specified part is possible. If the
vertex is not selected, two distinct selected neighbors force a hit. -/
lemma row_hit (h : (graph c t).IsKDominating 2 D)
    {x : ℕ} (hx : x < 6*c+4+t) (z : ℕ) (K : Finset ℕ)
    (hk : ∀ y ∈ row c t x, y = z ∨ y ∈ K) :
    x ∈ D.image Fin.val ∨ ∃ y ∈ K, y ∈ D.image Fin.val := by
  let v : V c t := ⟨x,hx⟩
  by_cases hv : v ∈ D
  · exact .inl (mem_image.mpr ⟨v,hv,rfl⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (h v hv)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
  right
  rcases hk a.val h₂ with h₅|h₅
  · rcases hk b.val h₄ with h₆|h₆
    · exact (hab (Fin.ext (h₅.trans h₆.symm))).elim
    · exact ⟨b.val,h₆,mem_image_of_mem _ h₃⟩
  exact ⟨a.val,h₅,mem_image_of_mem _ h₁⟩

lemma force (h : (graph c t).IsKDominating 2 D) {x z : ℕ}
    (hx : x < 6*c+4+t) (hk : row c t x = {z}) :
    hit (D.image Fin.val) x = 1 := by
  have hm := row_hit h hx z ∅ (by simp [hk])
  simp only [notMem_empty,false_and,exists_false,or_false] at hm
  simp [hit,hm]

lemma triple (h : (graph c t).IsKDominating 2 D) {x a b : ℕ} (hx : x < 6*c+4+t)
    (z : ℕ) (hk : ∀ y ∈ row c t x, y = z ∨ y = a ∨ y = b) :
    1 ≤ hit (D.image Fin.val) x + hit (D.image Fin.val) a + hit (D.image Fin.val) b := by
  have hm := row_hit h hx z {a,b} (by simpa using hk)
  rcases hm with hm|⟨y,hy,hm⟩
  · simp [hit,hm]; omega
  rcases mem_insert.mp hy with rfl|hy
  · simp [hit,hm];omega
  have := mem_singleton.mp hy
  subst y
  simp [hit,hm]

lemma tile (h : (graph c t).IsKDominating 2 D) (i : ℕ) (hi : i < c) :
    let f := hit (D.image Fin.val)
    4 ≤ f (6*i+1)+f (6*i+2)+f (6*i+3)+f (6*i+4)+f (6*i+5)+f (6*i+6) := by
  have h1 := triple h (x:=6*i+1) (a:=6*i+2) (b:=6*i+4) (by omega)
    (6*i-3) (by rw [old t (by omega) (by omega),Chain.form1 hi];simp only [mem_insert,mem_singleton];tauto)
  have h2 := triple h (x:=6*i+2) (a:=6*i+1) (b:=6*i+3) (by omega)
    (6*i+5) (by rw [old t (by omega) (by omega),Chain.form2 hi];simp only [mem_insert,mem_singleton];tauto)
  have h3 := triple h (x:=6*i+3) (a:=6*i+2) (b:=6*i+4) (by omega)
    (6*(i+1)+1) (by rw [old t (by omega) (by omega),Chain.form3 hi];simp only [mem_insert,mem_singleton];tauto)
  have h4 := triple h (x:=6*i+4) (a:=6*i+1) (b:=6*i+3) (by omega)
    (6*i+6) (by rw [old t (by omega) (by omega),Chain.form4 hi];simp only [mem_insert,mem_singleton];tauto)
  have h5 := force h (x:=6*i+5) (z:=6*i+2) (by omega) (by rw [old t (by omega) (by omega),Chain.form5 hi])
  have h6 := force h (x:=6*i+6) (z:=6*i+4) (by omega) (by rw [old t (by omega) (by omega),Chain.form6 hi])
  dsimp only
  omega

lemma hub_cost (h : (graph c t).IsKDominating 2 D) :
    let f := hit (D.image Fin.val)
    2 ≤ f 0 + f (6*c+2) + f (6*c+3) := by
  have he : row c t (6*c+2) = {0,6*c+3} := by rw [ext_row le_rfl,ite_eq_left rfl]
  have hf : row c t (6*c+3) = {0,6*c+2} := by
    rw [ext_row (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  have h₁ := row_hit h (x:=6*c+2) (by omega) (6*c+3) {0}
    (by rw [he];simp only [mem_insert,mem_singleton];tauto)
  have h₂ := row_hit h (x:=6*c+3) (by omega) (6*c+2) {0}
    (by rw [hf];simp only [mem_insert,mem_singleton];tauto)
  have h₃ := row_hit h (x:=6*c+2) (by omega) 0 {6*c+3}
    (by rw [he];simp only [mem_insert,mem_singleton];tauto)
  simp only [mem_singleton,exists_eq_left] at h₁ h₂ h₃
  dsimp only [hit]
  split_ifs <;> first | decide | tauto

lemma old_tail_cost (hD : (graph c t).IsKDominating 2 D) :
    hit (D.image Fin.val) 0 + 4*c + 1 ≤ ∑ i ∈ range (6*c+2), hit (D.image Fin.val) i := by
  let U := D.image Fin.val
  have hl : hit U (6*c+1) = 1 := force hD (z:=6*c-3) (by omega)
    (by rw [old t (by omega) (by omega),Chain.terminal])
  have hh (n : ℕ) (hn : n ≤ c) : hit U 0 + 4*n ≤ ∑ i ∈ range (6*n+1), hit U i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 6*(n+1)+1 = 6*n+1+1+1+1+1+1+1 by omega]
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
      have hp := ih (by omega)
      have ht := tile hD n hn
      dsimp only at ht
      unfold U at *
      omega
  have h1 := hh c le_rfl
  change hit U 0 + _ + 1 ≤ ∑ i ∈ range (6*c+2), hit U i
  rw [sum_range_succ,hl]
  omega

end Gap.Tip
