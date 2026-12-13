module
public import GapShape

@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph
variable {c : ℕ}
variable {D : Finset (V c)}

/-- At most one row entry outside a specified part is possible. If the
vertex is not selected, two distinct selected neighbors force a hit. -/
lemma row_hit (h : (graph c).IsKDominating 2 D)
    {x : ℕ} (hx : x < 6*c+2) (z : ℕ) (K : Finset ℕ)
    (hk : ∀ y ∈ row c x, y = z ∨ y ∈ K) :
    x ∈ D.image Fin.val ∨ ∃ y ∈ K, y ∈ D.image Fin.val := by
  let v : V c := ⟨x,hx⟩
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

lemma force (h : (graph c).IsKDominating 2 D) {x z : ℕ}
    (hx : x < 6*c+2) (hk : row c x = {z}) :
    hit (D.image Fin.val) x = 1 := by
  have hm := row_hit h hx z ∅ (by simp [hk])
  simp only [notMem_empty,false_and,exists_false,or_false] at hm
  simp [hit,hm]

lemma triple (h : (graph c).IsKDominating 2 D) {x a b : ℕ} (hx : x < 6*c+2)
    (z : ℕ) (hk : ∀ y ∈ row c x, y = z ∨ y = a ∨ y = b) :
    1 ≤ hit (D.image Fin.val) x + hit (D.image Fin.val) a + hit (D.image Fin.val) b := by
  have hm := row_hit h hx z {a,b} (by simpa using hk)
  rcases hm with hm|⟨y,hy,hm⟩
  · simp [hit,hm]; omega
  rcases mem_insert.mp hy with rfl|hy
  · simp [hit,hm];omega
  have := mem_singleton.mp hy
  subst y
  simp [hit,hm]

lemma tile (h : (graph c).IsKDominating 2 D) (i : ℕ) (hi : i < c) :
    let f := hit (D.image Fin.val)
    4 ≤ f (6*i+1)+f (6*i+2)+f (6*i+3)+f (6*i+4)+f (6*i+5)+f (6*i+6) := by
  have h1 := triple h (x:=6*i+1) (a:=6*i+2) (b:=6*i+4) (by omega)
    (6*i-3) (by rw [form1 hi];simp only [mem_insert,mem_singleton];tauto)
  have h2 := triple h (x:=6*i+2) (a:=6*i+1) (b:=6*i+3) (by omega)
    (6*i+5) (by rw [form2 hi];simp only [mem_insert,mem_singleton];tauto)
  have h3 := triple h (x:=6*i+3) (a:=6*i+2) (b:=6*i+4) (by omega)
    (6*(i+1)+1) (by rw [form3 hi];simp only [mem_insert,mem_singleton];tauto)
  have h4 := triple h (x:=6*i+4) (a:=6*i+1) (b:=6*i+3) (by omega)
    (6*i+6) (by rw [form4 hi];simp only [mem_insert,mem_singleton];tauto)
  have h5 := force h (by omega) (form5 hi)
  have h6 := force h (by omega) (form6 hi)
  dsimp only
  omega

lemma lower (c : ℕ) : 4*c+2 ≤ (graph c).kDominationNumber 2 := by
  have he : {k | ∃ D : Finset (V c), (graph c).IsKDominating 2 D ∧ D.card = k}.Nonempty :=
    ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,hcard⟩ := Nat.sInf_mem he
  let U := D.image Fin.val
  have htot : ∑ i ∈ range (6*c+2), hit U i = D.card := by
    have hu : U ⊆ range (6*c+2) := by
      intro j hj
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr v.isLt
    simp only [hit,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hu,Nat.cast_id]
    exact card_image_of_injective _ Fin.val_injective
  have h0 : hit U 0 = 1 := force hD (by omega) (initial c)
  have hl : hit U (6*c+1) = 1 := force hD (by omega) (terminal c)
  have hh (n : ℕ) (hn : n ≤ c) : 1 + 4*n ≤ ∑ i ∈ range (6*n+1), hit U i := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [show 6*(n+1)+1 = 6*n+1+1+1+1+1+1+1 by omega]
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
      have hp := ih (by omega)
      have ht := tile hD n hn
      dsimp only at ht
      unfold U at *
      omega
  have h1 := hh c le_rfl
  change D.card = (graph c).kDominationNumber 2 at hcard
  rw [sum_range_succ] at htot
  omega

lemma complete (c : ℕ) :
    (graph c).Connected ∧ (graph c).edgeFinset.card = 7*c+1 ∧
    (graph c).kDominationNumber 2 = 4*c+2 ∧
    (graph c).annihilationNumber = (11*c+5)/3 ∧
    (graph c).kDominationNumber 2 = (graph c).annihilationNumber + 1 + c/3 := by
  have he : Fintype.card (V c) = 6*c+2 := Fintype.card_fin _
  have h := upper (connected c) (by omega)
  rw [edges,he] at h
  have := lower c
  have := ann c
  exact ⟨connected c,edges c,by omega,by omega,by omega⟩

end Gap.Chain
