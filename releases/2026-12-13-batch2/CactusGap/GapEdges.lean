module
public import GapTiles
@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph
variable {c : ℕ}

lemma first_prev {i : ℕ} (hi : i ≤ c) : 6*i-3 ∈ row c (6*i+1) := by
  rcases lt_or_eq_of_le hi with h|rfl
  · rw [form1 h];exact mem_insert_self _ _
  · rw [terminal];exact mem_singleton_self _

lemma prev_first {i : ℕ} (hi : i ≤ c) : 6*i+1 ∈ row c (6*i-3) := by
  cases i with
  | zero => simp [initial]
  | succ i =>
    rw [show 6*(i+1)-3 = 6*i+3 by omega,form3 (show i < c by omega)]
    simp

lemma row_symm {x y : ℕ} (hx : x < 6*c+2) (h : y ∈ row c x) : x ∈ row c y := by
  rcases index hx with rfl|rfl|⟨i,hi,rfl|rfl|rfl|rfl|rfl|rfl⟩
  · rw [initial,mem_singleton] at h
    subst y
    exact first_prev (i:=0) (Nat.zero_le c)
  · rw [terminal,mem_singleton] at h
    subst y
    exact prev_first le_rfl
  · simp only [form1 hi,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact prev_first hi.le
    · simp [form2 hi]
    · simp [form4 hi]
  · simp only [form2 hi,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simp [form1 hi]
    · simp [form3 hi]
    · simp [form5 hi]
  · simp only [form3 hi,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simp [form2 hi]
    · simp [form4 hi]
    · have hq := first_prev (i:=i+1) (c:=c) hi
      rwa [show 6*(i+1)-3 = 6*i+3 by omega] at hq
  · simp only [form4 hi,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simp [form1 hi]
    · simp [form3 hi]
    · simp [form6 hi]
  · simp only [form5 hi,mem_singleton] at h
    subst y
    simp [form2 hi]
  · simp only [form6 hi,mem_singleton] at h
    subst y
    simp [form4 hi]

lemma row_bound {x y : ℕ} (hx : x < 6*c+2) (h : y ∈ row c x) :
    y < 6*c+2 ∧ x ≠ y := by
  rcases index hx with rfl|rfl|⟨i,hi,rfl|rfl|rfl|rfl|rfl|rfl⟩
  · rw [initial,mem_singleton] at h;omega
  · rw [terminal,mem_singleton] at h;omega
  · simp only [form1 hi,mem_insert,mem_singleton] at h;omega
  · simp only [form2 hi,mem_insert,mem_singleton] at h;omega
  · simp only [form3 hi,mem_insert,mem_singleton] at h;omega
  · simp only [form4 hi,mem_insert,mem_singleton] at h;omega
  · simp only [form5 hi,mem_singleton] at h;omega
  · simp only [form6 hi,mem_singleton] at h;omega

lemma row_card {x : ℕ} (hx : x < 6*c+2) : (row c x).card = if outer c x then 1 else 3 := by
  have h3 (a b d : ℕ) (h₁ : a < b) (h₂ : b < d) : ({a,b,d} : Finset ℕ).card = 3 := by
    simp [h₁.ne,h₂.ne,(h₁.trans h₂).ne]
  rcases index hx with rfl|rfl|⟨i,hi,rfl|rfl|rfl|rfl|rfl|rfl⟩
  · simp [initial,outer]
  · simp [terminal,outer]
  · rw [form1 hi,ite_eq_right (show ¬ outer c (6*i+1) by unfold outer;omega)]
    exact h3 _ _ _ (by omega) (by omega)
  · rw [form2 hi,ite_eq_right (show ¬ outer c (6*i+2) by unfold outer;omega)]
    exact h3 _ _ _ (by omega) (by omega)
  · rw [form3 hi,ite_eq_right (show ¬ outer c (6*i+3) by unfold outer;omega)]
    exact h3 _ _ _ (by omega) (by omega)
  · rw [form4 hi,ite_eq_right (show ¬ outer c (6*i+4) by unfold outer;omega)]
    exact h3 _ _ _ (by omega) (by omega)
  · rw [form5 hi,ite_eq_left (show outer c (6*i+5) by unfold outer;omega),card_singleton]
  · rw [form6 hi,ite_eq_left (show outer c (6*i+6) by unfold outer;omega),card_singleton]

def graph (c : ℕ) : SimpleGraph (V c) where
  Adj x y := y.val ∈ row c x.val
  symm := ⟨fun x _ a => row_symm x.isLt a⟩
  loopless := ⟨fun x h => (row_bound x.isLt h).2 rfl⟩

instance (c : ℕ) : DecidableRel (graph c).Adj := fun _ _ => by unfold graph;dsimp;infer_instance

lemma degree (v : V c) : (graph c).degree v = if outer c v.val then 1 else 3 := by
  have he : ((graph c).neighborFinset v).image Fin.val = row c v.val := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_neighborFinset _ _ _).mp hx
    · intro hy
      exact mem_image.mpr ⟨⟨y,(row_bound v.isLt hy).1⟩,(mem_neighborFinset _ _ _).mpr hy,rfl⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,card_neighborFinset_eq_degree,row_card v.isLt] at hc
  exact hc

end Gap.Chain
