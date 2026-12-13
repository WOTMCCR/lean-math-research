module
public import GapEdges

@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph
variable {c : ℕ}

lemma connected (c : ℕ) : (graph c).Connected := by
  let z : V c := ⟨0,by omega⟩
  refine (graph c).connected_iff_exists_forall_reachable.mpr ⟨z,?_⟩
  intro v
  generalize hv : v.val = k
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases h0 : v.val = 0
    · have hvz : v = z := Fin.ext h0
      rw [hvz]
    obtain ⟨y,hy,hl⟩ : ∃ y ∈ row c v.val, y < v.val := by
      have go (a : ℕ) (ha : a < 6*c+2) (hn : a ≠ 0) : ∃ y ∈ row c a, y < a := by
        rcases index ha with rfl|rfl|⟨i,hi,rfl|rfl|rfl|rfl|rfl|rfl⟩
        · omega
        · exact ⟨6*c-3,by rw [terminal];simp,by omega⟩
        · rw [form1 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [form2 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [form3 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [form4 hi];exact ⟨_,mem_insert_self _ _,by omega⟩
        · rw [form5 hi];exact ⟨_,mem_singleton_self _,by omega⟩
        · rw [form6 hi];exact ⟨_,mem_singleton_self _,by omega⟩
      exact go v.val v.isLt h0
    let w : V c := ⟨y,hl.trans v.isLt⟩
    have ha : (graph c).Adj v w := hy
    exact (ih w.val (hl.trans_eq hv) w rfl).trans ha.symm.reachable

def hit (U : Finset ℕ) (x : ℕ) : ℕ := if x ∈ U then 1 else 0

lemma blocks (f : ℕ → ℕ) (b : ℕ) (h :
    ∀ i < c, f (6*i+1)+f (6*i+2)+f (6*i+3)+f (6*i+4)+f (6*i+5)+f (6*i+6) = b) :
    ∑ i ∈ range (6*c+2), f i = f 0 + c*b + f (6*c+1) := by
  have hh (n : ℕ) (hn : n ≤ c) : ∑ i ∈ range (6*n+1), f i = f 0 + n*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 6*(n+1)+1 = 6*n+1+1+1+1+1+1+1 by omega]
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        sum_range_succ,ih (by omega),Nat.succ_mul n b]
      have := h n hn
      omega
  rw [sum_range_succ,hh c le_rfl]

lemma leaves_card (c : ℕ) : (leaves (graph c)).card = 2*c+2 := by
  let f := fun i => if outer c i then 1 else 0
  have hf (i : ℕ) (hi : i < c) :
      f (6*i+1)+f (6*i+2)+f (6*i+3)+f (6*i+4)+f (6*i+5)+f (6*i+6) = 2 := by
    have h₁ : ¬ outer c (6*i+1) := by unfold outer;omega
    have h₂ : ¬ outer c (6*i+2) := by unfold outer;omega
    have h₃ : ¬ outer c (6*i+3) := by unfold outer;omega
    have h₄ : ¬ outer c (6*i+4) := by unfold outer;omega
    have h₅ : outer c (6*i+5) := by unfold outer;omega
    have h₆ : outer c (6*i+6) := by unfold outer;omega
    simp [f,h₁,h₂,h₃,h₄,h₅,h₆]
  have he : (leaves (graph c)).card = ∑ v : V c, f v.val := by
    unfold leaves
    simp [degree,f,sum_boole]
  rw [he,Fin.sum_univ_eq_sum_range,blocks f 2 hf]
  have hz : f 0 = 1 := by simp [f,outer]
  have ht : f (6*c+1) = 1 := by simp [f,outer]
  omega

lemma edges (c : ℕ) : (graph c).edgeFinset.card = 7*c+1 := by
  have h (v : V c) (_ : v ∈ univ) :
      (graph c).degree v + 2*(if (graph c).degree v = 1 then 1 else 0) = 3 := by
    rw [degree]
    split <;> simp
  have hs := sum_congr rfl h
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,card_univ,smul_eq_mul,
    sum_degrees_eq_twice_card_edges] at hs
  have ht : Fintype.card (V c) = 6*c+2 := Fintype.card_fin _
  have hl := leaves_card c
  unfold leaves at hl
  simp only [Nat.cast_id] at hs
  omega

lemma bag (s : Multiset ℕ) (h : ∀ d ∈ s, d = 1 ∨ d = 3) :
    3*s.card ≤ s.sum + 2*s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have hd := h d (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split <;> omega

lemma ann (c : ℕ) : 3*(graph c).annihilationNumber ≤ 11*c+5 := by
  have hcount : (degreeMultiset (graph c)).count 1 = (leaves (graph c)).card := by
    unfold degreeMultiset leaves
    rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
    congr 1; ext v; simp [eq_comm]
  have ha : (graph c).annihilationNumber ≤ (11*c+5)/3 := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨hm,hb⟩ := mem_filter.mp hs
    have hsub := Finset.mem_Iic.mp hm
    have hc := Multiset.count_le_of_le 1 hsub
    rw [hcount,leaves_card] at hc
    change s.sum ≤ (graph c).edgeFinset.card at hb
    rw [edges] at hb
    have hp (d : ℕ) (hd : d ∈ s) : d = 1 ∨ d = 3 := by
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hd)
      rw [degree]
      split <;> simp
    have := bag s hp
    omega
  omega

end Gap.Chain
