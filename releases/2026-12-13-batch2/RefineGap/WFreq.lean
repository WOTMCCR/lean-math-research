module
public import WPairs

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


def bit (v u : PointSet n) := if v = u then 1 else 0
def hit (v : PointSet n) (T : Finset (PointSet n)) := if v ∈ T then 1 else 0

lemma two (v : PointSet n) {a b : PointSet n} (h : a ≠ b) :
    hit v {a,b} = bit v a + bit v b := by
  by_cases ha : v = a
  · subst v; simp [hit,bit,h]
  · simp [hit,bit,ha]

def triPay (v : PointSet n) (ij : IJ n) :=
  bit v (base ij) + bit v (mid ij) + bit v (top ij)

lemma tri_sum (v : PointSet n) (ij : IJ n) :
    (∑ c : Cell, hit v (tri ij c)) = 2*triPay v ij := by
  have h₁ : base ij ≠ mid ij := by simp [base,mid]
  have h₂ : base ij ≠ top ij := by simp [base,top]
  have h₃ : mid ij ≠ top ij := by simp [mid,top]
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_unique]
  change hit v {base ij,top ij} + hit v {base ij,mid ij} + hit v {mid ij,top ij} = _
  rw [two _ h₂,two _ h₁,two _ h₃,triPay]
  omega

lemma switch_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : PointSet n) (ij : IJ n) :
    (∑ ab : Bool × Bool, hit v (entry G (ij,.inr ab))) =
      bit v (.inl ij.1) + bit v (.inl ij.2) + 2*triPay v ij := by
  have h₁ : base ij ≠ mid ij := by simp [base,mid]
  have h₂ : base ij ≠ top ij := by simp [base,top]
  have h₃ : mid ij ≠ top ij := by simp [mid,top]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  by_cases h : ij.1 ≠ ij.2 ∧ ¬G.Adj ij.1 ij.2
  · have hn : (Sum.inl ij.1 : PointSet n) ≠ .inl ij.2 := by simp [h.1]
    simp only [entry,ite_eq_left h,ite_true,Bool.false_eq_true,ite_false,tri]
    rw [two _ hn,two _ h₁,two _ h₂,two _ h₃,triPay]
    omega
  · have ha : (Sum.inl ij.1 : PointSet n) ≠ base ij := by simp [base]
    have hb : (Sum.inl ij.2 : PointSet n) ≠ base ij := by simp [base]
    simp only [entry,ite_eq_right h,ite_true,Bool.false_eq_true,ite_false,tri,two _ h₃]
    rw [two _ ha,two _ hb,triPay]
    omega

lemma group_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    (v : PointSet n) (ij : IJ n) :
    (∑ r : Subrow n, hit v (entry G (ij,r))) =
      bit v (.inl ij.1) + bit v (.inl ij.2) + 2*n*triPay v ij := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,switch_sum]
  have h (q : Fin (n-1)) : (∑ c : Cell, hit v (entry G (ij,.inl (q,c)))) = 2*triPay v ij :=
    tri_sum v ij
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have eq : 2*n*triPay v ij = (n-1)*(2*triPay v ij) + 2*triPay v ij := by
    rw [Nat.mul_comm 2 n,Nat.mul_assoc]
    exact congrArg (fun a => a*(2*triPay v ij)) (show n = n-1+1 by omega) |>.trans
      (Nat.succ_mul _ _)
  rw [eq]
  omega

lemma regular (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (v : PointSet n) :
    (∑ r, hit v (entry G r)) = 2*n := by
  rw [Fintype.sum_prod_type]
  simp only [group_sum G hn]
  cases v with
  | inl i =>
    have hh (ij : IJ n) : triPay (.inl i) ij = 0 := by simp [triPay,bit,base,mid,top]
    simp only [hh,Nat.mul_zero,Nat.add_zero]
    rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp [bit,Finset.sum_ite_eq,two_mul]
  | inr z =>
    rcases z with ⟨a,c⟩
    have hh (ij : IJ n) : triPay (.inr (a,c)) ij = if a = ij then 1 else 0 := by
      rcases c with (b|⟨⟩)
      · cases b <;> simp [triPay,bit,base,mid,top]
      · simp [triPay,bit,base,mid,top]
    simp only [hh]
    simp [bit]

end WG
