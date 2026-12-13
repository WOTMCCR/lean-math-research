import Cutoff402
import Booster402
import Mathlib.Tactic.IntervalCases

/-!
No-leaf graphs of each order n ≥ 500 attaining the integer optimum within
at most one. The objective is γ₂ minus the full right hand side in WOWII 402.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
namespace Booster402
open Finset SimpleGraph Upper402 Square402
variable {r k l m a : ℕ}

theorem packed (hr : 0 < r) (ha : a ≤ 2*r) (hk : k+1 = 2*r+a)
    (hm : 2*m+4 = r+2*k) (hl : l + a/2 ≤ r*m) :
    Capacity (twice k hr) (backward l hr) := by
  intro u
  by_cases e : a ≤ 2*u.val+1
  · have h₁ := twice_bound (k:=k) (m:=1) hr u (by omega)
    have h₂ := backward_bound (l:=l) (m:=m) hr u (by omega)
    omega
  · have h₁ := twice_bound (k:=k) (m:=2) hr u (by omega)
    have hb : l ≤ r*(m-1)+u.rev.val := by
      have hh : 1 ≤ m := by omega
      rw [Nat.mul_sub, Nat.mul_one]
      have he : u.rev.val = r - (u.val+1) := rfl
      omega
    have h₂ := backward_bound hr u hb
    omega


theorem tune {n : ℕ} (hn : 500 ≤ n) :
    ∃ r k l m a : ℕ, 5 ≤ r ∧ 2 ≤ k ∧ a ≤ 2*r ∧ k+1 = 2*r+a ∧
      r ≤ l ∧ l + a/2 ≤ r*m ∧ 2*m+4 = r+2*k ∧
      r+3*k+2*l+3 = n ∧ 6*r+2*k+6 ≤ Nat.sqrt (20*n)+7 := by
  let s := Nat.sqrt (n/5)
  let r := 2*(s/2)
  have hs : 10 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hr : 10 ≤ r := by unfold r;omega
  have hr' : r ≤ s ∧ s+1 ≤ r+2 ∧ r%2 = 0 := by unfold r;omega
  have lo : 5*r^2 ≤ n := by
    have h : s^2 ≤ n/5 := Nat.sqrt_le' _
    have hl : 5*s^2 ≤ n := by omega
    nlinarith [hr'.1]
  have hi : n < 5*(r+2)^2 := by
    have h : n/5 < (s+1)^2 := Nat.lt_succ_sqrt' _
    have hu : n < 5*(s+1)^2 := by omega
    nlinarith [hr'.2.1]
  let P := fun a : ℕ => a ≤ 11 ∧ a%2 = n%2 ∧
    n ≤ 5*r^2+r+(2*r+2)*a
  have ex : ∃ a, P a := by
    by_cases e : 10%2=n%2
    · exact ⟨10,by decide,e,by nlinarith⟩
    · exact ⟨11,by decide,by omega,by nlinarith⟩
  let a := Nat.find ex
  obtain ⟨ha,hpar,hcap⟩ : P a := Nat.find_spec ex
  let k := 2*r+a-1
  let m := (r+2*k-4)/2
  let l := (n-(r+3*k+3))/2
  have hk : k+1 = 2*r+a := by unfold k;omega
  have hm : 2*m+4 = r+2*k := by unfold m;omega
  have bound : 3*r+3*k+3 ≤ n := by nlinarith [Nat.mul_le_mul_left r hr]
  have cnt : r+3*k+2*l+3 = n := by unfold l;omega
  have fits : l+a/2 ≤ r*m := by
    have p : 2*(a/2) ≤ a := by omega
    nlinarith [congrArg (fun x => r*x) hm,congrArg (fun x => r*x) hk]
  have cost : 6*r+2*k+6 ≤ Nat.sqrt (20*n)+7 := by
    by_cases h : a ≤ 1
    · have q : 10*r ≤ Nat.sqrt (20*n) := Nat.le_sqrt'.mpr (by nlinarith)
      omega
    have min : ¬ P (a-2) := Nat.find_min ex (show a-2 < a by omega)
    have prev : 5*r^2+r+(2*r+2)*(a-2) < n := by
      by_contra! e
      exact min ⟨by omega,by omega,e⟩
    have ha' : 2 ≤ a := by omega
    have bb : 5*r^2+2*r*a+2*a ≤ n+3*r+3 := by
      have e : (2*r+2)*(a-2)+(2*r+2)*2 = (2*r+2)*a := by
        rw [← Nat.mul_add,Nat.sub_add_cancel ha']
      nlinarith
    have aa : 4*a^2+69 ≤ 52*a := by
      interval_cases a <;> decide
    have q : 10*r+2*a-3 ≤ Nat.sqrt (20*n) := by
      apply Nat.le_sqrt'.mpr
      have e : 10*r+2*a-3+3=10*r+2*a := by omega
      have ee := congrArg (fun x : ℕ => x^2) e
      nlinarith
    omega
  exact ⟨r,k,l,m,a,by omega,by omega,by omega,hk,by unfold l;omega,fits,hm,cnt,cost⟩

theorem near {n : ℕ} (hn : 500 ≤ n) :
    ∃ (r k l : ℕ) (f : Fin k → Fin r) (g : Fin l → Fin r) (i : Fin k),
      Fintype.card (W r k l) = n ∧ (graph f g i).Connected ∧ (graph f g i).minDegree = 2 ∧
      (I (graph f g i)).card = 0 ∧ (X (graph f g i)).card = 0 ∧
      2*n + 4*rhs (graph f g i) ≤ 4*(graph f g i).kDominationNumber 2 +
        Nat.sqrt (20*n) + 7 := by
  obtain ⟨r,k,l,m,a,hr,hk,ha,hk',hl,hfit,hm,he,cost⟩ := tune hn
  have hp : 0 < r := by omega
  let f := twice k hp
  let g := backward l hp
  let i : Fin k := ⟨0,by omega⟩
  have cap : Capacity f g := packed hp ha hk' hm hfit
  have sg : Function.Surjective g := backward_onto hp hl
  refine ⟨r,k,l,f,g,i,(order r k l).trans he,connected f g i hr,minimum f g i hr sg,
    low f g i hr sg,exceptional f g i hr cap,?_⟩
  have b := lower f g i hr hk sg
  have t : (graph f g i).totalDominationNumber ≤ r+1 := Nat.sInf_le ⟨_,total_set f g i hr⟩
  rw [rhs,low f g i hr sg,exceptional f g i hr cap]
  omega

theorem within_one {n : ℕ} (hn : 500 ≤ n) :
    ∃ (r k l : ℕ) (f : Fin k → Fin r) (g : Fin l → Fin r) (i : Fin k),
      Fintype.card (W r k l) = n ∧ (graph f g i).Connected ∧ (graph f g i).minDegree = 2 ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (J : SimpleGraph α) [DecidableRel J.Adj],
        Fintype.card α = n → J.Connected → 2 ≤ J.minDegree →
        J.kDominationNumber 2 + rhs (graph f g i) ≤
          (graph f g i).kDominationNumber 2 + rhs J + 1 := by
  obtain ⟨r,k,l,f,g,i,he,hc,hδ,_,_,bound⟩ := near hn
  refine ⟨r,k,l,f,g,i,he,hc,hδ,?_⟩
  intro α _ _ J _ hn' hj hmin
  have h := Cutoff402.upper J hj (by omega) hmin
  rw [hn'] at h
  omega

#print axioms packed
#print axioms tune
#print axioms near
#print axioms within_one
end Booster402
