import Edge402
import TriadLower402

/-! Capacity-aware allocation. Distribute the pairs first, then embed each
core into one remaining single slot. This avoids all parity losses. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace Triad402
open Finset SimpleGraph Upper402 V
open Square402 (fibre backward backward_onto backward_bound)
open Fine402 (fits q tau)
variable {r k l : ℕ}

theorem mass (g : Fin l → Fin r) : ∑ u, (fibre g u).card = l := by
  have row (u : Fin r) : (fibre g u).card = ∑ i, if g i = u then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    rfl
  rw [sum_congr rfl (fun u _ => row u),sum_comm]
  simp

theorem fill (c : Fin r → ℕ) (cap : k ≤ ∑ u, c u) :
    ∃ f : Fin k → Fin r, ∀ u, (fibre f u).card ≤ c u := by
  let D := Σ u, Fin (c u)
  have h : Fintype.card (Fin k) ≤ Fintype.card D := by
    simpa [D] using cap
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le h
  let f : Fin k → Fin r := fun i => (d i).1
  let index : Fin k → ℕ := fun i => (d i).2.val
  have same (x y : Σ u, Fin (c u)) (a : x.fst = y.fst) (b : x.snd.val = y.snd.val) :
      x=y := by
    rcases x with ⟨u,i⟩
    rcases y with ⟨v,p⟩
    change u=v at a
    subst v
    have e : i=p := Fin.ext b
    rw [e]
  refine ⟨f,fun u => ?_⟩
  have inj : Set.InjOn index (fibre f u) := by
    intro i hi j hj e
    exact d.injective (same (d i) (d j) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
  have sub : (fibre f u).image index ⊆ range (c u) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    apply mem_range.mpr
    have e : (d i).fst = u := (mem_filter.mp hi).2
    rw [←e]
    exact (d i).snd.isLt
  have hc := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at hc
  exact hc

theorem pack (hr : 5 ≤ r) (hk : r ≤ k) (hl : r ≤ l) (cap : k+2*l ≤ r*(r+2*k-2)) :
    ∃ (f : Fin k → Fin r) (g : Fin l → Fin r),
    Function.Surjective g ∧ Booster402.Capacity f g := by
  let m := r+2*k-2
  let a := m/2
  have hm : k+2*l ≤ r*m := cap
  have hle : m ≤ 2*a+1 := by unfold a;omega
  have bound : l ≤ r*a := by nlinarith [Nat.mul_le_mul_left r hle]
  have pos : 0 < r := by omega
  let g := backward l pos
  let c := fun u => m - 2*(fibre g u).card
  have row (u : Fin r) : c u + 2*(fibre g u).card = m := by
    have h : (fibre g u).card ≤ a := backward_bound pos u (by omega)
    unfold c
    unfold a at h
    omega
  have d := sum_congr (s₁:=univ) rfl (fun u _ => row u)
  simp only [two_mul,sum_add_distrib,mass,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at d
  obtain ⟨f,h⟩ := fill (k:=k) c (by omega)
  refine ⟨f,g,backward_onto pos hl,?_⟩
  intro u
  have a₁ := row u
  have a₂ := h u
  have m' : m+2=r+2*k := Nat.sub_add_cancel (by omega)
  omega

def mark {n : ℕ} (h : 2 ≤ n) (t : Bool) : Fin n := if t then ⟨1,h⟩ else ⟨0,by omega⟩

theorem mark_inj {n : ℕ} (h : 2 ≤ n) : Function.Injective (mark h) := by
  intro a b e
  have := congrArg Fin.val e
  cases a <;> cases b <;> simp_all [mark]

theorem tune {n : ℕ} (hn : 50000 ≤ n) (he : (q n+3)%4 = 2*n%4) (fit : fits n) :
    ∃ r k l : ℕ, 5 ≤ r ∧ r ≤ k ∧ r ≤ l ∧ k+2*l ≤ r*(r+2*k-2) ∧
      n = r+3*k+2*l+5 ∧ q n+3 = 6*r+2*k+6 := by
  let s := tau n
  have large : 1000 ≤ q n := Nat.le_sqrt.mpr (by omega)
  have near : 10*s ≤ q n+5 ∧ q n ≤ 10*s+4 := by unfold s tau;omega
  have top : n + 5*s^2 ≤ s*q n + 7 := fit
  have sq : q n ^ 2 ≤ 20*n := Nat.sqrt_le' _
  let r := s-1
  let k := (q n + 3 - 6*s)/2
  let l := (n-(r+3*k+5))/2
  have r1 : r+1=s := by unfold r;omega
  have hp : 6*r+2*k+6=q n+3 := by unfold k;omega
  have hk : r ≤ k := by omega
  have hi : 3*r+3*k+5 ≤ n := by nlinarith only [near.1,r1,hp,sq,Nat.mul_le_mul_left (q n) large]
  have cnt : n = r+3*k+2*l+5 := by unfold l;omega
  have m : r+2*k-2+2=r+2*k := by omega
  have cap : k+2*l ≤ r*(r+2*k-2) := by
    rw [←r1] at top
    nlinarith only [top,congrArg (fun x => r*x) m,congrArg (fun x => r*x) hp,cnt,hp]
  exact ⟨r,k,l,by omega,hk,by omega,cap,cnt,hp.symm⟩

#print axioms mass
#print axioms fill
#print axioms pack
#print axioms mark_inj
#print axioms tune
end Triad402
