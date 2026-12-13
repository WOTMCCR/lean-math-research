import Scarcity

/-! Separation of the possible co-factors m for an exceptional prime.
This argument uses only integer inequalities. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4500000
namespace PowerBound

structure Window (p m : ℕ) : Prop where
  floor : p = Nat.sqrt (2*m^2)
  below : p^2 < 2*m^2
  scarcity : (2*m^2-p^2)^27 < 2^40*m^26

def Rare (m : ℕ) : Prop :=
  let r := 2*m^2-(Nat.sqrt (2*m^2))^2
  0<r ∧ r^27 < 2^40*m^26

instance (m : ℕ) : Decidable (Rare m) := by unfold Rare;infer_instance

theorem Window.rare {p m : ℕ} (h : Window p m) : Rare m := by
  unfold Rare
  rw [←h.floor]
  exact ⟨Nat.sub_pos_of_lt h.below,h.scarcity⟩

theorem Exception.rare {p m : ℕ} (h : Exception p m) : Rare m :=
  Window.rare (p:=p) ⟨h.floor,h.below,h.scarcity⟩

namespace Rare
variable {m n d p q r h e : ℕ}

theorem pos (he : Rare m) : 0<m := by
  by_contra! v
  rw [show m=0 by omega] at he
  exact (by decide : ¬Rare 0) he

theorem window (he : Rare m) : ∃ p, Window p m := by
  exact ⟨_,rfl,Nat.lt_of_sub_pos he.1,he.2⟩

theorem irr (hd : 0<d) : e^2 ≠ 2*d^2 := by
  intro eq
  obtain ⟨x,y,cp,hx,hy⟩ := Nat.exists_coprime e d
  have gp : 0<Nat.gcd e d := Nat.gcd_pos_of_pos_right _ hd
  have f : x^2=2*y^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos gp 2)
    nlinarith only [eq,congrArg (·^2) hx,congrArg (·^2) hy]
  have ex : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (by rw [f];exact Nat.dvd_mul_right _ _)
  have ey : 2 ∣ y := by
    obtain ⟨k,hk⟩ := ex
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    refine ⟨k^2,?_⟩
    rw [hk] at f
    nlinarith only [f]
  have c := Nat.dvd_gcd ex ey
  rw [cp.gcd_eq_one] at c
  exact Nat.prime_two.not_dvd_one c

theorem low_slope (hp : p^2+r=2*m^2) (hm : 0<m) (_hd : 0<d)
    (hq : (p+e)^2+h=2*(m+d)^2) (slope : e^2<2*d^2) :
    m+d ≤ h*d := by
  have first : (p*e)^2+2*m^2 ≤ (2*m*d)^2 := by
    have ht : e^2+1≤2*d^2 := slope
    nlinarith only [Nat.mul_le_mul_left (2*m^2) ht,
      Nat.mul_le_mul_right (e^2) (show p^2≤2*m^2 by omega)]
  have le : p*e ≤ 2*m*d := by
    by_contra! v
    have := Nat.pow_lt_pow_left v (show 2≠0 by decide)
    omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le le
  have enough : m≤2*w*d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*m by omega)
    nlinarith only [first,congrArg (·^2) hw,congrArg (· * w) hw,Nat.zero_le (w^2)]
  have h1 : 2*w+1 ≤ h := by nlinarith only [hp,hq,hw,slope,Nat.zero_le r]
  nlinarith only [enough,Nat.mul_le_mul_right d h1,Nat.zero_le (h*d)]

theorem high_slope (hp : p^2+r=2*m^2) (hr : 0<r) (hd : 0<d)
    (hq : (p+e)^2+h=2*(m+d)^2) (slope : 2*d^2<e^2) :
    m < 2*r*d := by
  have a : 2*p*e≤4*m*d+r := by
    nlinarith only [hp,hq,slope,Nat.zero_le h]
  have h1 : 8*m^2 ≤ 8*r*d^2 + 4*r + 8*m*d*r + r^2 := by
    have ht : 2*d^2+1≤e^2 := slope
    nlinarith only [Nat.pow_le_pow_left a 2,Nat.mul_le_mul_left (4*p^2) ht,
      congrArg (· * (8*d^2+4)) hp]
  by_contra! no
  have mp : 0<m := by exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hr) hd) no
  have hl : 2*d≤m := by nlinarith only [no,Nat.mul_le_mul_right d (show 1≤r from hr)]
  have rl : 2*r≤m := by nlinarith only [no,Nat.mul_le_mul_right r (show 1≤d from hd)]
  have l1 : 4*r*d^2≤m^2 := by nlinarith only [Nat.mul_le_mul no hl]
  nlinarith only [h1,l1,Nat.mul_le_mul_left m no,Nat.pow_le_pow_left rl 2,
    Nat.mul_le_mul_right r (show 1≤r from hr),pow_pos mp 2]

theorem coarse (he : Window p m) (hd : 0<d) (x : m≤2*(2*m^2-p^2)*d) :
    m < 2^67*d^27 := by
  have v := Nat.pow_le_pow_left x 27
  have mp : 0<m := he.rare.pos
  apply Nat.lt_of_mul_lt_mul_left (a:=m^26)
  nlinarith only [v,Nat.mul_lt_mul_of_pos_right he.scarcity (pow_pos hd 27)]

theorem separation (a : Rare m) (b : Rare n) (lt : m<n) : m < 2^67*(n-m)^27 := by
  have mp := a.pos
  obtain ⟨p,hp⟩ := a.window
  obtain ⟨q,hq⟩ := b.window
  have pq : p≤q := by
    rw [hp.floor,hq.floor]
    exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left lt.le 2))
  obtain ⟨d,nd⟩ := Nat.exists_eq_add_of_le lt.le
  have dp : 0<d := by omega
  obtain ⟨e,qe⟩ := Nat.exists_eq_add_of_le pq
  have dn : n-m=d := by omega
  rw [dn]
  have p1 : p^2+(2*m^2-p^2)=2*m^2 := Nat.add_sub_of_le hp.below.le
  have p2 : (p+e)^2+(2*n^2-q^2)=2*(m+d)^2 := by
    rw [←qe,←nd]
    exact Nat.add_sub_of_le hq.below.le
  rcases lt_or_gt_of_ne (irr (e:=e) dp) with low|high
  · have h := low_slope p1 mp dp p2 low
    exact lt.trans (coarse hq dp (by nlinarith only [h,nd,Nat.zero_le ((2*n^2-q^2)*d)]))
  exact coarse hp dp (high_slope p1 (Nat.sub_pos_of_lt hp.below) dp p2 high).le

#print axioms low_slope
#print axioms high_slope
#print axioms separation
end Rare
end PowerBound
