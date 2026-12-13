import Pell
import Density

/-! The cofactor cannot itself have a prime divisor exceeding its square root.
Use the exact denominator lcm and an elementary Pell descent. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
namespace PowerBound
namespace Wedge
variable {p n r s t u x y k q j m d : ℕ}

theorem unequal (w : Wedge n r s t u) : s ≠ t := by
  rintro rfl
  obtain ⟨R,hR⟩ := w.sq
  have a : 1<s^2 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left w.sides 2)
  have sq : R^2=2*(s*(s^2-1))^2 := by
    have h1 := w.eq
    have h2 := Nat.sub_add_cancel a.le
    have he : (s^2-1)^2+2*s^2=s^4+1 := by
      nlinarith only [congrArg (·^2) h2,h2]
    nlinarith only [hR,congrArg (· * s^2) h1,congrArg (· * s^4) h1,congrArg (· * s^2) he]
  exact Rare.irr (Nat.mul_pos w.sp (Nat.sub_pos_of_lt a)) sq

theorem no_chain (w : Wedge n r s t u) (st : s ∣ t) (cop : t.Coprime u) : False := by
  obtain ⟨k,hk⟩ := st
  have kp : 0<k := by
    have pt := w.sp.trans_le w.st
    by_contra! z
    rw [hk,show k=0 by omega,mul_zero] at pt
    omega
  have e : u^2+1=(k^2+1)*s^2 := by rw [←w.eq,hk];ring
  have h := (pell_descent kp w.sp e).1
  have d := Nat.dvd_gcd (show k ∣ t from ⟨s,by rw [hk,mul_comm]⟩) h
  rw [cop.gcd_eq_one] at d
  rw [Nat.eq_one_of_dvd_one d,mul_one] at hk
  exact w.unequal hk.symm

theorem maximum_power (w : Wedge n r s t u) (hp : p.Prime) (hj : 0<j) (d : p^j ∣ n) :
    p^j ∣ s ∨ p^j ∣ t ∨ p^j ∣ u := by
  have dvd := dvd_trans (dvd_pow (dvd_refl p) hj.ne') d
  obtain ⟨a,na⟩ := dvd
  have aux (v : ℕ) (h : v ∣ n) (nd : ¬ p^j ∣ v) : v ∣ a := by
    obtain ⟨b,hb⟩ := h
    have pb : p ∣ b := by
      by_contra! f
      have c := (show (p^j).Coprime b from (hp.coprime_pow_of_not_dvd f).symm)
      apply nd
      apply c.dvd_of_dvd_mul_right
      rw [←hb];exact d
    obtain ⟨k,hk⟩ := pb
    refine ⟨k,Nat.mul_left_cancel hp.pos ?_⟩
    rw [←na,hb,hk];ring
  by_contra! bad
  have h := w.full a (aux s w.sd bad.1) (aux t w.td bad.2.1) (aux u w.ud bad.2.2)
  have ap : 0<a := by
    have np:=w.np
    by_contra! b
    rw [na,show a=0 by omega,mul_zero] at np
    omega
  have l := Nat.le_of_dvd ap h
  nlinarith only [l,na,Nat.mul_le_mul_right a hp.two_le,ap]

theorem plus_minus (hp : p.Prime) (p2 : 2<p)
    (hx : 1<x) (dv : p^2 ∣ x^2-1) : p^2 ≤ x+1 := by
  have l : 1≤x := hx.le
  have prod : (x-1)*(x+1)=x^2-1 := by
    have a := Nat.sub_add_cancel l
    have b := Nat.sub_add_cancel (show 1≤x^2 from pow_pos (show 0<x by omega) 2)
    nlinarith only [a,b,congrArg (· * x) a]
  rw [←prod] at dv
  by_cases a : p ∣ x-1
  · have b : ¬p ∣ x+1 := by
      intro h
      have k := Nat.dvd_sub h a
      rw [show x+1-(x-1)=2 by omega] at k
      exact (not_le.mpr p2) (Nat.le_of_dvd (by decide) k)
    have cp : (p^2).Coprime (x+1) := (hp.coprime_pow_of_not_dvd b).symm
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) (cp.dvd_of_dvd_mul_right dv)).trans (by omega)
  exact Nat.le_of_dvd (by omega) ((hp.coprime_pow_of_not_dvd a).symm.dvd_of_dvd_mul_left dv)

theorem two_vanish (hp : p.Prime) (p2 : 2<p)
    (x1 : 1<x) (eq : x^2+y^2=u^2+1) (py : p ∣ y) (pu : p ∣ u) :
    ¬ p ∣ x ∧ p^2 ≤ x+1 := by
  have d : p^2 ∣ x^2-1 := by
    have q : x^2-1+y^2=u^2 := by
      have l : 1≤x^2 := pow_pos (show 0<x by omega) 2
      omega
    apply (Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd py 2)).mpr
    rw [q]
    exact pow_dvd_pow_of_dvd pu 2
  refine ⟨?_,plus_minus hp p2 x1 d⟩
  intro a
  have b := Nat.dvd_sub (dvd_pow a (show 2 ≠ 0 by decide)) (dvd_trans (dvd_pow (dvd_refl p) (show 2 ≠ 0 by decide)) d)
  have l : 1≤x^2 := pow_pos (show 0<x by omega) 2
  rw [show x^2-(x^2-1)=1 by omega] at b
  exact hp.not_dvd_one b

theorem missing (hp : p.Prime) (ha : x ∣ p^2*k^2) (h : ¬p ∣ x) : x ∣ k^2 := by
  exact (hp.coprime_pow_of_not_dvd h).dvd_of_dvd_mul_left ha

theorem balanced (w : Wedge ((p*k)^2) r s t u) (hp : p.Prime) : p≤k := by
  by_contra! high
  have kp : 0<k := by
    by_contra! b
    have np:=w.np
    rw [show k=0 by omega,mul_zero] at np
    exact (by decide : ¬ (0:ℕ)<0^2) np
  have up := w.sp.trans_le (w.st.trans w.tu.le)
  have u5 := lt_of_le_of_lt (w.sides.trans w.st) w.tu
  have p2 : 2<p := by
    by_contra! bad
    have kk : k≤1 := by omega
    have e := Nat.pow_le_pow_left (Nat.mul_le_mul bad kk) 2
    have g := Nat.le_of_dvd w.np w.ud
    exact (not_le.mpr u5) (g.trans (e.trans (by decide)))
  have sm : k^2+1 < p^2 := by
    have c : k+1≤p := high
    nlinarith only [Nat.pow_le_pow_left c 2,kp]
  have dl := w.sd
  have dt := w.td
  have du := w.ud
  rw [mul_pow] at dl dt du
  have ms : ¬p ∣ s → s≤k^2 := fun e => Nat.le_of_dvd (pow_pos kp 2) (missing hp dl e)
  have mt : ¬p ∣ t → t≤k^2 := fun e => Nat.le_of_dvd (pow_pos kp 2) (missing hp dt e)
  have mu : ¬p ∣ u → u≤k^2 := fun e => Nat.le_of_dvd (pow_pos kp 2) (missing hp du e)
  have no : ¬ (p ∣ t ∧ p ∣ u) := by
    rintro ⟨b,c⟩
    have h := two_vanish hp p2 (lt_of_lt_of_le (by decide) w.sides) w.eq b c
    have := ms h.1
    omega
  have tlo : t≤k^2 := by
    by_contra! big
    have := w.tu
    exact no ⟨Classical.byContradiction (fun f => (not_le.mpr big) (mt f)),
      Classical.byContradiction (fun f => (not_le.mpr (big.trans w.tu)) (mu f))⟩
  have udiv : p^2 ∣ u := by
    rcases w.maximum_power hp (show 0<2 by decide) (by rw [mul_pow];exact Nat.dvd_mul_right _ _) with d|d|d
    · have le := Nat.le_of_dvd w.sp d;have := w.st;omega
    · have le := Nat.le_of_dvd (w.sp.trans_le w.st) d;omega
    exact d
  have pu := dvd_trans (dvd_pow (dvd_refl p) (show 2 ≠ 0 by decide)) udiv
  have nt : ¬p ∣ t := fun x => no ⟨x,pu⟩
  have ns : ¬p ∣ s := by
    intro ps
    have t4 := w.sides.trans w.st
    have h := two_vanish hp p2 (lt_of_lt_of_le (by decide) t4)
      ((add_comm _ _).trans w.eq) ps pu
    omega
  have ul := Nat.le_of_dvd up udiv
  have un : u<2*t := by
    by_contra! b
    nlinarith only [Nat.pow_le_pow_left w.st 2,Nat.pow_le_pow_left b 2,w.eq,Nat.zero_le (t^2)]
  have bring {a b : ℕ} (h : a ∣ b) (r : b<2*a) (pp : 0<b) : b=a := by
    obtain ⟨i,e⟩:=h
    have iz : i≠0 := by intro z;rw [e,z,mul_zero] at pp;omega
    have ii : i<2 := Nat.lt_of_mul_lt_mul_left (show a*i<a*2 by rw [←e,mul_comm];exact r)
    rw [e,show i=1 by omega,mul_one]
  have te : k^2=t := bring (missing hp dt nt) (by omega) (pow_pos kp 2)
  have ue : u=p^2 := bring udiv (by omega) up
  have c : p.Coprime k := hp.coprime_iff_not_dvd.mpr (fun d => (not_le.mpr high) (Nat.le_of_dvd kp d))
  have cop : t.Coprime u := by rw [←te,ue];exact (c.symm.pow_left 2).pow_right 2
  exact w.no_chain (te ▸ missing hp dl ns) cop

#print axioms unequal
#print axioms no_chain
#print axioms maximum_power
#print axioms balanced
end Wedge
end PowerBound
