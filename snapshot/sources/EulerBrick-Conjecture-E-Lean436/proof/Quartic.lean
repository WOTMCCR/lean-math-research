import Trillion

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace PrimeBrick

variable {P Q : ℤ} {n v : ℕ}

def poly4 (P r : ℤ) : ℤ :=
  5040*r + 840*P*r*(r^2-1) + 42*P^2*r*(r^2-1)*(r^2-9)
    + P^3*r*(r^2-1)*(r^2-9)*(r^2-25)

theorem w_rec (P : ℤ) (n : ℕ) :
    w P (n+2) = (4*P+2)*w P (n+1) - w P n := by
  rw [w_succ P (n+1), w_succ, u_succ]
  ring

theorem taylor4 (P : ℤ) (n : ℕ) :
    P^4 ∣ 5040*w P n - poly4 P (2*n+1) := by
  suffices hh : (P^4 ∣ 5040*w P n-poly4 P (2*n+1)) ∧
      (P^4 ∣ 5040*w P (n+1)-poly4 P (2*((n:ℤ)+1)+1)) from hh.1
  induction n with
  | zero =>
    constructor
    · exact ⟨0, by simp [w_zero, poly4]⟩
    · refine ⟨0, ?_⟩
      rw [w_succ, w_zero, u_zero, Nat.cast_zero]
      unfold poly4
      ring
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    let r := 2*((n:ℤ)+1)+1
    refine ⟨(4*P+2)*b-a+4*r*(r^2-1)*(r^2-9)*(r^2-25), ?_⟩
    rw [w_rec]
    unfold r
    unfold poly4 at *
    linear_combination (4*P+2)*hb-ha

theorem taylor_eq (h : (P-1)*w P n = (P+1)*Q-2) (hd : P^4 ∣ Q) :
    P^4 ∣ poly4 P (2*n+1) - 10080*(1+P+P^2+P^3) := by
  obtain ⟨a,ha⟩ := taylor4 P n
  obtain ⟨b,hb⟩ := hd
  rw [hb] at h
  let g := 1+P+P^2+P^3
  refine ⟨5040*(w P n - g*(P+1)*b)-a, ?_⟩
  unfold g
  linear_combination -ha-5040*(1+P+P^2+P^3)*h

theorem invert4 (P a : ℤ) (h : P^4 ∣ poly4 P (2+P*a) - 10080*(1+P+P^2+P^3)) :
    P^4 ∣ 5040*(360*(P*a) - 360*P - 150*P^2 - 133*P^3) := by
  let G := 360-660*P+(943-360*a)*P^2
  let R := P^8*(-360*a^8+943*a^7) + P^7*(-5700*a^7+13202*a^6)
    + P^6*(360*a^7-26880*a^6+46207*a^5) + P^5*(-10080*a^6+32466*a^5-66010*a^4)
    + P^4*(-161280*a^5+651420*a^4-547883*a^3)
    + P^3*(15120*a^5-756000*a^4+1778280*a^3-541282*a^2)
    + P^2*(-151200*a^4-551040*a^3+979800*a^2+500733*a)
    + P*(-1915200*a^3+4460400*a^2+1823754*a-8911350)
    + 302400*a^3 - 6350400*a^2 + 13846200*a - 4456620
  obtain ⟨c,hc⟩ := h
  refine ⟨G*c-R, ?_⟩
  unfold poly4 at hc
  unfold G R
  linear_combination (360-660*P+(943-360*a)*P^2)*hc

theorem cancel16 {P D : ℤ} (hmod : 4 ∣ P-1) (h : P^4 ∣ 16*D) : P^4 ∣ D := by
  obtain ⟨l,hl⟩ := hmod
  obtain ⟨b,hb⟩ := h
  let t := l+6*l^2+16*l^3+16*l^4
  have ht : P^4 = 1+16*t := by
    rw [show P=1+4*l by omega]
    unfold t
    ring
  refine ⟨D-t*b, ?_⟩
  linear_combination -t*hb-D*ht

theorem index4 (hP : 1000000 ≤ P) (hmod : 4 ∣ P-1)
    (h : (P-1)*w P n = (P+1)*Q-2) (hd : P^4 ∣ Q) :
    P^4 < 226800*(n:ℤ) := by
  obtain ⟨a,_,ha,_⟩ := residue2 h (dvd_trans (pow_dvd_pow P (by decide : 2 ≤ 4)) hd)
  have he := taylor_eq h hd
  rw [show 2*(n:ℤ)+1 = 2+P*a by omega] at he
  have hd4 := invert4 P a he
  rw [← ha] at hd4
  let S := 360*(2*(n:ℤ)-1) - 360*P - 150*P^2 - 133*P^3
  have hdS : P^4 ∣ 315*S :=
    cancel16 hmod (by unfold S; rw [← mul_assoc]; exact hd4)
  have hpos : 0 < P := by omega
  have h1 := mul_nonneg (show 0 ≤ P-1 by omega) hpos.le
  have h2 := mul_nonneg (show 0 ≤ P-1 by omega) (sq_nonneg P)
  have h3 := mul_nonneg (show 0 ≤ P-1000000 by omega) (show 0 ≤ P^3 by positivity)
  have hlow : -(P^4) < 315*S := by
    unfold S
    linarith only [hP, h1, h2, h3, Nat.cast_nonneg (α:=ℤ) n]
  have hnz : S ≠ 0 := by
    obtain ⟨l,hl⟩ := hmod
    have hodd : P^3 = 1 + 2*(6*l+24*l^2+32*l^3) := by
      rw [show P=1+4*l by omega]
      ring
    unfold S
    omega
  have hgood : 0 < 315*S := by
    by_contra! hle
    have hd' := Int.le_of_dvd (by omega : 0 < -(315*S)) (dvd_neg.mpr hdS)
    omega
  have hh := Int.le_of_dvd hgood hdS
  unfold S at hh
  linarith only [hh, hP, sq_nonneg P, show 0 < P^3 by positivity]

theorem ratio4 (hP : 1000000 ≤ P) (hmod : 4 ∣ P-1) (hv : 4 ≤ v)
    (h : (P-1)*w P n = (P+1)*P^v-2) : P^4 < 226800*(v:ℤ) := by
  have hx := index4 hP hmod h (pow_dvd_pow P hv)
  have hy := index_lt (by omega) (by omega) h
  omega

#print axioms taylor4
#print axioms index4
#print axioms ratio4

end PrimeBrick
