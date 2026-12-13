import Wide

/-! Reduce to an integer very close to q times a square root, with
a congruence on the error inherited from the other two factors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
variable {p q Q n x y z s t H D E A B L S j Z : ℕ}

structure Approx (Q n s t H Z L : ℕ) : Prop where
  base : 4*n < Q
  np : 0 < n
  pos : 0 < s
  ord : s ≤ t
  hp : 0 < H
  lp : 0 < L
  le : L ≤ 2*n
  div : Q ∣ H*L
  alt : (H = t^2+s^2 ∧ Z^2+L = Q*H) ∨
        (H+s^2 = t^2 ∧ Z^2 = Q*H+L)

namespace Data
variable (F : Data Q n A B D E s t H S) (K : Wide p q Q n)
include F K

theorem residue : Q ∣ S := by
  have ee : Q ∣ E^2 := K.square.symm ▸ pow_dvd_pow_of_dvd (F.long_factor K) 2
  have big : Q ∣ Q^2*H := ⟨Q*H,by ring⟩
  have head : Q ∣ 2*Q*n := ⟨2*n,by ring⟩
  rcases F.shape with ⟨_,_,e⟩|⟨_,_,e⟩
  · apply (Nat.dvd_add_iff_right big).mpr
    rw [e];exact Nat.dvd_add ee head
  apply (Nat.dvd_add_iff_right ee).mpr
  rw [←e];exact Nat.dvd_add big head

theorem approximate : ∃ Z L, Approx Q n s t H Z L := by
  obtain ⟨Z,ee⟩ := F.long_factor K
  obtain ⟨r,rs⟩ := F.residue K
  have rn : r < n := by
    refine Nat.lt_of_mul_lt_mul_left (show Q*r < Q*n from ?_)
    have b := Nat.mul_lt_mul_of_pos_right K.large K.normal
    nlinarith only [rs,b,F.sm,Nat.zero_le (n^2)]
  let L := 2*n-r
  have rl : r+L = 2*n := by unfold L;omega
  have ze : E^2 = Q*Z^2 := by rw [ee,mul_pow,K.square]
  have dz : D^2 * Z^2 = Q*n^2 := by
    apply Nat.mul_left_cancel K.Qpos
    nlinarith only [F.prod,congrArg (D^2 * ·) ze]
  have alt : (H = t^2+s^2 ∧ Z^2+L = Q*H) ∨
      (H+s^2 = t^2 ∧ Z^2 = Q*H+L) := by
    have Krl := congrArg (Q * ·) rl
    rcases F.shape with ⟨m,_,e⟩|⟨m,_,e⟩
    · refine .inl ⟨m,Nat.mul_left_cancel K.Qpos ?_⟩
      nlinarith only [e,Krl,rs,ze]
    refine .inr ⟨m,Nat.mul_left_cancel K.Qpos ?_⟩
    nlinarith only [e,Krl,rs,ze]
  have dl : Q ∣ D^2*L := by
    have e : Q ∣ D^2*Z^2 := dz.symm ▸ Nat.dvd_mul_right _ _
    have h : Q ∣ D^2*(Q*H) := ⟨D^2*H,by ring⟩
    rcases alt with ⟨_,a⟩|⟨_,a⟩
    · apply (Nat.dvd_add_iff_right e).mpr
      rw [←mul_add,a];exact h
    apply (Nat.dvd_add_iff_right h).mpr
    rw [←mul_add,←a];exact e
  have sl : Q ∣ S*L := dvd_mul_of_dvd_left (F.residue K) _
  have div : Q ∣ H*L := by
    apply F.cop.dvd_of_dvd_mul_left
    rw [←mul_assoc]
    rcases F.shape with ⟨_,m,_⟩|⟨_,m,_⟩
    · rw [m,mul_assoc,add_mul]
      exact dvd_mul_of_dvd_right (Nat.dvd_add sl dl) _
    have c : Q ∣ s^2*D^2*L := by rw [mul_assoc];exact dvd_mul_of_dvd_right dl _
    apply (Nat.dvd_add_iff_left c).mpr
    rw [←add_mul,m,mul_assoc]
    exact dvd_mul_of_dvd_right sl _
  exact ⟨Z,L,K.large,K.normal,F.pos,F.ord,F.hp,by omega,by omega,div,alt⟩

end Data
namespace Approx
variable (F : Approx Q n s t H Z L)
include F

theorem Qpos : 0 < Q := by have := F.base;omega
theorem hard : Q ≤ 2*n*H := by
  have := Nat.le_of_dvd (Nat.mul_pos F.hp F.lp) F.div
  nlinarith only [this,Nat.mul_le_mul_left H F.le]
theorem hbound : H ≤ 2*t^2 := by
  have := Nat.pow_le_pow_left F.ord 2
  rcases F.alt with ⟨a,_⟩|⟨a,_⟩ <;> omega

theorem deviation {q : ℕ} (sq : Q = q^2) :
    ∃ j, t*j ≤ q*s^2 ∧ j ≤ q*s ∧ Q ∣ H*j^2 ∧
    ((H = t^2+s^2 ∧ 2*q*t*j+j^2+L = Q*s^2) ∨
     (H+s^2 = t^2 ∧ 2*q*t*j+L = Q*s^2+j^2)) := by
  have ss : 1 ≤ s^2 := pow_pos F.pos 2
  have qp : 0 < q := by
    by_contra! bad
    have b := F.Qpos
    rw [sq,show q = 0 by omega] at b
    norm_num at b
  have qlo : L < Q*s^2 := by
    have b := Nat.mul_le_mul_left Q ss
    have := F.le
    have := F.base
    omega
  obtain ⟨j,rel,alt⟩ : ∃ j, (Z = q*t+j ∨ Z+j = q*t) ∧
      ((H = t^2+s^2 ∧ 2*q*t*j+j^2+L=Q*s^2) ∨
       (H+s^2=t^2 ∧ 2*q*t*j+L=Q*s^2+j^2 ∧ j ≤ q*t)) := by
    rcases F.alt with ⟨hh,hz⟩|⟨hh,hz⟩
    · have lt : q*t < Z := by
        by_contra! h
        nlinarith only [Nat.pow_le_pow_left h 2,congrArg (Q * ·) hh,hz,qlo,
          congrArg (· * t^2) sq]
      obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le lt.le
      refine ⟨_,.inl eq,.inl ⟨hh,?_⟩⟩
      rw [eq] at hz
      nlinarith only [hz,congrArg (Q * ·) hh,congrArg (· * t^2) sq]
    have lt : Z < q*t := by
      by_contra! h
      nlinarith only [Nat.pow_le_pow_left h 2,congrArg (Q * ·) hh,hz,qlo,
        congrArg (· * t^2) sq]
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le lt.le
    refine ⟨j,.inr eq.symm,.inr ⟨hh,?_,by omega⟩⟩
    have eq' := congrArg (· ^ 2) (show Z+j = q*t from eq.symm)
    have sub := congrArg (· * j) eq
    nlinarith only [hz,eq',sub,congrArg (Q * ·) hh,congrArg (· * t^2) sq]
  have tj : t*j ≤ q*s^2 := by
    apply Nat.le_of_mul_le_mul_left _ qp
    rw [← mul_assoc,←mul_assoc,←pow_two,←sq]
    rcases alt with ⟨_,e⟩|⟨_,e,l⟩
    · nlinarith only [e,Nat.zero_le (j^2),Nat.zero_le L,Nat.zero_le (q*t*j)]
    nlinarith only [e,Nat.mul_le_mul_right j l,Nat.zero_le L]
  have jm : j ≤ q*s := by
    apply Nat.le_of_mul_le_mul_left _ F.pos
    nlinarith only [tj,Nat.mul_le_mul_right j F.ord]
  have hz : Q ∣ H*Z^2 := by
    have qp' : Q ∣ H*(Q*H) := ⟨H^2,by ring⟩
    rcases F.alt with ⟨_,a⟩|⟨_,a⟩
    · apply (Nat.dvd_add_iff_left F.div).mpr
      rw [←mul_add,a];exact qp'
    rw [a,mul_add];exact Nat.dvd_add qp' F.div
  have hq : q ∣ H*Z := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [←sq,mul_pow,pow_two H,mul_assoc]
    exact dvd_mul_of_dvd_right hz _
  have div : Q ∣ H*j^2 := by
    have c : Q ∣ H*(q*t)^2 := ⟨H*t^2,by rw [sq];ring⟩
    have b : Q ∣ 2*q*t*(H*Z) := by
      obtain ⟨a,ha⟩ := hq
      exact ⟨2*t*a,by rw [ha,sq];ring⟩
    apply (Nat.dvd_add_iff_left b).mpr
    have eq : H*j^2+2*q*t*(H*Z) = H*Z^2+H*(q*t)^2 := by
      rcases rel with h|h
      · rw [h];ring
      rw [show H*j^2+2*q*t*(H*Z)=H*j^2+2*(q*t)*(H*Z) by ring,←h]
      ring
    rw [eq];exact Nat.dvd_add hz c
  refine ⟨j,tj,jm,div,?_⟩
  rcases alt with e|⟨a,b,_⟩
  · exact .inl e
  exact .inr ⟨a,b⟩

end Approx
#print axioms Data.residue
#print axioms Data.approximate
#print axioms Approx.deviation
end PowerBound
