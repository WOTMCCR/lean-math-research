import Secondary

/-! Retain the two complementary errors, rather than eliminating them early. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace PowerBound
variable {p q Q n x y z s t H D E A B L S j Z : ℕ}
namespace Data
variable (F : Data Q n A B D E s t H S) (K : Wide p q Q n)
include F K

theorem expanded : ∃ Z L M X, Approx Q n s t H Z L ∧
    S=Q*M ∧ M+L=2*n ∧ D^2*L=Q*X ∧
    (n^2+X=D^2*H ∨ n^2=D^2*H+X) := by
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
  obtain ⟨X,hX⟩ := dl
  refine ⟨Z,L,r,X,⟨K.large,K.normal,F.pos,F.ord,F.hp,by omega,by omega,div,alt⟩,rs,rl,hX,?_⟩
  rcases alt with ⟨_,e⟩|⟨_,e⟩
  · left
    apply Nat.eq_of_mul_eq_mul_left K.Qpos
    nlinarith only [dz,hX,congrArg (D^2 * ·) e]
  right
  apply Nat.eq_of_mul_eq_mul_left K.Qpos
  nlinarith only [dz,hX,congrArg (D^2 * ·) e]

#print axioms expanded
end Data
namespace Approx
variable (F : Approx Q n s t H Z L)
include F

theorem refined {q : ℕ} (sq : Q=q^2) :
    Q^2 ≤ 8*n^3 ∨ Q ≤ 16*n*s^2 ∨ H ≤ 9*s^6 := by
  obtain ⟨j,tj,jm,div,alt⟩ := F.deviation sq
  by_cases same : 4*H*j^2=Q*s^4
  · exact .inl (F.exact_gap same)
  right
  obtain ⟨a,b⟩ := F.gap_bound sq jm alt
  have c : Q ∣ 4*H*j^2 := by rw [mul_assoc];exact dvd_mul_of_dvd_right div _
  have d : Q ∣ Q*s^4 := Nat.dvd_mul_right _ _
  have cmp : Q ≤ 4*s^2*(j^2+L) := by
    apply Nat.le_of_mul_le_mul_left _ F.Qpos
    rcases lt_or_gt_of_ne same with lt|gt
    · nlinarith only [b,Nat.mul_le_mul_left Q (next_multiple c d lt)]
    nlinarith only [a,Nat.mul_le_mul_left Q (next_multiple d c gt)]
  by_cases low : Q ≤ 16*n*s^2
  · exact Or.inl low
  right
  have cmp' : Q ≤ 8*s^2*j^2 := by
    nlinarith only [cmp,low,Nat.mul_le_mul_left (s^2) F.le]
  have ts : t^2 ≤ 8*s^6 := by
    apply Nat.le_of_mul_le_mul_left _ F.Qpos
    have v := Nat.pow_le_pow_left tj 2
    rw [mul_pow,mul_pow,←sq] at v
    nlinarith only [Nat.mul_le_mul_left (t^2) cmp',Nat.mul_le_mul_left (8*s^2) v]
  have l := Nat.pow_le_pow_right F.pos (show 2≤6 by decide)
  rcases F.alt with ⟨e,_⟩|⟨e,_⟩ <;> omega


#print axioms refined
end Approx
end PowerBound
