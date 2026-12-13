import EdgeSaving

/-! A stronger obstruction when the chosen factor is just one prime.
In particular, the largest prime divisor is O(sqrt(N)). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
variable {p q Q n x y z s t H D E A B L S j Z : ℕ}

structure PrimeCase (p Q n : ℕ) : Prop where
  prime : p.Prime
  sq : Q=p^2
  pos : 0 < n
  large : 2*n ≤ Q

variable (K : PrimeCase p Q n)

include K in
theorem PrimeCase.qp : 0 < Q := by have := K.pos;have := K.large;omega

theorem Pair.narrow (U : Pair (Q*n) x) (hx : 0 < x) : U.d^2 < Q*n := by
  have lt : U.d < U.e := by have := U.gap;omega
  nlinarith only [Nat.mul_lt_mul_of_pos_left lt U.pd,U.prod]

include K in
theorem Pair.carry (U : Pair (Q*n) x) (hx : 0 < x) : p ∣ U.e := by
  by_contra nE
  have hq : Q.Coprime U.e := K.sq.symm ▸ (K.prime.coprime_pow_of_not_dvd nE).symm
  have d := hq.dvd_of_dvd_mul_right (show Q ∣ U.d*U.e by rw [U.prod];exact Nat.dvd_mul_right _ _)
  have e := Nat.pow_le_pow_left (Nat.le_of_dvd U.pd d) 2
  have nn : n < Q := by have := K.pos;have := K.large;omega
  nlinarith only [e,U.narrow hx,Nat.mul_lt_mul_of_pos_left nn K.qp]

include K in
theorem Pair.take (U : Pair (Q*n) x) (hx : 0 < x) (ux : ¬p ∣ x) :
    ∃ t, U.e=Q*t ∧ U.d*t=n ∧ Q.Coprime (U.d^2) := by
  have ne : ¬ p ∣ U.d := by
    intro h
    apply ux
    apply (Nat.dvd_add_iff_right h).mpr
    rw [U.gap];exact U.carry K hx
  have cp : Q.Coprime U.d := K.sq.symm ▸ (K.prime.coprime_pow_of_not_dvd ne).symm
  obtain ⟨t,et⟩ := cp.dvd_of_dvd_mul_left
    (show Q ∣ U.d*U.e by rw [U.prod];exact Nat.dvd_mul_right _ _)
  refine ⟨t,et,Nat.mul_left_cancel K.qp ?_,cp.pow_right 2⟩
  have h := U.prod
  rw [et] at h
  nlinarith only [h]

include K in
theorem prime_conflict (U : Pair (Q*n) x) (hx : 0 < x) (sp : 0 < S)
    (sm : S < 2*Q*n) (ds : Q ∣ S)
    (hp : 0 < H) (cc : Q.Coprime (B^2))
    (alt : (B^2*H=s^2*(S+U.d^2) ∧ Q^2*H+S=U.e^2+2*Q*n) ∨
           (B^2*H+s^2*U.d^2=s^2*S ∧ Q^2*H+2*Q*n=U.e^2+S)) : False := by
  by_cases ux : ¬ p ∣ x
  · obtain ⟨t,et,_⟩ := U.take K hx ux
    have comp : Q^2 ∣ 2*Q*n-S := by
      have a : Q^2 ∣ U.e^2 := by rw [et,mul_pow];exact Nat.dvd_mul_right _ _
      have b := Nat.dvd_mul_right (Q^2) H
      rcases alt with ⟨_,e⟩|⟨_,e⟩
      · apply (Nat.dvd_add_iff_right a).mpr
        rw [show U.e^2+(2*Q*n-S)=Q^2*H by omega]
        exact b
      apply (Nat.dvd_add_iff_right b).mpr
      rw [show Q^2*H+(2*Q*n-S)=U.e^2 by omega]
      exact a
    have a := Nat.le_of_dvd (Nat.sub_pos_of_lt sm) comp
    have b : 2*Q*n ≤ Q^2 := by nlinarith only [Nat.mul_le_mul_left Q K.large]
    omega
  have px := not_not.mp ux
  have pd : p ∣ U.d := by
    apply (Nat.dvd_add_iff_left px).mpr
    rw [U.gap];exact U.carry K hx
  have d : Q ∣ U.d^2 := K.sq.symm ▸ pow_dvd_pow_of_dvd pd 2
  have div : Q ∣ H := by
    apply cc.dvd_of_dvd_mul_left
    rcases alt with ⟨m,_⟩|⟨m,_⟩
    · rw [m];exact dvd_mul_of_dvd_right (Nat.dvd_add ds d) _
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d (s^2))).mpr
    rw [m];exact dvd_mul_of_dvd_right ds _
  have lo := Nat.mul_le_mul_left (Q^2) (Nat.le_of_dvd hp div)
  have ub : Q^2*H ≤ U.e^2+2*Q*n := by
    rcases alt with ⟨_,e⟩|⟨_,e⟩ <;> omega
  have up : U.e^2 ≤ Q*n^2 := by
    have d2 := Nat.le_of_dvd (pow_pos U.pd 2) d
    apply Nat.le_of_mul_le_mul_left _ K.qp
    nlinarith only [U.prod_sq,Nat.mul_le_mul_right (U.e^2) d2]
  have contr : Q^2 ≤ n^2+2*n := by
    apply Nat.le_of_mul_le_mul_left _ K.qp
    nlinarith only [lo,ub,up]
  have nn : n+1 ≤ Q := by have := K.pos;have := K.large;omega
  nlinarith only [Nat.pow_le_pow_left nn 2,contr]

include K in
theorem prime_sum (U : Pair (Q*n) x) (V : Pair (Q*n) y) (W : Pair (Q*n) z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ux : ¬p ∣ x) (uy : ¬p ∣ y)
    (sp : 0 < S) (sm : S < 2*Q*n) (ds : Q ∣ S)
    (d : U.d^2+V.d^2=W.d^2+S)
    (e : U.e^2+V.e^2+S=W.e^2+2*Q*n) : False := by
  obtain ⟨s,u,a,_⟩ := U.take K hx ux
  obtain ⟨t,v,b,cop⟩ := V.take K hy uy
  have h : 0 < t^2+s^2 := by
    have pos : 0 < t := by
      by_contra! zero
      rw [show t=0 by omega,mul_zero] at b
      exact (ne_of_gt K.pos) b.symm
    have := pow_pos pos 2
    omega
  apply prime_conflict K W hz sp sm ds h cop (s:=s)
  left
  constructor
  · nlinarith only [congrArg (·^2) a,congrArg (·^2) b,congrArg (s^2 * ·) d]
  rw [u,v] at e
  nlinarith only [e]

include K in
theorem prime_sub (U : Pair (Q*n) x) (V : Pair (Q*n) y) (W : Pair (Q*n) z)
    (hx : 0 < x) (hy : 0 < y) (hxz : x < z) (ux : ¬p ∣ x) (uz : ¬p ∣ z)
    (sp : 0 < S) (sm : S < 2*Q*n) (ds : Q ∣ S)
    (d : U.d^2+V.d^2=W.d^2+S)
    (e : U.e^2+V.e^2+S=W.e^2+2*Q*n) : False := by
  obtain ⟨s,u,a,_⟩ := U.take K hx ux
  obtain ⟨t,w,b,cop⟩ := W.take K (hx.trans hxz) uz
  have inc := U.increasing W hxz
  rw [u,w] at inc
  have lt := Nat.pow_lt_pow_left (Nat.lt_of_mul_lt_mul_left inc) (show 2 ≠ 0 by decide)
  let H := t^2-s^2
  have m : H+s^2=t^2 := Nat.sub_add_cancel lt.le
  apply prime_conflict K V hy sp sm ds (show 0 < H by omega) cop (s:=s)
  right
  constructor
  · nlinarith only [congrArg (·^2) a,congrArg (·^2) b,congrArg (s^2 * ·) d,
      congrArg (W.d^2 * ·) m]
  rw [u,w] at e
  nlinarith only [e,congrArg (Q^2 * ·) m]

include K in
theorem no_large_prime (U : Pair (Q*n) x) (V : Pair (Q*n) y) (W : Pair (Q*n) z)
    (hx : 0 < x) (hy : 0 < y) (hxyz : x^2+y^2=z^2)
    (hu : ¬(p ∣ x ∧ p ∣ y)) : False := by
  have aux {a b : ℕ} (ha : 0 < a) (h : a^2+b^2=z^2) : b < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    have := pow_pos ha 2
    omega
  have yz := aux hx hxyz
  have xz := aux hy ((add_comm ..).trans hxyz)
  have hz := hy.trans yz
  let S := U.d^2+V.d^2-W.d^2
  have a := Nat.pow_le_pow_left (V.antitone W yz.le) 2
  have d : U.d^2+V.d^2=W.d^2+S := by unfold S;omega
  have e : U.e^2+V.e^2+S=W.e^2+2*Q*n := by linarith only [d,U.identity V W hxyz]
  have sp : 0 < S := by have := pow_pos U.pd 2;omega
  have sm : S < 2*Q*n := by linarith only [d,U.narrow hx,V.narrow hy,Nat.zero_le (W.d^2)]
  have div {w : ℕ} (P : Pair (Q*n) w) (hw : 0 < w) : Q ∣ P.e^2 :=
    K.sq.symm ▸ pow_dvd_pow_of_dvd (P.carry K hw) 2
  have ds : Q ∣ S := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_add (div U hx) (div V hy))).mpr
    rw [e];exact Nat.dvd_add (div W hz) ⟨2*n,by ring⟩
  rcases two_units K.prime hxyz hu with ⟨u,v⟩|⟨u,w⟩|⟨v,w⟩
  · exact prime_sum K U V W hx hy hz u v sp sm ds d e
  · exact prime_sub K U V W hx hy xz u w sp sm ds d e
  exact prime_sub K V U W hy hx yz v w sp sm ds (by omega) (by omega)

#print axioms prime_conflict
#print axioms no_large_prime
end PowerBound
