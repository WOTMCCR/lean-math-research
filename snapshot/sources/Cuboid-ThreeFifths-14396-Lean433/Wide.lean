import Initial

/-! Extend the orientation argument to Q > 4n. The large prime power q
itself need no longer exceed n. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
variable {p q Q n x y z s t H D E A B L S j Z : ℕ}

structure Wide (p q Q n : ℕ) : Prop where
  prime : p.Prime
  power : ∃ k : ℕ, q = p^k
  square : Q = q^2
  normal : 0 < n
  large : 4*n < Q

theorem Wide.Qpos (K : Wide p q Q n) : 0 < Q := by have := K.large; omega

theorem Wide.coprime (S : Wide p q Q n) (h : ¬ p ∣ x) : Q.Coprime x := by
  obtain ⟨k,hk⟩ := S.power
  rw [S.square, hk]
  exact ((S.prime.coprime_pow_of_not_dvd h).symm).pow_left 2

theorem Pair.unitWide (A : Pair (Q*n) x) (S : Wide p q Q n) (hx : 0 < x) (hu : ¬ p ∣ x) :
    ¬ p ∣ A.d ∧ Q ∣ A.e ∧ A.d ∣ n := by
  have hdQ : A.d < Q := by
    have hlt : n < Q := by have := S.large; omega
    have hde : A.d < A.e := by have := A.gap; omega
    by_contra! hle
    have := Nat.mul_le_mul_right A.e hle
    have := Nat.mul_lt_mul_of_pos_left (show n < A.e by omega) S.Qpos
    have := A.prod
    omega
  have hprod : Q ∣ A.d * A.e := A.prod.symm ▸ Nat.dvd_mul_right Q n
  have hd : ¬ p ∣ A.d := by
    intro hd
    have he : ¬ p ∣ A.e := by
      intro he
      apply hu
      apply (Nat.dvd_add_iff_right hd).mpr
      rw [A.gap]
      exact he
    have hdvd := (S.coprime he).dvd_of_dvd_mul_right hprod
    exact (not_le_of_gt hdQ) (Nat.le_of_dvd A.pd hdvd)
  have he := (S.coprime hd).dvd_of_dvd_mul_left hprod
  refine ⟨hd, he, ?_⟩
  obtain ⟨t,ht⟩ := he
  refine ⟨t, Nat.mul_left_cancel S.Qpos ?_⟩
  have hm := A.prod
  rw [ht] at hm
  nlinarith only [hm]

theorem Pair.paramWide (A : Pair (Q*n) x) (S : Wide p q Q n) (hx : 0 < x) (hu : ¬p ∣ x) :
    ∃ t : ℕ, 0 < t ∧ A.e = Q*t ∧ A.d * t = n ∧ Q.Coprime (A.d^2) := by
  obtain ⟨hd,⟨t,ht⟩,_⟩ := A.unitWide S hx hu
  have htpos : 0 < t := by
    by_contra! h
    have hzero : t = 0 := by omega
    rw [hzero, mul_zero] at ht
    have := A.pe
    omega
  refine ⟨t, htpos, ht, Nat.mul_left_cancel S.Qpos ?_, (S.coprime hd).pow_right 2⟩
  have hm := A.prod
  rw [ht] at hm
  nlinarith only [hm]

theorem gapWide (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Wide p q Q n) (hyl : 0 < y) (hyz : y < z) (hy : ¬p ∣ y) (hz : ¬p ∣ z) :
    B.e + Q ≤ C.e ∧ Q ≤ B.e ∧ y+Q ≤ z := by
  obtain ⟨s,hs,hbs,_⟩ := B.paramWide S hyl hy
  obtain ⟨t,ht,hct,_⟩ := C.paramWide S (hyl.trans hyz) hz
  have hlt := B.increasing C hyz
  rw [hbs,hct] at hlt
  have hst : s < t := by
    by_contra! hle
    exact (not_le_of_gt hlt) (Nat.mul_le_mul_left _ hle)
  have hgap : B.e + Q ≤ C.e := by
    rw [hbs, hct]
    nlinarith only [Nat.mul_le_mul_left Q (show s+1 ≤ t from hst)]
  have hQ : Q ≤ B.e := by
    rw [hbs]
    simpa using Nat.mul_le_mul_left Q (show 1 ≤ s from hs)
  have := B.antitone C hyz.le
  have := B.gap
  have := C.gap
  exact ⟨hgap, hQ, by omega⟩

theorem smallWide (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Wide p q Q n) (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (hxyz : x^2+y^2=z^2) (hu : ¬ (p ∣ x ∧ p ∣ y)) : A.d ≤ n := by
  by_cases hux : p ∣ x
  · have hy : ¬p ∣ y := fun hh => hu ⟨hux, hh⟩
    have hz : ¬p ∣ z := by
      rcases two_units S.prime hxyz hu with ⟨hh,_⟩ | ⟨hh,_⟩ | ⟨_,hh⟩
      · contradiction
      · contradiction
      · exact hh
    obtain ⟨_,_,hgap⟩ := gapWide B C S (hx.trans_le hxy) hyz hy hz
    have htri : z ≤ x+y := by
      by_contra! hh
      have := Nat.pow_lt_pow_left hh (show 2 ≠ 0 by decide)
      nlinarith
    have hge : Q ≤ A.e := by have := A.gap; omega
    apply Nat.le_of_mul_le_mul_left _ S.Qpos
    have := Nat.mul_le_mul_left A.d hge
    nlinarith only [this, A.prod]
  · exact Nat.le_of_dvd S.normal (A.unitWide S hx hux).2.2


theorem Wide.split (K : Wide p q Q n) (hd : Q ∣ D*E) : q ∣ D ∨ q ∣ E := by
  obtain ⟨k,hk⟩ := K.power
  obtain ⟨d,e,hD,hE,hde⟩ := Nat.dvd_mul.mp hd
  have eq : d*e = p^(k+k) := by rw [hde,K.square,hk,pow_add,sq]
  obtain ⟨i,hi,di⟩ := (Nat.dvd_prime_pow K.prime).mp
    (show d ∣ p^(k+k) by rw [←eq];exact Nat.dvd_mul_right _ _)
  by_cases h : k ≤ i
  · left
    rw [hk]
    exact dvd_trans (Nat.pow_dvd_pow p h) (di ▸ hD)
  have ek : e = p^(k+k-i) := by
    apply Nat.mul_left_cancel (pow_pos K.prime.pos i)
    rw [←di,eq,di,← pow_add,Nat.add_sub_of_le hi]
  right
  rw [hk]
  exact dvd_trans (Nat.pow_dvd_pow p (show k ≤ k+k-i by omega)) (ek ▸ hE)

-- The factor with the larger p-part is necessarily E.
structure Data (Q n A B D E s t H S : ℕ) : Prop where
  sa : A*s = n
  tb : B*t = n
  pos : 0 < s
  ord : s ≤ t
  cop : Q.Coprime (B^2)
  dp : 0 < D
  de : D*E = Q*n
  hp : 0 < H
  sp : 0 < S
  sm : S ≤ 2*n^2
  alt : S ≤ 2*D^2 ∨ S ≤ 2*A^2
  shape : (H = t^2+s^2 ∧ B^2*H = s^2*(S+D^2) ∧ Q^2*H+S = E^2+2*Q*n) ∨
          (H+s^2 = t^2 ∧ B^2*H+s^2*D^2 = s^2*S ∧ Q^2*H+2*Q*n = E^2+S)

namespace Data
variable (F : Data Q n A B D E s t H S) (K : Wide p q Q n)

include F in
theorem prod : D^2*E^2 = Q^2*n^2 := by rw [←mul_pow,F.de,mul_pow]

include F K in
theorem squeeze : D^2*H ≤ 2*n^2 := by
  have h1 : 2*n^2 ≤ 2*Q*n := by
    nlinarith only [Nat.mul_le_mul_right n (show n ≤ Q by have := K.large;omega)]
  have h2 : 4*Q*n ≤ Q^2*H := by
    nlinarith only [Nat.mul_le_mul_left Q K.large.le,
      Nat.mul_le_mul_left (Q^2) (show 1 ≤ H from F.hp)]
  have h3 : Q^2*H ≤ 2*E^2 := by
    rcases F.shape with ⟨_,_,e⟩|⟨_,_,e⟩ <;> linarith only [e,h1,h2,F.sm,Nat.zero_le S]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos K.Qpos 2)
  nlinarith only [F.prod,Nat.mul_le_mul_left (D^2) h3]

include F K in
theorem long_factor : q ∣ E := by
  rcases K.split (show Q ∣ D*E by rw [F.de];exact Nat.dvd_mul_right _ _) with left|right
  swap
  · exact right
  have d : Q ∣ D^2 := K.square.symm ▸ pow_dvd_pow_of_dvd left 2
  have d4 : Q^2 ∣ D^2*D^2 := by rw [sq Q];exact Nat.mul_dvd_mul d d
  have ec : Q^2 ∣ D^2*E^2 := by rw [F.prod];exact Nat.dvd_mul_right _ _
  have dc : Q^2 ∣ D^2*(2*Q*n) := by
    obtain ⟨k,hk⟩ := d
    exact ⟨2*k*n,by rw [hk];ring⟩
  have qc : Q^2 ∣ D^2*(Q^2*H) := ⟨D^2*H,by ring⟩
  have ds : Q^2 ∣ D^2*S := by
    rcases F.shape with ⟨_,_,e⟩|⟨_,_,e⟩
    · apply (Nat.dvd_add_iff_right qc).mpr
      rw [←mul_add,e,mul_add]
      exact Nat.dvd_add ec dc
    apply (Nat.dvd_add_iff_right ec).mpr
    rw [←mul_add,←e,mul_add]
    exact Nat.dvd_add qc dc
  have main : Q^2 ∣ D^2*H := by
    apply (F.cop.pow_left 2).dvd_of_dvd_mul_left
    rw [show B^2*(D^2*H)=D^2*(B^2*H) by ring]
    rcases F.shape with ⟨_,m,_⟩|⟨_,m,_⟩
    · rw [m,show D^2*(s^2*(S+D^2))=s^2*(D^2*S+D^2*D^2) by ring]
      exact dvd_mul_of_dvd_right (Nat.dvd_add ds d4) _
    have c : Q^2 ∣ D^2*(s^2*D^2) := by
      rw [show D^2*(s^2*D^2)=s^2*(D^2*D^2) by ring]
      exact dvd_mul_of_dvd_right d4 _
    apply (Nat.dvd_add_iff_left c).mpr
    rw [←mul_add,m,show D^2*(s^2*S)=s^2*(D^2*S) by ring]
    exact dvd_mul_of_dvd_right ds _
  have h := (Nat.le_of_dvd (Nat.mul_pos (pow_pos F.dp 2) F.hp) main).trans (F.squeeze K)
  have lo := Nat.pow_le_pow_left K.large.le 2
  have := pow_pos K.normal 2
  exfalso
  nlinarith only [h,lo,this]

end Data
#print axioms Wide.split
#print axioms Data.long_factor
end PowerBound
