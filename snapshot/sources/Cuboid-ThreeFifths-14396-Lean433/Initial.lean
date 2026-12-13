import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace EulerBrick

def IsEulerBrick (a b c : ℕ+) : Prop :=
  IsSquare (a^2 + b^2) ∧ IsSquare (a^2 + c^2) ∧ IsSquare (b^2 + c^2)

def IsPerfectCuboid (a b c : ℕ+) : Prop :=
  IsEulerBrick a b c ∧ IsSquare (a^2 + b^2 + c^2)

def Question : Prop := ∃ a b c : ℕ+, IsPerfectCuboid a b c

theorem squareNat (a : ℕ+) : IsSquare a ↔ ∃ d : ℕ, ↑a = d^2 := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by simp only [hd, PNat.mul_coe, sq]⟩
  · rintro ⟨d, hd⟩
    have hpos : 0 < d := by
      by_contra! h
      have h0 : d = 0 := by omega
      have ha := a.2
      simp [h0] at hd
    exact ⟨⟨d, hpos⟩, PNat.coe_inj.mp (by change (a : ℕ) = d * d; simpa only [sq] using hd)⟩

theorem question_iff : Question ↔
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∃ d : ℕ, a^2 + b^2 = d^2) ∧
      (∃ e : ℕ, a^2 + c^2 = e^2) ∧
      (∃ f : ℕ, b^2 + c^2 = f^2) ∧
      (∃ g : ℕ, a^2 + b^2 + c^2 = g^2) := by
  simp only [Question, IsPerfectCuboid, IsEulerBrick, squareNat, PNat.add_coe, PNat.pow_coe]
  constructor
  · rintro ⟨a, b, c, ⟨ab, ac, bc⟩, abc⟩
    exact ⟨a, b, c, a.2, b.2, c.2, ab, ac, bc, abc⟩
  · rintro ⟨a, b, c, ha, hb, hc, ab, ac, bc, abc⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨ab, ac, bc⟩, abc⟩

theorem euler_example : IsEulerBrick 44 117 240 := by
  simp only [IsEulerBrick, squareNat, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]
  exact ⟨⟨125, by decide⟩, ⟨244, by decide⟩, ⟨267, by decide⟩⟩

theorem not_perfect_example : ¬ IsPerfectCuboid 44 117 240 := by
  intro h
  have hg := h.2
  simp only [squareNat, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat] at hg
  obtain ⟨d, hd⟩ := hg
  rcases le_or_gt d 270 with hh | hh
  · have hle := Nat.pow_le_pow_left hh 2
    norm_num at hd hle
    omega
  · have hge := Nat.pow_le_pow_left (show 271 ≤ d by omega) 2
    norm_num at hd hge
    omega

end EulerBrick

#print axioms EulerBrick.question_iff
#print axioms EulerBrick.euler_example
#print axioms EulerBrick.not_perfect_example


namespace PowerBound

structure Pair (N x : ℕ) where
  d : ℕ
  e : ℕ
  pd : 0 < d
  pe : 0 < e
  prod : d * e = N
  gap : d + x = e

variable {N x y z n p k q Q : ℕ}

theorem mkPair (hx : 0 < x) (hs : ∃ h : ℕ, x^2 + 4*N = h^2) (hN : 0 < N) :
    Nonempty (Pair N x) := by
  obtain ⟨h, hh⟩ := hs
  have hgt : x < h := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have he : h % 2 = x % 2 := by
    have hm := congrArg (· % 2) hh
    simp only [sq, Nat.add_mod, Nat.mul_mod, show 4 % 2 = 0 by decide,
      zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod] at hm
    have h1 : h % 2 = 0 ∨ h % 2 = 1 := by omega
    have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  let d := (h - x) / 2
  have ha : h = 2 * d + x := by unfold d; omega
  have hd : 0 < d := by omega
  exact ⟨⟨d, d+x, hd, by omega, by rw [ha] at hh; nlinarith, rfl⟩⟩

theorem Pair.antitone (A : Pair N x) (B : Pair N y) (hxy : x ≤ y) : B.d ≤ A.d := by
  by_contra! hlt
  have he : A.e < B.e := by have := A.gap; have := B.gap; omega
  have := Nat.mul_lt_mul_of_pos_right hlt A.pe
  have := Nat.mul_lt_mul_of_pos_left he B.pd
  have := A.prod
  have := B.prod
  omega

theorem Pair.increasing (A : Pair N x) (B : Pair N y) (hxy : x < y) : A.e < B.e := by
  by_contra! hle
  have hd : B.d < A.d := by have := A.gap; have := B.gap; omega
  have := Nat.mul_lt_mul_of_pos_right hd B.pe
  have := Nat.mul_le_mul_left A.d hle
  have := A.prod
  have := B.prod
  omega

theorem Pair.prod_sq (A : Pair (Q*n) x) : A.d^2 * A.e^2 = Q^2 * n^2 := by
  rw [← mul_pow, A.prod, mul_pow]

theorem Pair.gap_sq (A : Pair N x) : A.d^2 + A.e^2 = x^2 + 2*N := by
  have h := A.prod
  rw [← A.gap] at h ⊢
  nlinarith only [h]

theorem Pair.identity (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (hxyz : x^2 + y^2 = z^2) :
    A.d^2 + B.d^2 + (A.e^2 + B.e^2) = C.d^2 + (C.e^2 + 2*Q*n) := by
  linarith only [A.gap_sq, B.gap_sq, C.gap_sq, hxyz]

theorem prime_split (hp : p.Prime) {a b : ℕ} (h : p^k * p^k ∣ a * b)
    (hpos : 0 < a) (ha : a < p^k) : p^k ∣ b := by
  obtain ⟨s,t,hs,ht,hst⟩ := Nat.dvd_mul.mp h
  have hst' : s * t = p^(k+k) := by rw [hst, pow_add]
  obtain ⟨i,hi,hsi⟩ := (Nat.dvd_prime_pow hp).mp (show s ∣ p^(k+k) by
    rw [← hst']; exact Nat.dvd_mul_right _ _)
  have hslt := (Nat.le_of_dvd hpos hs).trans_lt ha
  have hik : i < k := by
    by_contra! hie
    have := Nat.pow_le_pow_right hp.pos hie
    omega
  have htk : t = p^(k+k-i) := by
    apply Nat.mul_left_cancel (show 0 < p^i from pow_pos hp.pos _)
    rw [← hsi, hst', hsi, ← pow_add, Nat.add_sub_of_le hi]
  exact dvd_trans (Nat.pow_dvd_pow p (show k ≤ k+k-i by omega)) (htk ▸ ht)

end PowerBound


namespace PowerBound

structure Scale (p q Q n : ℕ) : Prop where
  prime : p.Prime
  power : ∃ k : ℕ, q = p^k
  square : Q = q^2
  normal : 0 < n
  large : n < q

variable {p q Q n x y z : ℕ}

theorem Scale.Qbig (S : Scale p q Q n) : n^2 + 2*n + 1 ≤ Q := by
  have := Nat.pow_le_pow_left (show n+1 ≤ q from S.large) 2
  rw [S.square]
  nlinarith only [this]

theorem Scale.Qpos (S : Scale p q Q n) : 0 < Q := by have := S.Qbig; omega

theorem Scale.coprime (S : Scale p q Q n) (h : ¬ p ∣ x) : Q.Coprime x := by
  obtain ⟨k,hk⟩ := S.power
  rw [S.square, hk]
  exact ((S.prime.coprime_pow_of_not_dvd h).symm).pow_left 2

theorem Pair.unit (A : Pair (Q*n) x) (S : Scale p q Q n) (hx : 0 < x) (hu : ¬ p ∣ x) :
    ¬ p ∣ A.d ∧ Q ∣ A.e ∧ A.d ∣ n := by
  have hdQ : A.d < Q := by
    have hlt : n < Q := by have := S.Qbig; omega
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

theorem Pair.unit_param (A : Pair (Q*n) x) (S : Scale p q Q n) (hx : 0 < x) (hu : ¬p ∣ x) :
    ∃ t : ℕ, 0 < t ∧ A.e = Q*t ∧ A.d * t = n ∧ Q.Coprime (A.d^2) := by
  obtain ⟨hd,⟨t,ht⟩,_⟩ := A.unit S hx hu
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

theorem Pair.half (A : Pair (Q*n) x) (S : Scale p q Q n) (hd : A.d ≤ n) : q ∣ A.e := by
  obtain ⟨k,hk⟩ := S.power
  have hq := hd.trans_lt S.large
  have hqq : q*q ∣ A.d*A.e := by rw [A.prod, S.square, sq]; exact Nat.dvd_mul_right _ _
  rw [hk] at hq hqq ⊢
  exact prime_split S.prime hqq A.pd hq

theorem two_units (hp : p.Prime) (hxyz : x^2 + y^2 = z^2)
    (hu : ¬ (p ∣ x ∧ p ∣ y)) :
    (¬ p ∣ x ∧ ¬ p ∣ y) ∨ (¬ p ∣ x ∧ ¬ p ∣ z) ∨ (¬ p ∣ y ∧ ¬ p ∣ z) := by
  have aux {a b : ℕ} (hab : a^2 + b^2 = z^2) (ha : p ∣ a) (hb : ¬p ∣ b) : ¬p ∣ z := by
    intro hz
    have h1 : p ∣ a^2 := dvd_pow ha (by decide)
    have h2 : p ∣ z^2 := dvd_pow hz (by decide)
    exact hb (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right h1).mpr (hab.symm ▸ h2)))
  by_cases hx : p ∣ x
  · have hy : ¬p ∣ y := fun hh => hu ⟨hx, hh⟩
    exact .inr (.inr ⟨hy, aux hxyz hx hy⟩)
  by_cases hy : p ∣ y
  · exact .inr (.inl ⟨hx, aux ((add_comm ..).trans hxyz) hy hx⟩)
  exact .inl ⟨hx,hy⟩

theorem unit_gap (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hyl : 0 < y) (hyz : y < z) (hy : ¬p ∣ y) (hz : ¬p ∣ z) :
    B.e + Q ≤ C.e ∧ Q ≤ B.e ∧ y+Q ≤ z := by
  obtain ⟨s,hs,hbs,_⟩ := B.unit_param S hyl hy
  obtain ⟨t,ht,hct,_⟩ := C.unit_param S (hyl.trans hyz) hz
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

theorem max_small (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (hxyz : x^2+y^2=z^2) (hu : ¬ (p ∣ x ∧ p ∣ y)) : A.d ≤ n := by
  by_cases hux : p ∣ x
  · have hy : ¬p ∣ y := fun hh => hu ⟨hux, hh⟩
    have hz : ¬p ∣ z := by
      rcases two_units S.prime hxyz hu with ⟨hh,_⟩ | ⟨hh,_⟩ | ⟨_,hh⟩
      · contradiction
      · contradiction
      · exact hh
    obtain ⟨_,_,hgap⟩ := unit_gap B C S (hx.trans_le hxy) hyz hy hz
    have htri : z ≤ x+y := by
      by_contra! hh
      have := Nat.pow_lt_pow_left hh (show 2 ≠ 0 by decide)
      nlinarith
    have hge : Q ≤ A.e := by have := A.gap; omega
    apply Nat.le_of_mul_le_mul_left _ S.Qpos
    have := Nat.mul_le_mul_left A.d hge
    nlinarith only [this, A.prod]
  · exact Nat.le_of_dvd S.normal (A.unit S hx hux).2.2

end PowerBound


namespace PowerBound

variable {p q Q n x y z : ℕ}

theorem unique_multiple {r : ℕ} (hr : 0 < r) (hu : r < 2*Q) (hd : Q ∣ r) : r = Q := by
  obtain ⟨t,ht⟩ := hd
  have hl : t < 2 := by
    by_contra! hh
    nlinarith only [Nat.mul_le_mul_left Q hh, ht, hu]
  have hn : t ≠ 0 := by
    intro h
    rw [h, mul_zero] at ht
    omega
  rw [show t = 1 by omega, mul_one] at ht
  exact ht

theorem Scale.sq_dvd (S : Scale p q Q n) (h : q ∣ x) : Q ∣ x^2 := by
  rw [S.square]
  exact pow_dvd_pow_of_dvd h 2

theorem oriented_residue (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (hxyz : x^2+y^2=z^2) (hu : ¬ (p ∣ x ∧ p ∣ y)) :
    A.d^2 + B.d^2 = C.d^2 + Q ∧ A.e^2 + B.e^2 = C.e^2 + Q*(2*n-1) := by
  have da := max_small A B C S hx hxy hyz hxyz hu
  have db := (A.antitone B hxy).trans da
  have dcb := B.antitone C hyz.le
  have dc := dcb.trans db
  have ea := S.sq_dvd (A.half S da)
  have eb := S.sq_dvd (B.half S db)
  have ec := S.sq_dvd (C.half S dc)
  have he := A.identity B C hxyz
  let r := A.d^2+B.d^2-C.d^2
  have hpos : 0 < A.d^2 := pow_pos A.pd _
  have hcb := Nat.pow_le_pow_left dcb 2
  have hr : 0 < r := by unfold r; omega
  have heq : A.d^2+B.d^2 = C.d^2 + r := by unfold r; omega
  have hrlt : r < 2*Q := by
    have := Nat.pow_le_pow_left da 2
    have := Nat.pow_le_pow_left db 2
    have := S.Qbig
    omega
  have hd : Q ∣ r := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_add ea eb)).mpr
    have hh : r + (A.e^2 + B.e^2) = C.e^2 + 2*Q*n := by omega
    rw [hh]
    exact Nat.dvd_add ec ⟨2*n, by ring⟩
  have hdQ := unique_multiple hr hrlt hd
  have hdel : 2*n-1+1=2*n := by have := S.normal; omega
  exact ⟨by omega, by nlinarith only [he, heq, hdQ, congrArg (Q * ·) hdel]⟩

theorem lower_smallest (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (hxy : x ≤ y) (hr : A.d^2 + B.d^2 = C.d^2 + Q) :
    Q ≤ 2*A.d^2 := by
  have := Nat.pow_le_pow_left (A.antitone B hxy) 2
  omega

theorem smallest_unit (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (hxyz : x^2+y^2=z^2) (hu : ¬ (p ∣ x ∧ p ∣ y))
    (hr : A.d^2 + B.d^2 = C.d^2 + Q)
    (he : A.e^2 + B.e^2 = C.e^2 + Q*(2*n-1)) :
    ¬p ∣ x := by
  intro hpx
  have hpy : ¬ p ∣ y := fun hh => hu ⟨hpx, hh⟩
  have hpz : ¬ p ∣ z := by
    rcases two_units S.prime hxyz hu with ⟨hh,_⟩ | ⟨hh,_⟩ | ⟨_,hh⟩
    · contradiction
    · contradiction
    · exact hh
  obtain ⟨hbc,hb,_⟩ := unit_gap B C S (hx.trans_le hxy) hyz hpy hpz
  have hlarge : 2*Q^2 ≤ A.e^2 := by
    have hsq := Nat.pow_le_pow_left hbc 2
    have hbq := Nat.mul_le_mul_left Q hb
    nlinarith only [he,hsq,hbq,Nat.zero_le (Q*(2*n-1)), Nat.zero_le (Q^2)]
  have hbig := lower_smallest A B C hxy hr
  have hbound : Q^2 * Q ≤ Q^2 * n^2 := by
    have hm := Nat.mul_le_mul hbig hlarge
    nlinarith only [hm,A.prod_sq]
  have hle := Nat.le_of_mul_le_mul_left hbound (pow_pos S.Qpos _)
  have := S.Qbig
  omega

theorem smallest_pair (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hx : 0 < x) (hxy : x ≤ y) (hux : ¬ p ∣ x)
    (hr : A.d^2 + B.d^2 = C.d^2 + Q) : A.d = n ∧ A.e = Q ∧ 2*n < B.d^2 := by
  obtain ⟨t,ht,het,hdt,_⟩ := A.unit_param S hx hux
  have hbig := lower_smallest A B C hxy hr
  have hone : t = 1 := by
    by_contra h
    have h2 : 2 ≤ t := by omega
    have h2d : 2*A.d ≤ n := by nlinarith only [Nat.mul_le_mul_left A.d h2,hdt]
    have hs := Nat.pow_le_pow_left h2d 2
    nlinarith only [hs,hbig,S.Qbig]
  rw [hone, mul_one] at hdt het
  rw [hdt] at hr
  exact ⟨hdt, het, by have := S.Qbig; omega⟩

end PowerBound


namespace PowerBound

variable {p q Q n x y z : ℕ}

theorem impossible_dvd {D J H : ℕ} (S : Scale p q Q n)
    (hd : 2*n < D) (hj : D*J ≤ n^2) (hh : 0 < H) (hhj : H ≤ J+1)
    (hv : Q ∣ H*(2*n-1)) : False := by
  have hl : 0 < 2*n-1 := by have := S.normal; omega
  have hq := Nat.le_of_dvd (Nat.mul_pos hh hl) hv
  have ha : 2*J ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ S.normal
    nlinarith only [hj, Nat.mul_le_mul_right J hd.le]
  have hb : 2*H ≤ n+2 := by omega
  have hc := Nat.mul_le_mul hb (show 2*n-1 ≤ 2*n by omega)
  nlinarith only [hc,hq,S.Qbig]

theorem case_middle (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hy : 0 < y) (huy : ¬ p ∣ y)
    (hd : 2*n < B.d^2) (hr : n^2 + B.d^2 = C.d^2 + Q)
    (he : Q^2 + B.e^2 = C.e^2 + Q*(2*n-1)) : False := by
  obtain ⟨t,ht,het,hdt,hcp⟩ := B.unit_param S hy huy
  let H := 1+t^2
  let L := 2*n-1
  have hc : C.e^2 + Q*L = Q^2*H := by
    rw [het] at he
    unfold L H
    nlinarith only [he]
  have hf : Q*n^2 + C.d^2*L = Q*(C.d^2*H) := by
    apply Nat.mul_left_cancel S.Qpos
    nlinarith only [congrArg (C.d^2 * ·) hc,C.prod_sq]
  have hv : Q ∣ C.d^2*L :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right Q (n^2))).mpr (hf.symm ▸ Nat.dvd_mul_right Q _)
  have hsq : B.d^2*t^2 = n^2 := by rw [← mul_pow,hdt]
  have hadj : B.d^2 * H = C.d^2 + Q := by
    unfold H
    nlinarith only [hr,hsq]
  have hh : Q ∣ H*L := by
    apply hcp.dvd_of_dvd_mul_left
    rw [← mul_assoc,hadj, add_mul]
    exact Nat.dvd_add hv (Nat.dvd_mul_right _ _)
  exact impossible_dvd S hd hsq.le (show 0 < H by unfold H; omega)
    (by unfold H; omega) hh

theorem case_largest (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hz : 0 < z) (huz : ¬ p ∣ z) (hgt : Q < C.e)
    (hd : 2*n < B.d^2) (hr : n^2 + B.d^2 = C.d^2 + Q)
    (he : Q^2 + B.e^2 = C.e^2 + Q*(2*n-1)) : False := by
  obtain ⟨t,ht,het,hdt,hcp⟩ := C.unit_param S hz huz
  have htwo : 2 ≤ t := by
    by_contra! hlt
    have hone : t = 1 := by omega
    rw [hone,mul_one] at het
    omega
  let H := t^2-1
  let L := 2*n-1
  have ht2 : 4 ≤ t^2 := Nat.pow_le_pow_left htwo 2
  have hh : 0 < H := by unfold H; omega
  have htH : H+1 = t^2 := by unfold H; omega
  have hb : B.e^2 = Q^2*H + Q*L := by
    rw [het,mul_pow,← htH] at he
    unfold L
    nlinarith only [he]
  have hf : Q*(B.d^2*H) + B.d^2*L = Q*n^2 := by
    apply Nat.mul_left_cancel S.Qpos
    nlinarith only [congrArg (B.d^2 * ·) hb,B.prod_sq]
  have hbound : B.d^2*H ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ S.Qpos
    omega
  have hv : Q ∣ B.d^2*L :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right Q (B.d^2*H))).mpr (hf.symm ▸ Nat.dvd_mul_right Q _)
  have hsq : C.d^2*(H+1) = n^2 := by rw [htH,← mul_pow,hdt]
  have hadj : C.d^2 * H + B.d^2 = Q := by nlinarith only [hr,hsq]
  have hhdiv : Q ∣ H*L := by
    apply hcp.dvd_of_dvd_mul_left
    rw [← mul_assoc]
    apply (Nat.dvd_add_iff_left hv).mpr
    rw [← add_mul,hadj]
    exact Nat.dvd_mul_right _ _
  exact impossible_dvd S hd hbound hh (by omega) hhdiv

theorem obstruction (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (hxyz : x^2+y^2=z^2) (hu : ¬ (p ∣ x ∧ p ∣ y)) : False := by
  obtain ⟨hr,he⟩ := oriented_residue A B C S hx hxy hyz hxyz hu
  have hux := smallest_unit A B C S hx hxy hyz hxyz hu hr he
  obtain ⟨had,hae,hbd⟩ := smallest_pair A B C S hx hxy hux hr
  rw [had] at hr
  rw [hae] at he
  have hgt := A.increasing C (hxy.trans_lt hyz)
  rw [hae] at hgt
  have hy := hx.trans_le hxy
  have hz := hy.trans hyz
  rcases two_units S.prime hxyz hu with ⟨_,huy⟩ | ⟨_,huz⟩ | ⟨_,huz⟩
  · exact case_middle B C S hy huy hbd hr he
  · exact case_largest B C S hz huz hgt hbd hr he
  · exact case_largest B C S hz huz hgt hbd hr he

end PowerBound

#print axioms PowerBound.obstruction


namespace PowerBound

variable {p q Q n m k a b c d x y z : ℕ}

theorem unsorted_obstruction (A : Pair (Q*n) x) (B : Pair (Q*n) y) (C : Pair (Q*n) z)
    (S : Scale p q Q n) (hx : 0 < x) (hy : 0 < y)
    (hxyz : x^2+y^2=z^2) (hu : ¬ (p ∣ x ∧ p ∣ y)) : False := by
  have aux {u v : ℕ} (hu : 0 < u) (h : u^2+v^2 = z^2) : v < z := by
    by_contra! hz
    have := Nat.pow_le_pow_left hz 2
    have := pow_pos hu 2
    omega
  rcases le_total x y with hxy | hyx
  · exact obstruction A B C S hx hxy (aux hx hxyz) hxyz hu
  · rw [add_comm] at hxyz
    exact obstruction B A C S hy hyx (aux hy hxyz) hxyz (fun h => hu h.symm)

theorem scaled_pair {s : ℕ} (ha : s*a = 2*(q*m)) (hs : 0 < s) (hb : 0 < b)
    (hq : 0 < q) (hm : 0 < m) (hd : a^2 + b^2 = d^2) :
    Nonempty (Pair (q^2*m^2) (s*b)) := by
  apply mkPair (Nat.mul_pos hs hb) _ (Nat.mul_pos (pow_pos hq _) (pow_pos hm _))
  refine ⟨s*d, ?_⟩
  have hsa : (s*a)^2 = 4*(q^2*m^2) := by rw [ha]; ring
  rw [← hsa, mul_pow, mul_pow, mul_pow, ← hd]
  ring

theorem scaled_bound {s f g e : ℕ} (hp : p.Prime) (ha : s*a = 2*(p^k*m))
    (hs : 0 < s) (hps : ¬p ∣ s) (hm : 0 < m) (hb : 0 < b) (hc : 0 < c)
    (hu : ¬ (p ∣ b ∧ p ∣ c))
    (hab : a^2 + b^2 = d^2) (hac : a^2 + c^2 = e^2)
    (hbc : b^2 + c^2 = f^2) (habc : a^2 + b^2 + c^2 = g^2) : p^k ≤ m^2 := by
  by_contra! hlarge
  have S : Scale p (p^k) ((p^k)^2) (m^2) :=
    ⟨hp, ⟨k,rfl⟩, rfl, pow_pos hm _, hlarge⟩
  have hq : 0 < p^k := pow_pos hp.pos _
  have hf : 0 < f := by
    by_contra! hz
    rw [show f = 0 by omega] at hbc
    have := pow_pos hb 2
    norm_num at hbc
    omega
  have hag : a^2 + f^2 = g^2 := by rw [← hbc, ← add_assoc, habc]
  obtain ⟨A⟩ := scaled_pair ha hs hb hq hm hab
  obtain ⟨B⟩ := scaled_pair ha hs hc hq hm hac
  obtain ⟨C⟩ := scaled_pair ha hs hf hq hm hag
  apply unsorted_obstruction A B C S (Nat.mul_pos hs hb) (Nat.mul_pos hs hc)
  · rw [mul_pow, mul_pow, mul_pow, ← mul_add, hbc]
  · rintro ⟨h1,h2⟩
    exact hu ⟨(hp.dvd_mul.mp h1).resolve_left hps, (hp.dvd_mul.mp h2).resolve_left hps⟩

end PowerBound

namespace EulerBrick

def normalizedEdge (a : ℕ) : ℕ := if 2 ∣ a then a / 2 else a

def Primitive (a b c : ℕ+) : Prop := Nat.gcd (a : ℕ) (Nat.gcd (b : ℕ) (c : ℕ)) = 1

variable {a b c : ℕ+} {p k m : ℕ}

theorem normalizedEdge_pos (a : ℕ+) : 0 < normalizedEdge a := by
  have := a.2
  unfold normalizedEdge
  split
  · rename_i he
    have := Nat.le_of_dvd a.2 he
    exact Nat.div_pos this (by decide)
  · exact a.2

theorem normalizedEdge_dvd (a : ℕ+) : normalizedEdge a ∣ (a : ℕ) := by
  unfold normalizedEdge
  split
  · exact ⟨2, by omega⟩
  · exact dvd_refl _

theorem IsPerfectCuboid.local_power_bound (h : IsPerfectCuboid a b c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge a = p^k*m)
    (hu : ¬ (p ∣ (b : ℕ) ∧ p ∣ (c : ℕ))) : p^k ≤ m^2 := by
  have hm : 0 < m := by
    have := normalizedEdge_pos a
    rw [ha] at this
    by_contra! hh
    rw [show m = 0 by omega, mul_zero] at this
    omega
  simp only [IsPerfectCuboid,IsEulerBrick,squareNat,PNat.add_coe,PNat.pow_coe] at h
  obtain ⟨⟨⟨d,hab⟩,⟨e,hac⟩,⟨f,hbc⟩⟩,⟨g,habc⟩⟩ := h
  unfold normalizedEdge at ha
  split at ha
  · have hscale : 1*(a : ℕ) = 2*(p^k*m) := by omega
    exact PowerBound.scaled_bound hp hscale (by decide) hp.not_dvd_one hm
      b.2 c.2 hu hab hac hbc habc
  · rename_i hodd
    have hp2 : ¬p ∣ 2 := by
      intro hpd
      have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
      have hd : p ∣ p^k := dvd_pow (dvd_refl _) hk.ne'
      apply hodd
      rw [ha, ← hp_eq]
      exact dvd_mul_of_dvd_left hd _
    exact PowerBound.scaled_bound hp (congrArg (2 * ·) ha) (by decide) hp2 hm
      b.2 c.2 hu hab hac hbc habc

theorem IsPerfectCuboid.prime_power_bound (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (hp : p.Prime) (hk : 0 < k)
    (ha : normalizedEdge a = p^k*m) : p^k ≤ m^2 := by
  apply h.local_power_bound hp hk ha
  rintro ⟨hb,hc⟩
  have hdiv : p ∣ normalizedEdge a := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) hk.ne') _
  have hpgcd := Nat.dvd_gcd (dvd_trans hdiv (normalizedEdge_dvd a)) (Nat.dvd_gcd hb hc)
  unfold Primitive at hprim
  rw [hprim] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem gcd_swap (u v w : ℕ) : Nat.gcd u (Nat.gcd v w) = Nat.gcd v (Nat.gcd u w) := by
  rw [← Nat.gcd_assoc, Nat.gcd_comm u v, Nat.gcd_assoc]

theorem IsPerfectCuboid.all_edge_power_bound (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge u = p^k*m) : p^k ≤ m^2 := by
  rcases hu with rfl | rfl | rfl
  · exact h.prime_power_bound hprim hp hk ha
  · have h' : IsPerfectCuboid u a c := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u a c := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_power_bound hprim' hp hk ha
  · have h' : IsPerfectCuboid u b a := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u b a := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_power_bound hprim' hp hk ha

end EulerBrick

#print axioms EulerBrick.IsPerfectCuboid.local_power_bound
#print axioms EulerBrick.IsPerfectCuboid.prime_power_bound
#print axioms EulerBrick.IsPerfectCuboid.all_edge_power_bound


namespace EulerBrick

variable {a b c : ℕ+} {p k m : ℕ}

theorem IsPerfectCuboid.power_cube (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (hp : p.Prime) (hk : 0 < k)
    (ha : p^k ∣ normalizedEdge a) : (p^k)^3 ≤ normalizedEdge a ^ 2 := by
  obtain ⟨m, hm⟩ := ha
  have hb := h.prime_power_bound hprim hp hk hm
  rw [hm, mul_pow]
  nlinarith only [Nat.mul_le_mul_left ((p^k)^2) hb]

theorem IsPerfectCuboid.common_factor_forced (h : IsPerfectCuboid a b c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge a = p^k*m)
    (hbad : m^2 < p^k) : p ∣ (a : ℕ) ∧ p ∣ (b : ℕ) ∧ p ∣ (c : ℕ) := by
  have hd : p ∣ normalizedEdge a := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) hk.ne') _
  refine ⟨dvd_trans hd (normalizedEdge_dvd a), ?_⟩
  by_contra hu
  exact not_le_of_gt hbad (h.local_power_bound hp hk ha hu)

theorem example_family (hprim : Primitive a b c) (hk : 7 ≤ k)
    (ha : normalizedEdge a = 3^k * 35) : ¬ IsPerfectCuboid a b c := by
  intro h
  have hb := h.prime_power_bound hprim (by decide : Nat.Prime 3) (by omega : 0 < k) ha
  have hl : 3^7 ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
  norm_num at hb hl
  omega

end EulerBrick

#print axioms EulerBrick.IsPerfectCuboid.power_cube
#print axioms EulerBrick.IsPerfectCuboid.common_factor_forced
#print axioms EulerBrick.example_family
