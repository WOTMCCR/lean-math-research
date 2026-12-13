import Approximate

/-! A second-order integrality gap. The number 4Hj² is a multiple
of Q. Comparing it with Qs⁴ produces a power saving. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
variable {p q Q n x y z s t H D E A B L S j Z : ℕ}

theorem small_end (hn : 0 < n) (h : Q^2 ≤ 8*n^3) : Q^4 ≤ 256*n^7 := by
  have h1 := Nat.pow_le_pow_left h 2
  have h2 : n^6 ≤ n^7 := Nat.pow_le_pow_right hn (by decide)
  nlinarith only [h1,h2,Nat.zero_le (n^7)]

theorem next_multiple {a b u : ℕ} (ha : u ∣ a) (hb : u ∣ b) (lt : a < b) :
    a + u ≤ b := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have : a+1 ≤ b := Nat.lt_of_mul_lt_mul_left lt
  simpa only [mul_add,mul_one] using Nat.mul_le_mul_left u this

namespace Approx
variable (F : Approx Q n s t H Z L)
include F

theorem close_square (h : ∃ w, Q*H=w^2) : Q^2 ≤ 8*n^3 := by
  obtain ⟨w,e⟩ := h
  have small : w ≤ 2*n := by
    have := F.le
    have := F.lp
    rcases F.alt with ⟨_,z⟩|⟨_,z⟩
    · have ne : Z < w := by
        by_contra! cmp
        have := Nat.pow_le_pow_left cmp 2
        omega
      have v1 := Nat.mul_le_mul_right Z (show Z+1 ≤ w from ne)
      have v2 := Nat.mul_le_mul_left w (show Z+1 ≤ w from ne)
      nlinarith only [v1,v2,z,e,F.le]
    have ne : w < Z := by
      by_contra! cmp
      have := Nat.pow_le_pow_left cmp 2
      omega
    nlinarith only [Nat.pow_le_pow_left (show w+1 ≤ Z from ne) 2,z,e,F.le,Nat.zero_le w]
  have up := Nat.pow_le_pow_left small 2
  rw [← e] at up
  nlinarith only [Nat.mul_le_mul_left Q F.hard,Nat.mul_le_mul_left (2*n) up]

theorem exact_gap (h : 4*H*j^2=Q*s^4) : Q^2 ≤ 8*n^3 := by
  have hz : 0 < j := by
    by_contra! bad
    have eq : Q*s^4=0 := by rw [← h,show j=0 by omega];ring
    exact (ne_of_gt (Nat.mul_pos F.Qpos (pow_pos F.pos 4))) eq
  have prod : (2*j)^2 * (Q*H) = (Q*s^2)^2 := by
    nlinarith only [congrArg (Q * ·) h]
  have d : 2*j ∣ Q*s^2 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact ⟨Q*H,prod.symm⟩
  obtain ⟨w,e⟩ := d
  apply F.close_square
  refine ⟨w,Nat.mul_left_cancel (pow_pos (Nat.mul_pos (show 0 < 2 by decide) hz) 2) ?_⟩
  rw [prod,e,mul_pow]

theorem gap_bound {q : ℕ} (sq : Q=q^2)
    (jm : j ≤ q*s)
    (alt : (H = t^2+s^2 ∧ 2*q*t*j+j^2+L = Q*s^2) ∨
     (H+s^2 = t^2 ∧ 2*q*t*j+L = Q*s^2+j^2)) :
    4*Q*H*j^2 ≤ Q^2*s^4+4*Q*s^2*(j^2+L) ∧
    Q^2*s^4 ≤ 4*Q*H*j^2+4*Q*s^2*(j^2+L) := by
  have small : j^2+L ≤ 2*Q*s^2 := by
    have jj := Nat.pow_le_pow_left jm 2
    rw [mul_pow,←sq] at jj
    have qq := Nat.mul_le_mul_left Q (show 1 ≤ s^2 from pow_pos F.pos 2)
    linarith only [jj,qq,F.le,F.base]
  have b := Nat.mul_le_mul_right (j^2+L) small
  rcases alt with ⟨m,h⟩|⟨m,h⟩
  · have id : 4*Q*H*j^2 + 2*Q*s^2*L =
        Q^2*s^4 + 2*Q*s^2*j^2 + (j^2+L)^2 := by
      rw [m,sq]
      rw [sq] at h
      nlinarith only [congrArg (·^2) h,congrArg (· * (j^2+L)) h]
    constructor <;> nlinarith only [id,b,Nat.zero_le (Q*s^2*L),Nat.zero_le (Q*s^2*j^2),
      Nat.zero_le ((j^2+L)^2)]
  have id : 4*Q*H*j^2 + 2*Q*s^2*(j^2+L)+2*j^2*L = Q^2*s^4+j^4+L^2 := by
    rw [sq]
    rw [sq] at h
    nlinarith only [congrArg (·^2) h,congrArg (· * L) h,
      congrArg (fun w : ℕ => 4*q^2*w*j^2) m]
  constructor <;> nlinarith only [id,b,Nat.zero_le (Q*s^2*L),Nat.zero_le (Q*s^2*j^2),
    Nat.zero_le (j^2*L),Nat.zero_le (j^4),Nat.zero_le (L^2)]

theorem quantitative {q : ℕ} (sq : Q=q^2) :
    Q^2 ≤ 8*n^3 ∨ Q ≤ 32*n*s^6 := by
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
  · nlinarith only [low,Nat.mul_le_mul_left (16*n) (Nat.pow_le_pow_right F.pos
      (show 2 ≤ 6 by decide)),Nat.zero_le (n*s^6)]
  have cmp' : Q ≤ 8*s^2*j^2 := by
    nlinarith only [cmp,low,Nat.mul_le_mul_left (s^2) F.le]
  have ts : t^2 ≤ 8*s^6 := by
    apply Nat.le_of_mul_le_mul_left _ F.Qpos
    have v := Nat.pow_le_pow_left tj 2
    rw [mul_pow,mul_pow,←sq] at v
    nlinarith only [Nat.mul_le_mul_left (t^2) cmp',Nat.mul_le_mul_left (8*s^2) v]
  nlinarith only [F.hard,Nat.mul_le_mul_left (2*n) F.hbound,Nat.mul_le_mul_left (4*n) ts]

end Approx

namespace Data
variable (F : Data Q n A B D E s t H S) (K : Wide p q Q n)
include F K

theorem bound : Q^4 ≤ 256*n^7 := by
  obtain ⟨Z,L,C⟩ := F.approximate K
  have le := Nat.le_of_dvd F.sp (F.residue K)
  rcases F.alt with alt|alt
  · have small : Q^2 ≤ 8*n^3 := by
      nlinarith only [Nat.mul_le_mul_left Q C.hard,
        Nat.mul_le_mul_right (2*n*H) (le.trans alt),Nat.mul_le_mul_left (4*n) (F.squeeze K)]
    exact small_end K.normal small
  have b : Q*s^2 ≤ 2*n^2 := by
    have e := congrArg (·^2) F.sa
    nlinarith only [Nat.mul_le_mul_right (s^2) (le.trans alt),e]
  rcases C.quantitative K.square with h|h
  · exact small_end K.normal h
  nlinarith only [Nat.mul_le_mul_right (Q^3) h,
    Nat.mul_le_mul_left (32*n) (Nat.pow_le_pow_left b 3)]

end Data
#print axioms Approx.exact_gap
#print axioms Approx.gap_bound
#print axioms Approx.quantitative
#print axioms Data.bound
end PowerBound
