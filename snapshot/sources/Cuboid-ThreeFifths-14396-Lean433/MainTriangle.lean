import PrimaryBound

/-! Insert the actual factors from the given right triangles.
No orientation of the prime at the third factor is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
namespace Sharper
variable {p q Q n x y z s t H D E A B L S j Z : ℕ}

variable (U : Pair (Q*n) x) (V : Pair (Q*n) y) (W : Pair (Q*n) z)
  (K : Wide p q Q n) (cn : Q.Coprime n)

theorem upper_of_sum {a b c : ℕ} (h : a^2+b^2=c^2+S) :
    S ≤ 2*a^2 ∨ S ≤ 2*b^2 := by omega

include K cn in
theorem together (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y)
    (ux : ¬p ∣ x) (uy : ¬p ∣ y) (sp : 0 < S) (sm : S ≤ 2*n^2)
    (cost : S ≤ 2*U.d^2)
    (ds : U.d^2+V.d^2=W.d^2+S)
    (es : S+U.e^2+V.e^2=W.e^2+2*Q*n) :
    Q^2 ≤ 32*n^3 := by
  obtain ⟨s,ps,u,a,_⟩ := U.paramWide K hx ux
  obtain ⟨t,_,v,b,cop⟩ := V.paramWide K hy uy
  have st : s ≤ t := by
    by_contra! lt
    have e := Nat.mul_lt_mul_of_pos_left lt U.pd
    have := Nat.mul_le_mul_right t (U.antitone V hxy)
    omega
  have F : Data Q n U.d V.d W.d W.e s t (t^2+s^2) S := by
    refine ⟨a,b,ps,st,cop,W.pd,W.prod,by have := pow_pos ps 2;omega,sp,sm,.inr cost,
      .inl ⟨rfl,?_,?_⟩⟩
    · nlinarith only [congrArg (·^2) a,congrArg (·^2) b,congrArg (s^2 * ·) ds]
    rw [u,v] at es
    nlinarith only [es]
  exact F.three_fifths K cn

include K cn in
theorem separate (hx : 0 < x) (hz : 0 < z) (hxz : x < z)
    (ux : ¬p ∣ x) (uz : ¬p ∣ z) (sp : 0 < S) (sm : S ≤ 2*n^2)
    (ds : U.d^2+V.d^2=W.d^2+S)
    (es : S+U.e^2+V.e^2=W.e^2+2*Q*n) :
    Q^2 ≤ 32*n^3 := by
  obtain ⟨s,ps,u,a,_⟩ := U.paramWide K hx ux
  obtain ⟨t,_,w,b,cop⟩ := W.paramWide K hz uz
  have st : s < t := by
    have k := U.increasing W hxz
    rw [u,w] at k
    exact Nat.lt_of_mul_lt_mul_left k
  have st' := Nat.pow_lt_pow_left st (show 2 ≠ 0 by decide)
  let H := t^2-s^2
  have m : H+s^2 = t^2 := Nat.sub_add_cancel st'.le
  have F : Data Q n U.d W.d V.d V.e s t H S := by
    refine ⟨a,b,ps,st.le,cop,V.pd,V.prod,by unfold H;omega,sp,sm,
      (upper_of_sum ds).symm,.inr ⟨m,?_,?_⟩⟩
    · nlinarith only [congrArg (·^2) a,congrArg (·^2) b,
        congrArg (s^2 * ·) ds,congrArg (W.d^2 * ·) m]
    rw [u,w] at es
    nlinarith only [es,congrArg (Q^2 * ·) m]
  exact F.three_fifths K cn

include U V W K cn in
theorem oriented (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z)
    (hxyz : x^2+y^2=z^2) (hu : ¬(p ∣ x ∧ p ∣ y)) :
    Q^2 ≤ 32*n^3 := by
  have u := smallWide U V W K hx hxy hyz hxyz hu
  have v := U.antitone V hxy
  have w := V.antitone W hyz.le
  let S := U.d^2+V.d^2-W.d^2
  have ds : U.d^2+V.d^2=W.d^2+S := by
    have := Nat.pow_le_pow_left w 2
    unfold S
    omega
  have es : S+U.e^2+V.e^2=W.e^2+2*Q*n := by
    linarith only [ds,U.identity V W hxyz]
  have sp : 0 < S := by have := pow_pos U.pd 2;have := Nat.pow_le_pow_left w 2;omega
  have cost : S ≤ 2*U.d^2 := by have := Nat.pow_le_pow_left v 2;omega
  have sm : S ≤ 2*n^2 := by have := Nat.pow_le_pow_left u 2;omega
  have hy := hx.trans_le hxy
  have hz := hy.trans hyz
  rcases two_units K.prime hxyz hu with ⟨ux,uy⟩|⟨ux,uz⟩|⟨uy,uz⟩
  · exact together U V W K cn hx hy hxy ux uy sp sm cost ds es
  · exact separate U V W K cn hx hz (hxy.trans_lt hyz) ux uz sp sm ds es
  exact separate V U W K cn hy hz hyz uy uz sp sm (by linarith only [ds]) (by linarith only [es])

include U V W K cn in
theorem nonoriented (hx : 0 < x) (hy : 0 < y)
    (hxyz : x^2+y^2=z^2) (hu : ¬(p ∣ x ∧ p ∣ y)) :
    Q^2 ≤ 32*n^3 := by
  have aux {a b : ℕ} (ha : 0 < a) (h : a^2+b^2 = z^2) : b < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    have := pow_pos ha 2
    omega
  rcases le_total x y with hxy|hyx
  · exact oriented U V W K cn hx hxy (aux hx hxyz) hxyz hu
  rw [add_comm] at hxyz
  exact oriented V U W K cn hy hyx (aux hy hxyz) hxyz (fun h => hu h.symm)

#print axioms together
#print axioms separate
#print axioms nonoriented
end Sharper
end PowerBound
