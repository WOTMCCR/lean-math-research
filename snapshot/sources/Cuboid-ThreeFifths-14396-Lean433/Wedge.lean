import AllUnits

/-! The exceptional interval m<p<√2 m forces an integral secondary
triangle with denominators whose product is a multiple of m². -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000

namespace PowerBound
variable {p Q n S x y z s t u A B C h r R P : ℕ}

structure Wedge (n r s t u : ℕ) : Prop where
  np : 0<n
  rp : 0<r
  sp : 0<s
  st : s≤t
  tu : t<u
  eq : s^2+t^2 = u^2+1
  div : n ∣ s*t*u
  gap : r*s^2 < n
  sq : ∃ R, R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2
  sd : s ∣ n
  td : t ∣ n
  ud : u ∣ n
  full : ∀ w, s ∣ w → t ∣ w → u ∣ w → n ∣ w

theorem max_denominator (cq : n.Coprime Q) (hn : n<Q)
    (sa : A*s=n) (tb : B*t=n) (uc : C*u=n)
    (eq : A^2+B^2+Q^2=C^2+2*Q*n) :
    ∀ W, s ∣ W → t ∣ W → u ∣ W → n ∣ W := by
  intro W sub tv uw
  obtain ⟨i,hs⟩ := sub
  obtain ⟨j,ht⟩ := tv
  obtain ⟨k,hu⟩ := uw
  obtain ⟨v,qv⟩ := Nat.exists_eq_add_of_le hn.le
  have e : v^2 + A^2 + B^2 = n^2+C^2 := by
    rw [qv] at eq
    nlinarith only [eq]
  have a : A*W=n*i := by rw [hs,←mul_assoc,sa]
  have b : B*W=n*j := by rw [ht,←mul_assoc,tb]
  have c : C*W=n*k := by rw [hu,←mul_assoc,uc]
  have f : (v*W)^2+n^2*(i^2+j^2) = n^2*(W^2+k^2) := by
    nlinarith only [congrArg (· * W^2) e,congrArg (·^2) a,congrArg (·^2) b,congrArg (·^2) c]
  have dw : n ∣ v*W := by
    apply (Nat.pow_dvd_pow_iff (show 2 ≠ 0 by decide)).mp
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (n^2) (i^2+j^2))).mpr
    rw [f]
    exact Nat.dvd_mul_right _ _
  have qw : n ∣ Q*W := by rw [qv,add_mul]; exact Nat.dvd_add (Nat.dvd_mul_right _ _) dw
  exact cq.dvd_of_dvd_mul_left qw

theorem floor_relation (hn : n<Q) (hs : 0<S) (hb : S<2*Q*n)
    (e : Q^2*(s^2+t^2)+S=Q^2*u^2+2*Q*n) :
    s^2+t^2=u^2+1 ∧ S+Q^2=2*Q*n := by
  have hgt : u^2 < s^2+t^2 := by
    by_contra! hle
    have := Nat.mul_le_mul_left (Q^2) hle
    omega
  have hlt : s^2+t^2 < u^2+2 := by
    by_contra! hle
    have lt := Nat.mul_lt_mul_of_pos_left hn (show 0<Q by omega)
    nlinarith only [lt,e,hs,Nat.mul_le_mul_left (Q^2) hle]
  have m : s^2+t^2=u^2+1 := by omega
  rw [m,mul_add,mul_one] at e
  exact ⟨m,by omega⟩

theorem wedge_divisibility (np : 0<n) (cq : n.Coprime Q) (hn : n<Q)
    (sa : A*s=n) (tb : B*t=n) (uc : C*u=n)
    (eq : A^2+B^2+Q^2=C^2+2*Q*n) :
    n ∣ s*t*u ∧ ∃ R, R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2 := by
  obtain ⟨v,qv⟩ := Nat.exists_eq_add_of_le hn.le
  have e : v^2 + A^2 + B^2 = n^2+C^2 := by
    rw [qv] at eq
    nlinarith only [eq]
  let W := s*t*u
  have a : A*W=n*(t*u) := by unfold W;rw [←sa];ring
  have b : B*W=n*(s*u) := by unfold W;rw [←tb];ring
  have c : C*W=n*(s*t) := by unfold W;rw [←uc];ring
  have f : (v*W)^2+n^2*((t*u)^2+s^2*u^2) = n^2*(W^2+s^2*t^2) := by
    nlinarith only [congrArg (· * W^2) e,congrArg (·^2) a,congrArg (·^2) b,congrArg (·^2) c]
  have dw : n ∣ v*W := by
    apply (Nat.pow_dvd_pow_iff (show 2 ≠ 0 by decide)).mp
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (n^2) ((t*u)^2+s^2*u^2))).mpr
    rw [f]
    exact Nat.dvd_mul_right _ _
  have qw : n ∣ Q*W := by rw [qv,add_mul]; exact Nat.dvd_add (Nat.dvd_mul_right _ _) dw
  refine ⟨cq.dvd_of_dvd_mul_left qw,?_⟩
  obtain ⟨R,hr⟩ := dw
  refine ⟨R,?_⟩
  rw [hr,mul_pow] at f
  apply Nat.eq_of_mul_eq_mul_left (pow_pos np 2)
  unfold W at f
  nlinarith only [f]

theorem wedge_aux (np : 0<n) (hn : n<Q) (cq : n.Coprime Q)
    (sp : 0<s) (st : s≤t) (tu : t<u)
    (sa : A*s=n) (tb : B*t=n) (uc : C*u=n) (ba : B ≤ A)
    (hs : 0<S) (hb : S<2*Q*n) (d : A^2+B^2=C^2+S)
    (e : Q^2*(s^2+t^2)+S=Q^2*u^2+2*Q*n) :
    Q < 2*n ∧ Wedge n (2*n-Q) s t u := by
  obtain ⟨ee,es⟩ := floor_relation hn hs hb e
  have lt : Q < 2*n := by
    by_contra! hle
    nlinarith only [Nat.mul_le_mul_left Q hle,es,hs]
  obtain ⟨div,sq⟩ := wedge_divisibility np cq hn sa tb uc (by omega)
  refine ⟨lt,np,Nat.sub_pos_of_lt lt,sp,st,tu,ee,div,?_,sq,
    ⟨A,by rw [←sa,mul_comm]⟩,⟨B,by rw [←tb,mul_comm]⟩,⟨C,by rw [←uc,mul_comm]⟩,
    max_denominator cq hn sa tb uc (by omega)⟩
  have sS : S=(2*n-Q)*Q := by
    nlinarith only [es,congrArg (· * Q) (Nat.sub_add_cancel lt.le)]
  have s2 : 2 ≤ s := by
    by_contra! ls
    rw [show s=1 by omega,one_pow] at ee
    have := Nat.pow_lt_pow_left tu (show 2 ≠ 0 by decide)
    omega
  have small : B^2 ≤ 2*C^2 := by
    have su := Nat.pow_le_pow_left st 2
    have lt : u^2 ≤ 2*t^2 := by omega
    have b := Nat.mul_le_mul_left (B^2) lt
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (sp.trans_le (st.trans tu.le)) 2)
    nlinarith only [b,congrArg (·^2) tb,congrArg (·^2) uc]
  have l : 2*S≤3*A^2 := by linarith only [d,small,Nat.pow_le_pow_left ba 2]
  have ls : 2*S*s^2 ≤ 3*n^2 := by
    nlinarith only [Nat.mul_le_mul_right (s^2) l,congrArg (·^2) sa]
  have big : 3*n < 2*Q := by
    have ss := Nat.mul_le_mul_left (2*S) (Nat.pow_le_pow_left s2 2)
    have n1 := Nat.mul_le_mul_left (2*n-Q) hn.le
    have r4 : 8*(2*n-Q)*n ≤ 3*n^2 := by nlinarith only [sS,ls,ss,n1]
    have r2 : 2*(2*n-Q)< n := by
      apply Nat.lt_of_mul_lt_mul_left (a:=4*n)
      nlinarith only [r4,pow_pos np 2]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=3*n)
  have h := Nat.mul_lt_mul_of_pos_right big
    (Nat.mul_pos (Nat.sub_pos_of_lt lt) (pow_pos sp 2))
  nlinarith only [h,ls,congrArg (· * s^2) sS]

theorem wedge_of_pairs (K : Near p Q n) (cq : n.Coprime Q)
    (U : Pair (Q*n) x) (V : Pair (Q*n) y) (W : Pair (Q*n) z)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hxyz : x^2+y^2=z^2)
    (hu : ¬(p ∣ x ∧ p ∣ y)) : Q < 2*n ∧ ∃ s t u, Wedge n (2*n-Q) s t u := by
  obtain ⟨ux,uy,uz⟩ := all_units K U V W hx hy hxyz hu
  have yz : y < z := by
    by_contra! b
    have := Nat.pow_le_pow_left b 2
    have := pow_pos hx 2
    omega
  obtain ⟨s,a,sa,_⟩ := U.near_take K hx ux
  obtain ⟨t,b,tb,_⟩ := V.near_take K hy uy
  obtain ⟨u,c,uc,_⟩ := W.near_take K (hy.trans yz) uz
  have ba := U.antitone V hxy
  have st : s ≤ t := by
    by_contra! h
    nlinarith only [sa,tb,Nat.mul_le_mul_right t ba,Nat.mul_lt_mul_of_pos_left h U.pd]
  have tu : t<u := by
    have m := V.increasing W yz
    rw [b,c] at m
    exact Nat.lt_of_mul_lt_mul_left m
  have sp : 0<s := by
    by_contra! zz
    rw [show s=0 by omega,mul_zero] at sa
    exact (ne_of_gt K.pos) sa.symm
  let S := U.d^2+V.d^2-W.d^2
  have a' := Nat.pow_le_pow_left (V.antitone W yz.le) 2
  have d : U.d^2+V.d^2=W.d^2+S := by unfold S;omega
  have e : U.e^2+V.e^2+S=W.e^2+2*Q*n := by linarith only [d,U.identity V W hxyz]
  have hs : 0 < S := by have := pow_pos U.pd 2;omega
  have hb : S < 2*Q*n := by linarith only [d,U.narrow hx,V.narrow hy,Nat.zero_le (W.d^2)]
  rw [a,b,c,mul_pow,mul_pow,mul_pow,←mul_add] at e
  obtain ⟨lt,wr⟩ := wedge_aux K.pos K.large cq sp st tu sa tb uc ba hs hb d e
  exact ⟨lt,s,t,u,wr⟩

#print axioms max_denominator
#print axioms floor_relation
#print axioms wedge_divisibility
#print axioms wedge_of_pairs
end PowerBound
