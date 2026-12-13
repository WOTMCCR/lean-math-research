import Secondary

/-! Split the prime power Q = a b so that a divides both D² and H
while b divides L. Compare a² and b, both powers of the same prime. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
namespace PowerBound
namespace ErrorPair
variable {p j q Q n H D L M X a b N : ℕ}

theorem gcd_side (hp : p.Prime) (h2 : a.gcd b ∣ N)
    (h : p^j ∣ a*b) : p^j ∣ N*a ∨ p^j ∣ N*b := by
  obtain ⟨r,s,cp,eq1,eq2⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  by_cases pr : p ∣ r
  · have ps : ¬p ∣ s := by
      intro k
      have d := Nat.dvd_gcd pr k
      rw [cp.gcd_eq_one] at d
      exact hp.not_dvd_one d
    have f := (hp.coprime_pow_of_not_dvd (m:=j) ps).symm
    have h' : p^j ∣ g*a*s := by
      rw [eq2] at h
      exact (show a*(s*g)=g*a*s by ring) ▸ h
    exact Or.inl (dvd_trans (f.dvd_of_dvd_mul_right h') (mul_dvd_mul_right h2 _))
  have f : (p^j).Coprime r := (hp.coprime_pow_of_not_dvd pr).symm
  have h' : p^j ∣ r*(g*b) := by rw [eq1,mul_assoc] at h;exact h
  exact Or.inr (dvd_trans (f.dvd_of_dvd_mul_left h') (mul_dvd_mul_right h2 _))


theorem split (dh : Q ∣ H*L) (dd : Q ∣ D^2*L) :
    ∃ a b, a*b=Q ∧ a ∣ H ∧ a ∣ D^2 ∧ b ∣ L := by
  have div := Nat.dvd_gcd dh dd
  rw [Nat.gcd_mul_right] at div
  obtain ⟨a,b,da,db,e⟩ := Nat.dvd_mul.mp div
  exact ⟨a,b,e,dvd_trans da (Nat.gcd_dvd_left _ _),dvd_trans da (Nat.gcd_dvd_right _ _),db⟩

theorem compare_powers (K : Wide p q Q n) (e : a*b=Q) : a^2 ∣ b ∨ b ∣ a^2 := by
  obtain ⟨k,hk⟩ := K.power
  rw [K.square,hk,←pow_mul] at e
  obtain ⟨i,_,ha⟩ := (Nat.dvd_prime_pow K.prime).mp (show a ∣ p^(k*2) from ⟨b,e.symm⟩)
  obtain ⟨j,_,hb⟩ := (Nat.dvd_prime_pow K.prime).mp
    (show b ∣ p^(k*2) from ⟨a,e.symm.trans (mul_comm _ _)⟩)
  rw [ha,hb,←pow_mul]
  exact (le_total (i*2) j).imp (Nat.pow_dvd_pow p) (Nat.pow_dvd_pow p)

theorem flat (K : Wide p q Q n) (cop : Q.Coprime n)
    (sum : M+L=2*n) (lp : 0<L) (e : a*b=Q) (db : b ∣ L)
    (h : a^2 ∣ L*(2*n+M)) : Q^2 ≤ 32*n^3 := by
  have da : a ∣ Q := ⟨b,e.symm⟩
  have cp := (cop.of_dvd_left da).pow_left 2
  have g : L.gcd (2*n+M) ∣ 4*n := by
    have d := Nat.dvd_add (Nat.gcd_dvd_left L (2*n+M)) (Nat.gcd_dvd_right L (2*n+M))
    rw [show L+(2*n+M)=4*n by omega] at d
    exact d
  have br : a^2 ∣ 4*n*L ∨ a^2 ∣ 4*n*(2*n+M) := by
    obtain ⟨k,hk⟩ := K.power
    rw [K.square,hk,←pow_mul] at da
    obtain ⟨i,_,ai⟩ := (Nat.dvd_prime_pow K.prime).mp da
    rw [ai,←pow_mul] at h ⊢
    exact gcd_side K.prime g h
  have le : a^2 ≤ 4*(2*n+M) := by
    rcases br with f|f
    · rw [show 4*n*L=4*L*n by ring] at f
      have := Nat.le_of_dvd (by omega : 0<4*L) (cp.dvd_of_dvd_mul_right f)
      omega
    rw [show 4*n*(2*n+M)=4*(2*n+M)*n by ring] at f
    exact Nat.le_of_dvd (by omega : 0<4*(2*n+M)) (cp.dvd_of_dvd_mul_right f)
  have c : a^2*b ≤ 16*n^2 := by
    have f := Nat.mul_le_mul le (Nat.le_of_dvd lp db)
    nlinarith only [f,congrArg (· * (2*n+M)) sum,Nat.zero_le (M^2)]
  have d := Nat.le_of_dvd lp db
  rw [←e]
  nlinarith only [Nat.mul_le_mul c (show b≤2*n by omega)]

theorem outside (K : Wide p q Q n) (cop : Q.Coprime n)
    (sum : M+L=2*n) (lp : 0<L) (hp : 0<H) (dh : Q ∣ H*L) (dd : Q ∣ D^2*L)
    (eq : n^2+X=D^2*H ∨ n^2=D^2*H+X) :
    Q^2 ≤ 32*n^3 ∨ Q ≤ H*(M^2+4*X) ∨ Q^2 ≤ 4*n^2*(M^2+4*X) := by
  obtain ⟨a,b,e,ha,da,db⟩ := split dh dd
  have d1 : a^2 ∣ 4*(D^2*H) := by
    rw [pow_two];exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul da ha) _
  have d2 : b ∣ L*(2*n+M) := dvd_mul_of_dvd_left db _
  by_cases same : 4*(D^2*H) = L*(2*n+M)
  · exact Or.inl (flat K cop sum lp e db (same ▸ d1))
  right
  have sides : 4*(D^2*H) + 0 = L*(2*n+M) + (M^2+4*X) ∨
      4*(D^2*H) + 4*X = L*(2*n+M) + M^2 := by
    rcases eq with f|f
    · left;nlinarith only [f,congrArg (· * (2*n+M)) sum]
    right;nlinarith only [f,congrArg (· * (2*n+M)) sum]
  have bound {r : ℕ} (c : r ∣ 4*(D^2*H)) (d : r ∣ L*(2*n+M)) : r ≤ M^2+4*X := by
    rcases sides with v|v
    · have := Wedge.div_clash c d v (by omega);omega
    have := Wedge.div_clash c d v (by omega);omega
  rcases compare_powers K e with u|u
  · right
    have l := bound d1 (dvd_trans u d2)
    have b2 := Nat.pow_le_pow_left (show b≤2*n by have := Nat.le_of_dvd lp db;omega) 2
    rw [←e]
    nlinarith only [Nat.mul_le_mul l b2]
  left
  rw [←e]
  exact Nat.mul_le_mul (Nat.le_of_dvd hp ha) (bound (dvd_trans u d1) d2)

#print axioms split
#print axioms compare_powers
#print axioms flat
#print axioms outside
end ErrorPair
end PowerBound
