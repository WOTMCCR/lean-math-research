import ConjectureE
import Mathlib.Data.Nat.Factorization.PrimePow

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace EulerBrick

variable {a b c : ℕ+} {p k : ℕ}

theorem even_partner {u b d : ℕ} (hu : Odd u) (h : (2*u)^2+b^2=d^2) : 2 ∣ b := by
  have table : ∀ i j k : Fin 8, i.val%2=1 →
      ((2*i.val)^2+j.val^2)%8=k.val^2%8 → j.val%2=0 := by decide +kernel
  let i : Fin 8 := ⟨u%8,Nat.mod_lt _ (by decide)⟩
  let j : Fin 8 := ⟨b%8,Nat.mod_lt _ (by decide)⟩
  let l : Fin 8 := ⟨d%8,Nat.mod_lt _ (by decide)⟩
  obtain ⟨m,hm⟩ := hu
  have hi : i.val%2=1 := by unfold i; simp only; omega
  have hmod : ((2*i.val)^2+j.val^2)%8=l.val^2%8 := by
    change ((2*(u%8))^2+(b%8)^2)%8=(d%8)^2%8
    have hh := congrArg (fun n : ℕ => n%8) h
    change ((2*u)^2+b^2)%8=d^2%8 at hh
    rw [Nat.add_mod,Nat.pow_mod (2*u),Nat.mul_mod 2 u,Nat.pow_mod b,Nat.pow_mod d] at hh
    rw [Nat.add_mod,Nat.pow_mod (2*(u%8)),Nat.mul_mod 2 (u%8),Nat.mod_mod]
    exact hh
  have hj := table i j l hi hmod
  unfold j at hj
  simp only at hj
  omega

theorem half_square {u v d : ℕ} (h : (2*u)^2+(2*v)^2=d^2) : ∃ z, u^2+v^2=z^2 := by
  have hd : 2 ∣ d := Nat.prime_two.dvd_of_dvd_pow (n:=2)
    ⟨2*(u^2+v^2),by rw [← h]; ring⟩
  obtain ⟨z,rfl⟩ := hd
  exact ⟨z,by nlinarith only [h]⟩

theorem IsEulerBrick.not_twice_first (h : IsEulerBrick a b c) (hp : p.Prime) (k : ℕ) :
    (a:ℕ) ≠ 2*p^k := by
  intro he
  rcases hp.eq_two_or_odd with h2|hodd
  · subst p
    exact h.no_prime_power a (Or.inl rfl) Nat.prime_two (k+1) (by rw [pow_succ',he])
  have hb : 0 < (b:ℕ) := b.2
  have hc : 0 < (c:ℕ) := c.2
  simp only [IsEulerBrick,squareNat,PNat.add_coe,PNat.pow_coe,he] at h
  obtain ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ := h
  have hu : Odd (p^k) := (show Odd p from ⟨p/2,by omega⟩).pow
  obtain ⟨x,hx⟩ := even_partner hu hd
  obtain ⟨y,hy⟩ := even_partner hu he
  rw [hx] at hd hf hb
  rw [hy] at he hf hc
  obtain ⟨_,hd'⟩ := half_square hd
  obtain ⟨_,he'⟩ := half_square he
  obtain ⟨_,hf'⟩ := half_square hf
  obtain ⟨_,m,s,_,hm,hs,hq⟩ := PrimeBrick.edge_equation hp
    (by omega : 0<x) (by omega : 0<y) hd' he' hf'
  exact PerfectCuboid.BrickPrimePower.no_brick_eq hp hm hs hq

theorem IsEulerBrick.no_twice (h : IsEulerBrick a b c) (u : ℕ+)
    (hu : u=a ∨ u=b ∨ u=c) (hp : p.Prime) (k : ℕ) : (u:ℕ) ≠ 2*p^k := by
  rcases hu with rfl|rfl|rfl
  · exact h.not_twice_first hp k
  · have h' : IsEulerBrick u a c := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact h'.not_twice_first hp k
  · have h' : IsEulerBrick u b a := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact h'.not_twice_first hp k

theorem IsEulerBrick.two_prime_factors (h : IsEulerBrick a b c) (u : ℕ+)
    (hu : u=a ∨ u=b ∨ u=c) {r : ℕ} (hr : (u:ℕ)=r ∨ (u:ℕ)=2*r) :
    2 ≤ r.primeFactors.card := by
  have hne (p k : ℕ) (hp : p.Prime) : r ≠ p^k := by
    intro hz
    rcases hr with h1|h1
    · exact h.no_prime_power u hu hp k (by rw [h1,hz])
    · exact h.no_twice u hu hp k (by rw [h1,hz])
  have hn := hne 2 0 Nat.prime_two
  rw [pow_zero] at hn
  have hr2 : 2 ≤ r := by
    have hu0 : 0 < (u:ℕ) := u.2
    rcases hr with h1|h1 <;> rw [h1] at hu0 <;> omega
  apply Finset.one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hr2).mp
  rintro ⟨p,k,hp,_,hk⟩
  exact hne p k (Nat.prime_iff.mpr hp) hk.symm

theorem sharp_odd : IsEulerBrick 85 132 720 ∧ (85:ℕ).primeFactors.card = 2 := by
  constructor
  · simp only [IsEulerBrick, squareNat, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]
    exact ⟨⟨157, by decide⟩, ⟨725, by decide⟩, ⟨732, by decide⟩⟩
  · decide +kernel

theorem sharp_even : IsEulerBrick 44 117 240 ∧ (22:ℕ).primeFactors.card = 2 :=
  ⟨euler_example,by decide +kernel⟩

#print axioms IsEulerBrick.no_twice
#print axioms IsEulerBrick.two_prime_factors
#print axioms sharp_odd
#print axioms sharp_even

end EulerBrick
