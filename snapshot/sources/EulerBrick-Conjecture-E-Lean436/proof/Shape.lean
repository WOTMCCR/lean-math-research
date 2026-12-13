import Quartic

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PerfectCuboid.BrickPrimePower

open PrimeBrick

variable {p m s : ℕ}

theorem BrickEq.shape (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) :
    ∃ n v : ℕ, s=m*v ∧ n<v ∧ 4≤v ∧ 1333≤p^m ∧ (p^m)^8<226800*v ∧
      (((p^m:ℕ):ℤ)^2-1)*w (((p^m:ℕ):ℤ)^2) n =
        (((p^m:ℕ):ℤ)^2+1)*(((p^m:ℕ):ℤ)^2)^v-2 := by
  have hmin := h.base_bound hp hm hs
  have hodd := hp.odd_of_ne_two (by rintro rfl; exact BrickEq.not_two hm hs h)
  obtain ⟨t, ht⟩ := (hodd.pow : Odd (p^m))
  have hbase := power_size hp hm
  obtain ⟨r, he⟩ := h.four_dvd hp hm hs
  let v := 4*r
  have hev : s = m*v := by unfold v; rw [he]; ring
  have hr0 : 0 < r := by
    by_contra! hr'
    rw [show r = 0 by omega, mul_zero] at he
    omega
  have hv : 4 ≤ v := by unfold v; omega
  obtain ⟨F, hf⟩ := h
  have hq : 1 < (p : ℤ)^(2*s) := by have := power_size hp hs; omega
  obtain ⟨n, hn⟩ := sequence_form hp rfl hbase hq hf
  rw [hev, ← Nat.mul_assoc, pow_mul _ (2*m) v] at hn
  have hnv := index_lt (by omega) (by omega) hn
  have hex : (p : ℤ)^(2*m) = ((p^m:ℕ):ℤ)^2 := by
    rw [Nat.mul_comm 2 m, pow_mul]; push_cast; rfl
  rw [hex] at hn
  have hP : 1000000 ≤ ((p^m:ℕ):ℤ)^2 := by
    have hx : 1333 ≤ ((p^m:ℕ):ℤ) := by exact_mod_cast hmin
    nlinarith only [hx]
  have hmod : 4 ∣ ((p^m:ℕ):ℤ)^2-1 := by
    rw [ht]
    push_cast
    exact ⟨(t:ℤ)^2+t, by ring⟩
  have hlarge := ratio4 hP hmod hv hn
  rw [← pow_mul] at hlarge
  refine ⟨n,v,hev,hnv,hv,hmin,?_,hn⟩
  exact_mod_cast hlarge

theorem BrickEq.quintillion (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) : 40000000000000000000*m < s := by
  obtain ⟨n,v,he,_,_,hmin,hl,_⟩ := h.shape hp hm hs
  have hx := Nat.pow_le_pow_left hmin 8
  rw [he, Nat.mul_comm m v]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hm

#print axioms BrickEq.shape
#print axioms BrickEq.quintillion

end PerfectCuboid.BrickPrimePower
