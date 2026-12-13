import Matveev.Statement
import Scale
import Coeff
import Shape
import Source

set_option autoImplicit false
set_option maxHeartbeats 5500000

namespace PrimeBrick.Logs

open Real

theorem orbit_impossible {x n v : ℕ} (hx : 1333 ≤ x) (hn : n < v) (hv : 4 ≤ v)
    (hlarge : x^8 < 226800*v)
    (h : ((x:ℤ)^2-1)*w ((x:ℤ)^2) n = ((x:ℤ)^2+1)*((x:ℤ)^2)^v-2) : False := by
  let y := √((x:ℝ)^2+1)
  have hy : y^2=(x:ℝ)^2+1 := sq_sqrt (by positivity)
  have hy0 : 0 ≤ y := sqrt_nonneg _
  obtain ⟨K,hK,z,hD,he,hz⟩ := root_field hy
  let σ : K →+* ℝ := K.val.toRingHom
  have hσ : σ z=y := he
  have hσ0 : 0 ≤ σ z := by rw [hσ]; exact hy0
  obtain ⟨hne,hhi⟩ := orbit_approx hx hy hy0 h
  have hmap : σ (∏ i, args x z i ^ exps n v i) = approx x y n v := by
    rw [mapped,hσ]
  have hne' : ∏ i, args x z i ^ exps n v i ≠ 1 := by
    intro h1
    apply hne
    rw [← hmap,h1,map_one]
  have hlow := Matveev.matveev_real σ (n:=3) (by decide) (args x z)
    (args_pos σ hx hσ0) (exps n v) (sizes x) (sizes_ok σ hD hx hz)
    (2*v : ℝ) (exps_bound hn) hne'
  rw [hmap,sizes_prod] at hlow
  have hdeg : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  apply contra (D:=(Module.finrank ℚ K:ℝ)) (by exact_mod_cast hdeg)
    (by exact_mod_cast hD) (by exact_mod_cast hx : 1333 ≤ (x:ℝ))
    (by exact_mod_cast hv : 4 ≤ (v:ℝ)) (by exact_mod_cast hlarge) hhi
  simpa only [Matveev.CReal, Nat.cast_ofNat] using hlow

#print axioms Matveev.matveev_real
#print axioms orbit_impossible

end PrimeBrick.Logs

namespace PerfectCuboid.BrickPrimePower

theorem no_brick_eq {p m s : ℕ} (hp : p.Prime) (hm : 0 < m) (hs : 0 < s) :
    ¬ BrickEq p m s := by
  intro h
  obtain ⟨_, _, _, hn, hv, hx, hl, hw⟩ := h.shape hp hm hs
  exact PrimeBrick.Logs.orbit_impossible hx hn hv hl hw

theorem no_equation {p : ℕ} (hp : p.Prime) :
    ¬ ∃ m s, 0 < m ∧ 0 < s ∧ BrickEq p m s := by
  rintro ⟨m,s,hm,hs,h⟩
  exact no_brick_eq hp hm hs h

theorem conjecture_E {p : ℕ} (hp : p.Prime) :
    ¬ ∃ k b c, IsEulerBrick (p ^ k) b c := by
  exact fun h => no_equation hp (exists_equation hp h)

#print axioms no_brick_eq
#print axioms no_equation
#print axioms conjecture_E

end PerfectCuboid.BrickPrimePower

namespace EulerBrick

variable {a b c : ℕ+} {p : ℕ}

theorem IsEulerBrick.no_prime_power (h : IsEulerBrick a b c)
    (u : ℕ+) (hu : u=a ∨ u=b ∨ u=c) (hp : p.Prime) (k : ℕ) : (u : ℕ) ≠ p^k := by
  have main {x y z : ℕ+} (g : IsEulerBrick x y z) : (x:ℕ) ≠ p^k := by
    intro he
    obtain ⟨_,_,m,s,_,hm,hs,_,eq⟩ := g.power_edge_condition hp he
    exact PerfectCuboid.BrickPrimePower.no_brick_eq hp hm hs eq
  rcases hu with rfl|rfl|rfl
  · exact main h
  · have h' : IsEulerBrick u a c := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact main h'
  · have h' : IsEulerBrick u b a := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact main h'

#print axioms IsEulerBrick.no_prime_power

end EulerBrick
