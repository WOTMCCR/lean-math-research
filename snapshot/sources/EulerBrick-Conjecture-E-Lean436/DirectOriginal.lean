import LeanPlayground.PerfectCuboid.BrickPrimePower
import ConjectureE

set_option autoImplicit false

namespace PerfectCuboid.BrickPrimePower

theorem direct_original {p : ℕ} (hp : p.Prime) :
    ¬ ∃ k b c, IsEulerBrick (p ^ k) b c :=
  fun h => no_equation hp ((exists_isEulerBrick_prime_pow_iff hp).mp h)

#print axioms exists_isEulerBrick_prime_pow_iff
#print axioms direct_original

end PerfectCuboid.BrickPrimePower
