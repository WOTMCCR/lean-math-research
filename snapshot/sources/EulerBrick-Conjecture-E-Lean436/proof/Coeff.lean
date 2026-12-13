import Arch

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace PrimeBrick.Logs

open Real Height

noncomputable def args {K : Type*} [Field K] (x : ℕ) (z : K) : Fin 3 → K :=
  ![(x:K)+z, (x:K), ((x:K)^2-1)/(2*x*((x:K)^2+1))]

def exps (n v : ℕ) : Fin 3 → ℤ := ![((2*n+1 : ℕ):ℤ), -((2*v:ℕ):ℤ), 1]

noncomputable def sizes (x : ℕ) : Fin 3 → ℝ := ![8*log x,2*log x,16*log x]

variable {x n v : ℕ} {K : Type*} [Field K] [NumberField K] {z : K}

theorem args_pos (σ : K →+* ℝ) (hx : 1333 ≤ x) (hz : 0 ≤ σ z) :
    ∀ i, 0 < σ (args x z i) := by
  have h : (1333:ℝ) ≤ x := by exact_mod_cast hx
  have h0 : (0:ℝ) < x := by linarith
  have h1 : 0 < (x:ℝ)^2-1 := by nlinarith only [h]
  intro i
  fin_cases i <;> simp [args, map_div₀, map_ofNat] <;> positivity

theorem sizes_ok (σ : K →+* ℝ) (hD : Module.finrank ℚ K ≤ 2)
    (hx : 1333 ≤ x) (hz : z^2=(x:K)^2+1) :
    ∀ i, logHeight₁ (args x z i) ≤ sizes x i ∧ |log (σ (args x z i))| ≤ sizes x i ∧
      0.16 ≤ sizes x i := by
  obtain ⟨h1,h2,h3⟩ := heights hD hx hz
  have hl : (1:ℝ)/2 ≤ log x :=
    log_two_half.trans (log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x)))
  intro i
  have h : logHeight₁ (args x z i) ≤ sizes x i := by
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  refine ⟨h,(abs_log_bound σ _).trans h,?_⟩
  fin_cases i <;> simp [sizes] <;> linarith

theorem exps_bound (hn : n<v) : ∀ i, (|exps n v i|:ℝ) ≤ 2*v := by
  intro i
  have hn' : (n:ℝ)+1 ≤ v := by exact_mod_cast (show n+1 ≤ v by omega)
  have hv : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  fin_cases i <;> simp [exps] <;> (try rw [abs_of_nonneg (by positivity)]) <;> linarith

theorem mapped (σ : K →+* ℝ) (x n v : ℕ) (z : K) :
    σ (∏ i, args x z i ^ exps n v i) = approx x (σ z) n v := by
  rw [Fin.prod_univ_three, map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀]
  change σ ((x:K)+z)^((2*n+1:ℕ):ℤ) * σ (x:K)^(-((2*v:ℕ):ℤ)) *
    σ (((x:K)^2-1)/(2*x*((x:K)^2+1)))^(1:ℤ) = _
  rw [zpow_natCast, zpow_neg, zpow_natCast, zpow_one]
  simp [approx, map_div₀, map_ofNat]

theorem sizes_prod (x : ℕ) : ∏ i, sizes x i = 256*log x^3 := by
  rw [Fin.prod_univ_three]
  change (8*log x)*(2*log x)*(16*log x) = _
  ring

#print axioms args_pos
#print axioms sizes_ok
#print axioms exps_bound
#print axioms mapped
#print axioms sizes_prod

end PrimeBrick.Logs
