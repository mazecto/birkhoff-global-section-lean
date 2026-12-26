import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj

section




namespace FiniteEnergyPlane

open scoped Real

private theorem REG_TAN_norm_ccwLoop_one (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop]
  rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

private theorem hasLoopWind_ccwLoop_zpow_aux (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  rcases k with n | n
  · simpa [zpow_natCast] using hasLoopWind_ccwLoop_pow n
  · have h := hasLoopWind_conj (hasLoopWind_ccwLoop_pow (n + 1))
    have hfun : (fun t => starRingEnd ℂ (ccwLoop 1 t ^ (n + 1))) =
        fun t => ccwLoop 1 t ^ (Int.negSucc n) := by
      funext t
      have hn : ‖ccwLoop 1 t ^ (n + 1)‖ = 1 := by rw [norm_pow, REG_TAN_norm_ccwLoop_one, one_pow]
      rw [zpow_negSucc, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
      simp
    rw [hfun] at h
    simpa [Int.negSucc_eq] using h

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k :=
  hasLoopWind_ccwLoop_zpow_aux k

end

namespace FiniteEnergyPlane

/-- For every integer `k`, the loop `t ↦ (e^{2πit})^k` has winding number `k`. -/
theorem hasLoopWind_ccwLoop_zpow (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  first
  | exact _root_.solution k
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
