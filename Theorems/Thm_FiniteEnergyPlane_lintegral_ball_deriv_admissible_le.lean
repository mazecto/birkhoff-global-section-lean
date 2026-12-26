import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric MeasureTheory

/-- A uniform bound over admissible functions: for `K ≥ 0` and every admissible `φ`,
`∫_{|z|<1} φ'(K(|z|² - 1)/2) K² |z|² ≤ 2πK`. -/
theorem lintegral_ball_deriv_admissible_le (φ : ℝ → ℝ) (hφ : Admissible φ) (K : ℝ)
    (hK : 0 ≤ K) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi * K) := by
  sorry

end FiniteEnergyPlane
