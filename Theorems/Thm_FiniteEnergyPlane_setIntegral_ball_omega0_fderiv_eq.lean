import Mathlib.MeasureTheory.Integral.CircleIntegral
import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Stokes' formula on a disc for the pullback of the standard symplectic form. For a smooth map
`w : ℂ → V n`, the integral of `ω₀(∂ₛw, ∂ₜw)` over `B(0, R)` equals
`(1/2) ∫₀^{2π} ω₀(w, ∂_θ w) dθ` on the boundary circle of radius `R`. -/
theorem setIntegral_ball_omega0_fderiv_eq {n : ℕ} (w : ℂ → V n) (hw : ContDiff ℝ ∞ w) (R : ℝ)
    (hR : 0 < R) :
    ∫ z in ball 0 R, omega0 (fderiv ℝ w z 1) (fderiv ℝ w z Complex.I) =
      (1 / 2) * ∫ θ in (0 : ℝ)..2 * π, omega0 (w (circleMap 0 R θ))
        (fderiv ℝ w (circleMap 0 R θ) (circleMap 0 R θ * Complex.I)) := by
  sorry

end FiniteEnergyPlane
