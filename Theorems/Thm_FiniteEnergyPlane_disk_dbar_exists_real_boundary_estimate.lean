import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **The `∂̄`-equation on the unit disk with real boundary values, with `W^{1,p}` and `W^{2,p}` estimates up
to the boundary.** For `2 < p < ∞` there is `C` such that every smooth `f : ℂ → ℂ` admits a smooth
`v : ℂ → ℂ`, real on the unit circle, with `∂ₛv + i ∂ₜv = f` on the closed unit disk,
`‖v‖_p, ‖Dv‖_p ≤ C ‖f‖_p` and `‖D²v‖_p ≤ C (‖f‖_p + ‖Df‖_p)`, norms on the open unit disk. -/
theorem disk_dbar_exists_real_boundary_estimate (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧
      (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, DbarRegularity.dbar v z = f z) ∧
      eLpNorm v (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm (iteratedFDeriv ℝ 2 v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
