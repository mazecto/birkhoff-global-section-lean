import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Normed.Operator.Prod

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- The derivative of the lift `z ↦ (u(z), Du(z) e)` with `‖e‖ ≤ 1` is bounded pointwise by
`‖Du(z)‖ + ‖D²u(z)‖`, wherever `u` and `Du` are differentiable. -/
theorem norm_fderiv_lift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℂ → E)
    (z e : ℂ) (he : ‖e‖ ≤ 1) (hd1 : DifferentiableAt ℝ u z)
    (hd2 : DifferentiableAt ℝ (fderiv ℝ u) z) :
    ‖fderiv ℝ (fun z => (u z, fderiv ℝ u z e)) z‖ ≤
      ‖fderiv ℝ u z‖ + ‖fderiv ℝ (fderiv ℝ u) z‖ := by
  sorry

end JHolomorphic
