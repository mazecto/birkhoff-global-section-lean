import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For `c ∈ (0, 2π)`, the constant loop `t ↦ c • 1` of `2m × 2m` matrices is a symmetric loop and
is nondegenerate. -/
theorem isNondegenerate_const_smul_one (m : ℕ) (c : ℝ) (hc : c ∈ Ioo 0 (2 * π)) :
    IsSymLoop (fun _ : ℝ => c • (1 : Mat m)) ∧ IsNondegenerate (fun _ : ℝ => c • (1 : Mat m)) := by
  sorry

end FiniteEnergyPlane
