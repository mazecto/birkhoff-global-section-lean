import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- For `u` of class `C¹` on the closed unit disk, `x` in the closed disk and `z` in the open disk,
`|u z - u x| ≤ ∫₀¹ |Du(x + t (z - x))| |z - x| dt`. -/
theorem enorm_sub_le_setLIntegral_fderiv_segment {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) {x z : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z - u x‖ₑ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (z - x))‖ₑ * ‖z - x‖ₑ := by
  sorry

end FiniteEnergyPlane
