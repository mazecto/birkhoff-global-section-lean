import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Morrey's inequality on the closed unit disk `D`, `p > 2`: there is a constant `C` such that every
`C¹` function `u` on `D` satisfies, for all `x, y ∈ D`,
`|u x - u y| ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p}) |x - y|^{1 - 2/p}` and `|u x| ≤ C (‖u‖_{L^p} + ‖Du‖_{L^p})`
(norms on the open disk). -/
theorem morrey_closedBall (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖u x - u y‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) *
              ENNReal.ofReal (dist x y ^ (1 - 2 / p)) ∧
          ENNReal.ofReal ‖u x‖ ≤
            C * (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
              eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
