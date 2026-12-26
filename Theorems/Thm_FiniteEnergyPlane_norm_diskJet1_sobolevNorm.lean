import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The norm of the `L⁴` 1-jet and the `W^{1,4}` norm of a map smooth on the closed unit disk are
comparable. -/
theorem norm_diskJet1_sobolevNorm (f : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ENNReal.ofReal ‖diskJet1 f‖ ≤ DbarRegularity.sobolevNorm 1 4 (ball 0 1) f ∧
      DbarRegularity.sobolevNorm 1 4 (ball 0 1) f ≤ 2 * ENNReal.ofReal ‖diskJet1 f‖ := by
  sorry

end FiniteEnergyPlane
