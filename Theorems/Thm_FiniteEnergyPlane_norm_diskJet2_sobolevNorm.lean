import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The norm of the `L⁴` 2-jet and the `W^{2,4}` norm of a map smooth on the closed unit disk are
comparable. -/
theorem norm_diskJet2_sobolevNorm (f : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ENNReal.ofReal ‖diskJet2 f‖ ≤ DbarRegularity.sobolevNorm 2 4 (ball 0 1) f ∧
      DbarRegularity.sobolevNorm 2 4 (ball 0 1) f ≤ 3 * ENNReal.ofReal ‖diskJet2 f‖ := by
  sorry

end FiniteEnergyPlane
