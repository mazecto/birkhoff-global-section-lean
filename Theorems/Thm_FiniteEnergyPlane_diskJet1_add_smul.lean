import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 1-jet is linear on maps smooth on the closed unit disk. -/
theorem diskJet1_add_smul (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet1 (a • f + b • g) = a • diskJet1 f + b • diskJet1 g := by
  sorry

end FiniteEnergyPlane
