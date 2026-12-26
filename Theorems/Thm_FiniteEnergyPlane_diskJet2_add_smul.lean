import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 2-jet is linear on maps smooth on the closed unit disk. -/
theorem diskJet2_add_smul (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet2 (a • f + b • g) = a • diskJet2 f + b • diskJet2 g := by
  sorry

end FiniteEnergyPlane
