import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 1-jet only depends on the values on the open unit disk. -/
theorem diskJet1_congr_of_eqOn (f g : ℂ → V 1) (h : Set.EqOn f g (ball 0 1)) :
    diskJet1 f = diskJet1 g := by
  sorry

end FiniteEnergyPlane
