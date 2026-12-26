import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Every iterated derivative of a map smooth on the closed unit disk is in `L⁴` of the open
unit disk. -/
theorem memLp_iteratedFDeriv_diskMeasure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : ℕ) (f : ℂ → X) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    MemLp (iteratedFDeriv ℝ j f) 4 diskMeasure := by
  sorry

end FiniteEnergyPlane
