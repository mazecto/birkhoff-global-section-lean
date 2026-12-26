import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A map continuous on the closed unit disk `D̄` is in `L⁴` of the open unit disk: `f ∈ L⁴(D)`
(with Lebesgue measure on `D`). -/
theorem memLp_four_diskMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E] (f : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) : MemLp f 4 diskMeasure := by
  sorry

end FiniteEnergyPlane
