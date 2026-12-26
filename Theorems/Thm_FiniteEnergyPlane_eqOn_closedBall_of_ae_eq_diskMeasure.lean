import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Two maps continuous on the closed unit disk `D̄` that agree almost everywhere on the open
unit disk agree everywhere on `D̄`. -/
theorem eqOn_closedBall_of_ae_eq_diskMeasure {E : Type*} [NormedAddCommGroup E] (f g : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : f =ᵐ[diskMeasure] g) : Set.EqOn f g (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
