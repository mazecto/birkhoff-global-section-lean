import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A nondegenerate periodic Reeb orbit is isolated among the periodic orbits of the same
period, in the sense of `ReebOrbit.IsIsolated`. -/
theorem isIsolated_of_isNondegenerate {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) : P.IsIsolated := by
  sorry

end FiniteEnergyPlane
