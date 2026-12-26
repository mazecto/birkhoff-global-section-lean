import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The Reeb field of a strictly star-shaped level `S` is Lipschitz on `S`. -/
theorem exists_lipschitzOnWith_reeb {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ K : NNReal, LipschitzOnWith K (reeb H) (energySurface H) := by
  sorry

end FiniteEnergyPlane
