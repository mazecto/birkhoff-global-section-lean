import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u` is a finite-energy `J̃`-holomorphic plane and `A ∈ ℂ` is nonzero, then `z ↦ u (A z)` is a
finite-energy `J̃`-holomorphic plane. -/
theorem isFiniteEnergyCurve_comp_mul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (A : ℂ) (hA : A ≠ 0) :
    IsFiniteEnergyCurve H J Set.univ (fun z => u (A * z)) := by
  sorry

end FiniteEnergyPlane
