import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the finite-energy plane `u` is asymptotic to `P` at `∞`, then so is `z ↦ u (z + b)`. -/
theorem isNondegenerateEnd_comp_add {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (P : ReebOrbit H)
    (huP : IsNondegenerateEnd H u cylInf P 1) (b : ℂ) :
    IsNondegenerateEnd H (fun z => u (z + b)) cylInf P 1 := by
  sorry

end FiniteEnergyPlane
