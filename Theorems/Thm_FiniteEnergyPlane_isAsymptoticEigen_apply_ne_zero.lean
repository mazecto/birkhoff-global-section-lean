import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- An eigenvector of the asymptotic operator `A_P` of a periodic Reeb orbit vanishes nowhere:
if `A_P v = μ v` for a `ξ`-loop `v` that is not identically zero, then `v(t) ≠ 0` for every `t`. -/
theorem isAsymptoticEigen_apply_ne_zero {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (μ : ℝ)
    (v : ℝ → V n) (hv : IsAsymptoticEigen J P μ v) (t : ℝ) : v t ≠ 0 := by
  sorry

end FiniteEnergyPlane
