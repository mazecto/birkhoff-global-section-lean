import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If one eigenvector `v` of the asymptotic operator `A_P` with eigenvalue `μ` has winding `k` in
the global frame of `ξ`, then every eigenvector of `A_P` with eigenvalue `μ` has winding `k`. -/
theorem hasEigenWind_of_isAsymptoticEigen (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (μ : ℝ) (v : ℝ → V 1) (k : ℤ) (hv : IsAsymptoticEigen J P μ v) (hk : HasXiLoopWind P v k) :
    HasEigenWind J P μ k := by
  sorry

end FiniteEnergyPlane
