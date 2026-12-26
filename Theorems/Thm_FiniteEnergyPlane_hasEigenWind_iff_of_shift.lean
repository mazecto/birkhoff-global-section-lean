import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The windings of the eigenvectors of the asymptotic operator do not depend on the starting
point of the periodic Reeb orbit: if `P'` is `P` started at time `c` (same period,
`x'(τ) = x(τ + c)`), then `μ` has eigenvector winding `k` for `P` if and only if it does
for `P'`. -/
theorem hasEigenWind_iff_of_shift {H : V 1 → ℝ} (J : V 1 → V 1 →L[ℝ] V 1)
    (P P' : ReebOrbit H) (c : ℝ) (hT : P'.T = P.T) (hx : ∀ τ, P'.x τ = P.x (τ + c))
    (μ : ℝ) (k : ℤ) :
    HasEigenWind J P μ k ↔ HasEigenWind J P' μ k := by
  sorry

end FiniteEnergyPlane
