import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight sphere II), (3.1). A smooth vector field on the plane that points out of
the unit disk along the unit circle and whose zeros in the disk are nondegenerate has index sum `1`. -/
theorem sum_sign_det_eq_one (V : ℂ → ℂ) (hV : ContDiff ℝ ∞ V)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, 0 < z.re * (V z).re + z.im * (V z).im) (Z : Finset ℂ)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, V z = 0 ↔ z ∈ Z) (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hdet : ∀ z ∈ Z, LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∑ z ∈ Z, ((SignType.sign (LinearMap.det (fderiv ℝ V z : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ) = 1 := by
  sorry

end FiniteEnergyPlane
