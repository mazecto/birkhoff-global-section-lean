import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Eigenvectors of the asymptotic operator `A_P` of a periodic Reeb orbit on a strictly
star-shaped level in `ℝ⁴`, for two distinct eigenvalues and with the same winding number in the
global frame of `ξ`, are pointwise linearly independent: `e₂(t) ≠ c e₁(t)` for all `t, c`. -/
theorem isAsymptoticEigen_apply_ne_smul_of_hasXiLoopWind (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≠ μ₂) {e₁ e₂ : ℝ → V 1}
    (he₁ : IsAsymptoticEigen J P μ₁ e₁) (he₂ : IsAsymptoticEigen J P μ₂ e₂) {k : ℤ}
    (hk₁ : HasXiLoopWind P e₁ k) (hk₂ : HasXiLoopWind P e₂ k) (t c : ℝ) : e₂ t ≠ c • e₁ t := by
  sorry

end FiniteEnergyPlane
