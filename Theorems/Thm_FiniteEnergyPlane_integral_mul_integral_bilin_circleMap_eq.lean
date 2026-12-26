import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Annulus identity for a constant 2-form. Let `σ` be an antisymmetric continuous bilinear form
on `F`, `q ∈ F`, `0 < a ≤ b`, and let `u` be of class `C²` on an open set containing the closed
annulus `a ≤ |z| ≤ b`. Then the integral over the annulus, in polar coordinates, of
`σ(∂ₛu, ∂ₜu)` equals `½ ∫ σ(u - q, ∂_θ u) dθ` on the circle of radius `b` minus the same term on the
circle of radius `a`. Here `∂_θ u (r e^{iθ}) = Du(r e^{iθ}) (i r e^{iθ})`. -/
theorem integral_mul_integral_bilin_circleMap_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F} (hu : ContDiffOn ℝ 2 u U) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hsub : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → z ∈ U) (q : F) :
    ∫ r in a..b, r * ∫ θ in 0..2 * π,
        σ (fderiv ℝ u (circleMap 0 r θ) 1) (fderiv ℝ u (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in 0..2 * π, σ (u (circleMap 0 b θ) - q)
          (fderiv ℝ u (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in 0..2 * π, σ (u (circleMap 0 a θ) - q)
          (fderiv ℝ u (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) := by
  sorry

end FiniteEnergyPlane
