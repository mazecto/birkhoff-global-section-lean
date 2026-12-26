import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped ContDiff Real

/-- Half-annulus identity for a constant 2-form. Let `σ` be an antisymmetric continuous bilinear
form on a Banach space `F`, `q ∈ F`, `0 < a ≤ b`, and let `u : ℂ → F` be of class `C²` on the open
half-annulus `{a < |z| < b, Im z > 0}`, with `u` and a field of linear maps `Du` continuous on the
closed half-annulus `{a ≤ |z| ≤ b, Im z ≥ 0}` and `Du = Du(u)` on the open half-annulus. Then
`∫_a^b r ∫_0^π σ(∂ₓu, ∂ᵧu)(r e^{iθ}) dθ dr` equals one half of the difference of the arc terms
`∫_0^π σ(u - q, ∂_θ u)` at radii `b` and `a`, plus one half of the boundary terms
`∫_a^b (σ(u(-r) - q, ∂ₓu(-r)) + σ(u(r) - q, ∂ₓu(r))) dr` on the real axis. -/
theorem integral_mul_integral_bilin_halfCircle_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ 0 < z.im})
    (hDu : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → 0 < z.im → fderiv ℝ u z = Du z)
    (huc : ContinuousOn u {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im})
    (hDc : ContinuousOn Du {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b ∧ 0 ≤ z.im}) (q : F) :
    ∫ r in a..b, r * ∫ θ in 0..π,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in 0..π, σ (u (circleMap 0 b θ) - q)
          (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in 0..π, σ (u (circleMap 0 a θ) - q)
          (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) +
        (1 / 2) * ∫ r in a..b, (σ (u (-(r : ℂ)) - q) (Du (-(r : ℂ)) 1) +
          σ (u (r : ℂ) - q) (Du (r : ℂ) 1)) := by
  sorry

end FiniteEnergyPlane
