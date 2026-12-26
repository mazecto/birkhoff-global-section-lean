import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real Interval

/-- Polar-coordinate Green formula on an annular sector `a ≤ r ≤ b`, `α ≤ θ ≤ β` for the pull-back of an
antisymmetric bilinear form `σ` by a map `u` that is `C²` on the open annulus `a < ‖z‖ < b`, with
derivative `Du` continuous up to the closed annulus (and `u` continuous there). The weighted area integral
`∫ r ∫ θ, r σ(∂ₛu, ∂ₜu)` equals one half of the integral of `σ(u - q, du)` over the positively oriented
boundary of the sector: outer arc, minus inner arc, minus the radial side at `β`, plus the radial side
at `α`. -/
theorem integral_mul_integral_bilin_annularSector_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hαβ : α ≤ β)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hDu : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → fderiv ℝ u z = Du z)
    (huc : ContinuousOn u {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (hDc : ContinuousOn Du {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) (q : F) :
    ∫ r in a..b, r * ∫ θ in α..β,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 b θ) - q)
          (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 a θ) - q)
          (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) -
        (1 / 2) * (∫ r in a..b, σ (u (circleMap 0 r β) - q) (Du (circleMap 0 r β) (circleMap 0 1 β))) +
        (1 / 2) * ∫ r in a..b, σ (u (circleMap 0 r α) - q) (Du (circleMap 0 r α) (circleMap 0 1 α)) := by
  sorry

end FiniteEnergyPlane
