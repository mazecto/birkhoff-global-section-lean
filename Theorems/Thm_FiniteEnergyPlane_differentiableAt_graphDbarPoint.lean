import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- The graph fibre defect is differentiable at `(z, b, P)` whenever the chart `Φ` is `C²` near
`(z, b)` with invertible derivative there and the field `Jt` is differentiable at `Φ (z, b)`. -/
theorem differentiableAt_graphDbarPoint (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (hΦ : ContDiffAt ℝ 2 Φ (z, b))
    (hD : (fderiv ℝ Φ (z, b)).IsInvertible) (hJt : DifferentiableAt ℝ Jt (Φ (z, b))) :
    DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, P) := by
  sorry

end FiniteEnergyPlane
