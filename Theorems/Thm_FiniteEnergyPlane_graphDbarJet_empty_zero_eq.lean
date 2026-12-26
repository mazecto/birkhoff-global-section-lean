import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- The unweighted graph Cauchy–Riemann jet along a section with vanishing first and second
derivative at `z`. If the fibre defect `graphDbarPoint Φ Jt` is differentiable at `(z, b, 0)`, then
`graphDbarJet Φ Jt ∅ z b 0 0` is the pair consisting of the value at `z` of `g q = graphDbarPoint Φ Jt
(q, b, 0)` and of the derivative of `g` at `z` (as a `1`-multilinear map). -/
theorem graphDbarJet_empty_zero_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) := by
  sorry

end FiniteEnergyPlane
