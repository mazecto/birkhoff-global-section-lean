import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

/-- The derivative of the map `Φ(z, w) = u z + N z w` along the zero section: for differentiable
`u : ℂ → F` and `N : ℂ → (ℂ →L[ℝ] F)`, `DΦ(z, 0)(Δ, ν) = Du(z) Δ + N z ν`. -/
theorem fderiv_tubeMap_apply_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℂ → F) (N : ℂ → ℂ →L[ℝ] F) (hu : Differentiable ℝ u) (hN : Differentiable ℝ N)
    (z Δ ν : ℂ) :
    fderiv ℝ (fun q : ℂ × ℂ => u q.1 + N q.1 q.2) (z, 0) (Δ, ν) = fderiv ℝ u z Δ + N z ν := by
  sorry

end FiniteEnergyPlane
