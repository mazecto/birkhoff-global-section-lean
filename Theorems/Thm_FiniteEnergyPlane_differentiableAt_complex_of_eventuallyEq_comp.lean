import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `u = v ∘ φ` near `z`, with `φ : ℂ → ℂ` real differentiable at `z`, `v` real differentiable at
`φ z` with injective derivative, and suppose `J(u z)² = -1` and the Cauchy-Riemann equation
`∂ₛ + J ∂ₜ = 0` holds for `u` at `z` and for `v` at `φ z`. Then `φ` is complex differentiable at
`z`. -/
theorem differentiableAt_complex_of_eventuallyEq_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (u v : ℂ → E) (φ : ℂ → ℂ) (z : ℂ)
    (hJ2 : (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hφ : DifferentiableAt ℝ φ z) (hv : DifferentiableAt ℝ v (φ z))
    (heq : u =ᶠ[𝓝 z] v ∘ φ)
    (huh : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hvh : fderiv ℝ v (φ z) 1 + J (v (φ z)) (fderiv ℝ v (φ z) Complex.I) = 0)
    (hvi : Function.Injective (fderiv ℝ v (φ z))) :
    DifferentiableAt ℂ φ z := by
  sorry

end FiniteEnergyPlane
