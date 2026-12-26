import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Eigenfunctions of `A = -J₀ ∂ₜ - S∞` for two distinct eigenvalues with the same winding
number are pointwise linearly independent: their values are never parallel. -/
theorem loopEigen_apply_ne_smul_of_hasLoopEigenWind (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) {μ₁ μ₂ : ℝ} {k : ℤ} (hμ : μ₁ ≠ μ₂)
    (h₁ : HasLoopEigenWind Sinf μ₁ k) (h₂ : HasLoopEigenWind Sinf μ₂ k)
    {e₁ e₂ : ℝ → CauchyRiemannIndex.Vec 1} (he₁ : IsLoopEigen Sinf μ₁ e₁)
    (he₂ : IsLoopEigen Sinf μ₂ e₂) (t c : ℝ) : e₂ t ≠ c • e₁ t := by
  sorry

end FiniteEnergyPlane
