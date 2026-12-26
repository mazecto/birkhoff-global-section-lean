import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- No winding number `k` is shared by three distinct eigenvalues `μ₁ < μ₂ < μ₃` of
`A = -J₀ ∂ₜ - S∞`. -/
theorem false_of_three_hasLoopEigenWind (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) {μ₁ μ₂ μ₃ : ℝ} {k : ℤ}
    (h₁₂ : μ₁ < μ₂) (h₂₃ : μ₂ < μ₃) (h₁ : HasLoopEigenWind Sinf μ₁ k)
    (h₂ : HasLoopEigenWind Sinf μ₂ k) (h₃ : HasLoopEigenWind Sinf μ₃ k) : False := by
  sorry

end FiniteEnergyPlane
