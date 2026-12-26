import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- For eigenfunctions `e₁, e₂` of `A = -J₀ ∂ₜ - S∞` (symmetric `S∞`) with eigenvalues `μ₁, μ₂`,
read as loops `f₁, f₂` in `ℂ`, the imaginary part of `conj f₁ · f₂` has derivative
`(μ₂ - μ₁) Re(conj f₁ · f₂)`. -/
theorem hasDerivAt_im_conj_mul_loopEigen (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf) {μ₁ μ₂ : ℝ}
    {e₁ e₂ : ℝ → CauchyRiemannIndex.Vec 1} (h₁ : IsLoopEigen Sinf μ₁ e₁)
    (h₂ : IsLoopEigen Sinf μ₂ e₂) (t : ℝ) :
    HasDerivAt (fun s => (starRingEnd ℂ (vecToC (e₁ s)) * vecToC (e₂ s)).im)
      ((μ₂ - μ₁) * (starRingEnd ℂ (vecToC (e₁ t)) * vecToC (e₂ t)).re) t := by
  sorry

end FiniteEnergyPlane
