import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Let `S : ℝ → ℝ^{2×2}` take symmetric values and let `x, y : ℝ → ℝ²` be differentiable
solutions on `ℝ` (not necessarily periodic) of `-J₀ x' - S x = μ₁ x` and `-J₀ y' - S y = μ₂ y`.
Read as maps into `ℂ`, the imaginary part of `conj x · y` has derivative
`(μ₂ - μ₁) Re(conj x · y)`. -/
theorem hasDerivAt_im_conj_mul_of_eigenEq (S : ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ t, (S t).IsSymm) {μ₁ μ₂ : ℝ} {x y : ℝ → CauchyRiemannIndex.Vec 1}
    (hx : Differentiable ℝ x)
    (hxe : ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv x t)) -
      Matrix.toEuclideanLin (S t) (x t) = μ₁ • x t)
    (hy : Differentiable ℝ y)
    (hye : ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv y t)) -
      Matrix.toEuclideanLin (S t) (y t) = μ₂ • y t) (t : ℝ) :
    HasDerivAt (fun s => (starRingEnd ℂ (vecToC (x s)) * vecToC (y s)).im)
      ((μ₂ - μ₁) * (starRingEnd ℂ (vecToC (x t)) * vecToC (y t)).re) t := by
  sorry

end FiniteEnergyPlane
