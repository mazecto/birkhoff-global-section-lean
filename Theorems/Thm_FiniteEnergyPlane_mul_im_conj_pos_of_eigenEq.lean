import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Let `S : ℝ → ℝ^{2×2}` take symmetric values and `μ ≠ ν`. Let `e` solve
`-J₀ e' - S e = μ e`, and let `f`, `x` solve `-J₀ y' - S y = ν y` on `ℝ` (differentiable,
not necessarily periodic), with `x 0 = e 0` and `f t` never a real multiple of `e t` for
`t ∈ [0, 1]`. Read in `ℂ`, `(ν - μ) Im(conj e(1) · x(1)) > 0`. -/
theorem mul_im_conj_pos_of_eigenEq (S : ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ t, (S t).IsSymm) {μ ν : ℝ} (hμν : μ ≠ ν) {e f x : ℝ → CauchyRiemannIndex.Vec 1}
    (he : Differentiable ℝ e)
    (hee : ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv e t)) -
      Matrix.toEuclideanLin (S t) (e t) = μ • e t)
    (hf : Differentiable ℝ f)
    (hfe : ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv f t)) -
      Matrix.toEuclideanLin (S t) (f t) = ν • f t)
    (hx : Differentiable ℝ x)
    (hxe : ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (deriv x t)) -
      Matrix.toEuclideanLin (S t) (x t) = ν • x t)
    (hx0 : x 0 = e 0)
    (hfe0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (starRingEnd ℂ (vecToC (f t)) * vecToC (e t)).im ≠ 0) :
    0 < (ν - μ) * (starRingEnd ℂ (vecToC (e 1)) * vecToC (x 1)).im := by
  sorry

end FiniteEnergyPlane
