import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- For continuous `S : ℝ → ℝ^{2n×2n}`, `μ ∈ ℝ` and `v ∈ ℝ^{2n}`, the equation
`-J₀ x' - S x = μ x` has a differentiable solution `x : ℝ → ℝ^{2n}` on all of `ℝ` with
`x 0 = v`. -/
theorem exists_eigenEq_solution {n : ℕ} (S : ℝ → CauchyRiemannIndex.Mat n) (hS : Continuous S)
    (μ : ℝ) (v : CauchyRiemannIndex.Vec n) :
    ∃ x : ℝ → CauchyRiemannIndex.Vec n, x 0 = v ∧ Differentiable ℝ x ∧
      ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ n) (deriv x t)) -
        Matrix.toEuclideanLin (S t) (x t) = μ • x t := by
  sorry

end FiniteEnergyPlane
