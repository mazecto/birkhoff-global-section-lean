import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- For `k ∈ ℤ` and `σ ∈ ℝ`, the fundamental solution of the loop
`S(t) = π k Id + σ · (z ↦ e^{2πikt} z̄)` is `Ψ(t) = R(πkt) H(σt)`, the product of the rotation
`R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]` and the hyperbolic matrix
`H(s) = [[cosh s, sinh s], [sinh s, cosh s]]`, written out entrywise. -/
theorem model_fundamentalSolution (k : ℤ) (σ : ℝ) :
    IsFundamentalSolution (fun t : ℝ => (Real.pi * k) • (1 : Mat 1) +
        σ • antilinearMat (Complex.exp (2 * Real.pi * k * t * Complex.I)))
      (fun t : ℝ => Matrix.fromBlocks
        (Matrix.of fun _ _ => Real.cos (Real.pi * k * t) * Real.cosh (σ * t) -
          Real.sin (Real.pi * k * t) * Real.sinh (σ * t))
        (Matrix.of fun _ _ => Real.cos (Real.pi * k * t) * Real.sinh (σ * t) -
          Real.sin (Real.pi * k * t) * Real.cosh (σ * t))
        (Matrix.of fun _ _ => Real.sin (Real.pi * k * t) * Real.cosh (σ * t) +
          Real.cos (Real.pi * k * t) * Real.sinh (σ * t))
        (Matrix.of fun _ _ => Real.sin (Real.pi * k * t) * Real.sinh (σ * t) +
          Real.cos (Real.pi * k * t) * Real.cosh (σ * t))) := by
  sorry

end CauchyRiemannIndex
