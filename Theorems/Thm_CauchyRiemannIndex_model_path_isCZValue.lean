import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- For `k ∈ ℤ` and `σ > 0`, the path `ψ(t) = R(πkt) H(σt)`, `t ∈ [0, 1]`, with
`R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]` and `H(s) = [[cosh s, sinh s], [sinh s, cosh s]]`
written out entrywise, has Conley–Zehnder value `k`. -/
theorem model_path_isCZValue (k : ℤ) (σ : ℝ) (hσ : 0 < σ) (ψ : C(unitInterval, Mat 1))
    (hψ : ∀ t : unitInterval, ψ t = Matrix.fromBlocks
      (Matrix.of fun _ _ => Real.cos (Real.pi * k * t) * Real.cosh (σ * t) -
        Real.sin (Real.pi * k * t) * Real.sinh (σ * t))
      (Matrix.of fun _ _ => Real.cos (Real.pi * k * t) * Real.sinh (σ * t) -
        Real.sin (Real.pi * k * t) * Real.cosh (σ * t))
      (Matrix.of fun _ _ => Real.sin (Real.pi * k * t) * Real.cosh (σ * t) +
        Real.cos (Real.pi * k * t) * Real.sinh (σ * t))
      (Matrix.of fun _ _ => Real.sin (Real.pi * k * t) * Real.sinh (σ * t) +
        Real.cos (Real.pi * k * t) * Real.cosh (σ * t))) :
    IsCZValue ψ k := by
  sorry

end CauchyRiemannIndex
