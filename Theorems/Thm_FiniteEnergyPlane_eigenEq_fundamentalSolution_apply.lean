import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Filter Topology
open scoped Real ContDiff

/-- If `Ψ` is the fundamental solution of `S∞ + μ` (`n = 1`), then for every `w` the path
`t ↦ Ψ(t) w` is differentiable and solves `-J₀ x' - S∞ x = μ x` on `ℝ`. -/
theorem eigenEq_fundamentalSolution_apply (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (μ : ℝ)
    (Ψ : ℝ → CauchyRiemannIndex.Mat 1)
    (hΨ : CauchyRiemannIndex.IsFundamentalSolution
      (fun t => Sinf t + μ • (1 : CauchyRiemannIndex.Mat 1)) Ψ)
    (w : CauchyRiemannIndex.Vec 1) :
    Differentiable ℝ (fun t => Matrix.toEuclideanLin (Ψ t) w) ∧
      ∀ t, -(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1)
        (deriv (fun t => Matrix.toEuclideanLin (Ψ t) w) t)) -
          Matrix.toEuclideanLin (Sinf t) (Matrix.toEuclideanLin (Ψ t) w) =
        μ • Matrix.toEuclideanLin (Ψ t) w := by
  sorry

end FiniteEnergyPlane
