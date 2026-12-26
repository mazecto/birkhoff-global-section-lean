import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Pointwise `C⁰` and `C¹` bounds for maps of the form `u₀ + ξ + F(u₀ + ξ) - F(u₀) - DF(u₀) ξ`.
Let `E` be a finite-dimensional real normed space, `F : E → E` smooth with compact support, and
`u₀ : ℂ → E` smooth on the closed unit disk `D̄`. There is `K ≥ 0` such that for every `ξ : ℂ → E`
smooth on `D̄`, the map `u(z) = u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - DF(u₀ z) (ξ z))` is smooth on
`D̄` and, for every `z ∈ D̄`, `‖u z - u₀ z‖ ≤ K ‖ξ z‖` and
`‖Du(z) - Du₀(z)‖ ≤ K (‖ξ z‖ + ‖Dξ(z)‖)`, derivatives being taken within `D̄`. -/
theorem exists_bound_taylorChart_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (u₀ : ℂ → E) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      ContDiffOn ℝ ∞ (fun z => u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) -
        fderiv ℝ F (u₀ z) (ξ z))) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖u₀ z + ξ z + (F (u₀ z + ξ z) - F (u₀ z) - fderiv ℝ F (u₀ z) (ξ z)) - u₀ z‖ ≤
          K * ‖ξ z‖ ∧
        ‖fderivWithin ℝ (fun w => u₀ w + ξ w + (F (u₀ w + ξ w) - F (u₀ w) -
            fderiv ℝ F (u₀ w) (ξ w))) (closedBall 0 1) z -
          fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
          K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  sorry

end FiniteEnergyPlane
