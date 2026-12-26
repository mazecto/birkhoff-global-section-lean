import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Set

/-- Uniform first-order estimates for maps on the closed unit disk `D̄` composed with a `C¹` family `Ψ p` of self-maps of `D̄` with `Ψ 0 = id`: for every `ε > 0` there are `r, δ > 0` and `L` such that, for every `w` that is `C¹` on `D̄` and `δ`-close to a fixed `C¹` map `u` in `C¹(D̄)` and all parameters `p, q` of norm at most `r`, `w ∘ Ψ p` is `ε`-close to `u` in `C¹(D̄)`, the difference `w ∘ Ψ p - w ∘ Ψ q` agrees with `Du · ∂ₚΨ(0)(p - q)` up to `ε ‖p - q‖`, and it is at most `L ‖p - q‖`. -/
theorem comp_family_C1_estimates {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : P → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hΨ : ∀ x : P × ℂ, ‖x.1‖ ≤ ρ → ‖x.2‖ ≤ 1 → ContDiffAt ℝ 1 (fun x : P × ℂ => Ψ x.1 x.2) x)
    (hΨ0 : ∀ z, Ψ 0 z = z)
    (hmaps : ∀ p : P, ‖p‖ ≤ ρ → ∀ z ∈ closedBall (0 : ℂ) 1, Ψ p z ∈ closedBall (0 : ℂ) 1)
    (u : ℂ → E) (hu : ContDiffOn ℝ 1 u (closedBall 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ρ ∧ ∃ δ > 0, ∃ L : ℝ, ∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
        ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
      ∀ p ∈ closedBall (0 : P) r,
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w (Ψ p z) - u z‖ ≤ ε ∧
          ‖fderivWithin ℝ (fun z => w (Ψ p z)) (closedBall 0 1) z -
            fderivWithin ℝ u (closedBall 0 1) z‖ ≤ ε) ∧
        ∀ q ∈ closedBall (0 : P) r, ∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Ψ p z) - w (Ψ q z) - fderivWithin ℝ u (closedBall 0 1) z
              (fderiv ℝ (fun p => Ψ p z) 0 (p - q))‖ ≤ ε * ‖p - q‖ ∧
          ‖w (Ψ p z) - w (Ψ q z)‖ ≤ L * ‖p - q‖ := by
  sorry

end FiniteEnergyPlane
