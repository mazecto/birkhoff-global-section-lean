import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.Analysis.Calculus.ContDiff.Basic

open HryniewiczCriterion
open scoped ContDiff

/-- A global smooth flow for `X_H` on a strictly star-shaped level `S = H⁻¹(1)`: a jointly smooth
family `Φ` of maps of `ℝ⁴` such that `t ↦ Φ t x` is a trajectory starting at `x` for every `x ∈ S`,
every trajectory `y` on `S` satisfies `Φ s (y t) = y (t + s)`, and `t ↦ DΦₜ(y 0)` is the linearized
flow along `y`. -/
theorem HryniewiczCriterion.exists_hamiltonianFlow (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → R4 → R4, ContDiff ℝ ∞ (fun p : ℝ × R4 => Φ p.1 p.2) ∧
      (∀ x ∈ energySurface H, Φ 0 x = x ∧ IsTrajectory H (fun t => Φ t x)) ∧
      ∀ y : ℝ → R4, IsTrajectory H y →
        (∀ s t, Φ s (y t) = y (t + s)) ∧
          IsLinearizedFlow H y (fun t => fderiv ℝ (Φ t) (y 0)) := by sorry
