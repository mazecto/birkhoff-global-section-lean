import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- Stability of angle lifts: if `ψ` is uniformly close on `[0, 1]` to a path `φ` of invertible matrices and
`ψ 0 = φ 0`, then every angle lift of `ψ` is uniformly close to an angle lift of `φ` with the same start. -/
theorem exists_isAngleLift_near (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContinuousOn (fun t i j => φ t i j) (Icc 0 1))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContinuousOn (fun t i j => ψ t i j) (Icc 0 1) → ψ 0 = φ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) →
      ∀ (s : ℝ) (η : ℝ → ℝ), IsAngleLift ψ s η →
        ∃ θ : ℝ → ℝ, IsAngleLift φ s θ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |θ t - η t| < δ := by sorry

end HryniewiczCriterion
