import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped ContDiff

theorem HryniewiczCriterion.winding_endpoint_profile
    (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContDiffOn ℝ ∞ (fun t i j => φ t i j) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).det = 1)
    (h0 : φ 0 = 1) :
    ∃ Δ : ℝ → ℝ, Continuous Δ ∧
      windingInterval φ = Δ '' Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      windingInterval φ = Set.range Δ ∧
      ∀ s : ℝ, ∃ r : ℝ, 0 < r ∧
        (φ 1).mulVec (rotationVector s) =
          r • rotationVector (s + 2 * Real.pi * Δ s) ∧
        HasDerivAt Δ ((1 / r ^ 2 - 1) / (2 * Real.pi)) s := by sorry
