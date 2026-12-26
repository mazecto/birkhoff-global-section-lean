import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.czIndexOfPath_ge_three_iff (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (hab : a ≤ b) (hw : windingInterval φ = Set.Icc a b) (hwidth : b - a < 1) :
    3 ≤ czIndexOfPath φ ↔ ∀ d ∈ windingInterval φ, 1 < d := by sorry
