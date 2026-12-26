import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- The condition `μ_CZ ≥ 3` is open in the `C⁰` topology on smooth paths in `Sp(1)` starting at the identity,
degenerate paths included. -/
theorem exists_pos_forall_three_le_czIndexOfPath (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hφ : ContDiffOn ℝ ∞ (fun t i j => φ t i j) (Icc 0 1))
    (hsymp : ∀ t ∈ Icc (0 : ℝ) 1, (φ t).det = 1) (h0 : φ 0 = 1) (h3 : 3 ≤ czIndexOfPath φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiffOn ℝ ∞ (fun t i j => ψ t i j) (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (ψ t).det = 1) → ψ 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ t i j - φ t i j| < ε) → 3 ≤ czIndexOfPath ψ := by sorry

end HryniewiczCriterion
