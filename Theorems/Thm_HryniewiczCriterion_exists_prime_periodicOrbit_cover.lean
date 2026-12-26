import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.exists_prime_periodicOrbit_cover (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) (Q : PeriodicOrbit H) :
    ∃ Q₀ : PeriodicOrbit H, Q₀.IsPrime ∧ Q₀.x = Q.x ∧ ∃ k : ℕ, 0 < k ∧ Q.T = k * Q₀.T := by sorry
