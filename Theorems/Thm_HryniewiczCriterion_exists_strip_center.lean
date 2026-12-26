import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.exists_strip_center (Z : Finset Plane) (hZ : ∀ z ∈ Z, z ∈ openUnitDisk) :
    ∃ c : Plane, c ∈ openUnitDisk ∧ ∃ lam sp : Plane → ℝ, ∀ z ∈ Z,
      0 < lam z ∧ lam z < 1 ∧ z = c + lam z • (circlePoint (sp z) - c) ∧
      (∀ μ s : ℝ, 0 ≤ μ → c + μ • (circlePoint s - c) = z → μ = lam z ∧ ∃ n : ℤ, s = sp z + n) ∧
      (∀ w ∈ Z, w ≠ z → ∀ n : ℤ, sp w ≠ sp z + n) := by sorry
