import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.exists_unit_pole_off_surface_and_loop (f : Plane → R4) (U : Set Plane) (hf : DifferentiableOn ℝ f U)
    (g : ℝ → R4) (hg : Differentiable ℝ g) :
    ∃ N : R4, euclidNorm N = 1 ∧ (∀ v ∈ U, euclidNorm (f v) = 1 → f v ≠ N) ∧
      ∀ s, euclidNorm (g s) = 1 → g s ≠ N := by sorry
