import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff ComplexOrder

theorem HryniewiczCriterion.eigenAngleSum_graphUnitary4_blockOne (g : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenAngleSum (graphUnitary4 (blockOne g)) = 4 * Real.pi + eigenAngleSum (graphUnitary2 g) := by sorry
