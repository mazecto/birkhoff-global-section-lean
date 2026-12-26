import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.positive_path_graph_angle_bound (Ŷ S : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (T : ℝ)
    (hT : 0 < T) (hSc : ∀ i j : Fin 4, Continuous fun t => S t i j) (hSpos : ∀ t, (S t).PosDef)
    (h0 : Ŷ 0 = 1)
    (hd : ∀ t : ℝ, ∀ i j : Fin 4, HasDerivAt (fun s => Ŷ s i j) ((symplJ4 * S t * Ŷ t) i j) t)
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hend : Ŷ T = blockOne g) (θ : ℝ → ℝ)
    (hθ : IsDetAngleLift (fun t => graphUnitary4 (Ŷ t)) T θ) :
    4 * Real.pi + eigenAngleSum (graphUnitary2 g) ≤ θ T := by sorry
