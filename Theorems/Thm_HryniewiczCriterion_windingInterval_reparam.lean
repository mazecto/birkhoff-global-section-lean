import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.windingInterval_reparam (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ψ χ : ℝ → ℝ)
    (hψc : ContinuousOn ψ (Set.Icc 0 1)) (hψm : Set.MapsTo ψ (Set.Icc 0 1) (Set.Icc 0 1))
    (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1)
    (hχc : ContinuousOn χ (Set.Icc 0 1)) (hχm : Set.MapsTo χ (Set.Icc 0 1) (Set.Icc 0 1))
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1) (hψχ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ (χ t) = t) :
    windingInterval (fun t => φ (ψ t)) = windingInterval φ := by sorry
