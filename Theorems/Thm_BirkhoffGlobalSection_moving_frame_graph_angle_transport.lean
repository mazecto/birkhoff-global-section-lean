import Definitions.Def_BirkhoffGlobalSection_MovingFrameAlgebra
open HryniewiczCriterion Matrix Complex

theorem BirkhoffGlobalSection.moving_frame_graph_angle_transport
    (F : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) (hTpos : 0 < T)
    (hFsp : ∀ t, (F t).transpose * omegaMat * F t = omegaMat)
    (hFpos : ∀ t, 0 < (Complex.I * cdet (F t)).re)
    (hFc : ∀ i j, Continuous fun t => F t i j) (hFT : F T = F 0)
    (hφc : ∀ i j, ContinuousOn (fun t => φ t i j) (Set.Icc 0 1))
    (hφdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).det = 1) (hφ0 : φ 0 = 1) :
    ∃ θ α : ℝ → ℝ,
      IsDetAngleLift (fun t => graphUnitary4
        ((F 0)⁻¹ * F t * blockOne (φ (t / T)))) T θ ∧
      IsPolarAngleLift φ α ∧ θ T = 2 * α 1 := by sorry
