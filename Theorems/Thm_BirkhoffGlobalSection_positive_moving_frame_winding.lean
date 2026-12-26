import Definitions.Def_BirkhoffGlobalSection_MovingFrameAlgebra
open HryniewiczCriterion Matrix

theorem BirkhoffGlobalSection.positive_moving_frame_winding
    (F : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) (hTpos : 0 < T)
    (hFsp : ∀ t, (F t).transpose * omegaMat * F t = omegaMat)
    (hFpos : ∀ t, 0 < (Complex.I * cdet (F t)).re)
    (hFc : ∀ i j, Continuous fun t => F t i j) (hFT : F T = F 0)
    (hφc : ∀ i j, ContinuousOn (fun t => φ t i j) (Set.Icc 0 1))
    (hφdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (φ t).det = 1) (hφ0 : φ 0 = 1)
    (S : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hSc : ∀ i j : Fin 4, Continuous fun t => S t i j)
    (hSpos : ∀ t, (S t).PosDef)
    (hd : ∀ t : ℝ, ∀ i j : Fin 4,
      HasDerivAt (fun s => ((F 0)⁻¹ * F s * blockOne (φ (s / T))) i j)
        ((symplJ4 * S t * ((F 0)⁻¹ * F t * blockOne (φ (t / T)))) i j) t) :
    ∀ d ∈ windingInterval φ, 1 < d := by sorry
