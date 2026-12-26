import Definitions.Def_BirkhoffGlobalSection_MovingFrameAlgebra
open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.local_positive_canonical_differential
    (H : R4 → ℝ) (x : ℝ → R4) (T : ℝ) (hT : T ≠ 0)
    (hH : ∀ t, ContDiffAt ℝ 2 H (x t))
    (hx : ∀ t, HasDerivAt x (HryniewiczCriterion.hamiltonianVectorField H (x t)) t)
    (hr : ∀ t, 0 < fderiv ℝ H (x t) (x t))
    (hB : ∀ t v, fderiv ℝ H (x t) v = 0 → v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ H) (x t) v v)
    (Y : ℝ → (R4 →L[ℝ] R4)) (hY : IsLinearizedFlow H x Y)
    (hFsp : ∀ t, (homogFrame H (x t)).transpose * omegaMat * homogFrame H (x t) = omegaMat) :
    let F := fun t => homogFrame H (x t)
    let φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ i j =>
      ((F (τ * T))⁻¹ * LinearMap.toMatrix' (Y (τ * T) : R4 →ₗ[ℝ] R4) * F 0)
        i.succ.succ j.succ.succ
    (∀ τ, (φ τ).det = 1) ∧
    (∃ S : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, Continuous fun t => S t i j) ∧ (∀ t, (S t).PosDef) ∧
      ∀ t i j, HasDerivAt (fun s => ((F 0)⁻¹ * F s * blockOne (φ (s / T))) i j)
        ((symplJ4 * S t * ((F 0)⁻¹ * F t * blockOne (φ (t / T)))) i j) t) := by sorry
