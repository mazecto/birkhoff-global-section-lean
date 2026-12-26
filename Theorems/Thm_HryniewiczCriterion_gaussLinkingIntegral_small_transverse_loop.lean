import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.gaussLinkingIntegral_small_transverse_loop (E : Plane → R4) (z : Plane) (r : ℝ) (hr : 0 < r)
    (hE : ContDiffOn ℝ 2 E (Metric.ball z r))
    (hEunit : ∀ v ∈ Metric.ball z r, euclidNorm (E v) = 1)
    (γ : ℝ → R4) (hγ : ContDiff ℝ 2 γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (hγunit : ∀ t, euclidNorm (γ t) = 1) (hγinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (t₀ : ℝ) (hz : E z = γ t₀)
    (hmiss : ∀ v ∈ Metric.ball z r, v ≠ z → ∀ t, E v ≠ γ t)
    (hdet : Matrix.det (Matrix.of ![γ t₀, deriv γ t₀,
        fderiv ℝ E z (Pi.single 0 1), fderiv ℝ E z (Pi.single 1 1)]) ≠ 0)
    (N : R4) (hN : euclidNorm N = 1) (hNγ : ∀ t, γ t ≠ N)
    (hNE : ∀ v ∈ Metric.ball z r, E v ≠ N) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      gaussLinkingIntegral N (fun s => E (z + ρ • circlePoint s)) γ =
        if 0 < Matrix.det (Matrix.of ![γ t₀, deriv γ t₀,
          fderiv ℝ E z (Pi.single 0 1), fderiv ℝ E z (Pi.single 1 1)]) then 1 else -1 := by sorry
