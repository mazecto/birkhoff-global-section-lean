import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.gaussLinkingIntegral_twisted_pushOff (γ e₁ e₂ : ℝ → R4)
    (hγ : ContDiff ℝ 2 γ) (he₁ : ContDiff ℝ 2 e₁) (he₂ : ContDiff ℝ 2 e₂)
    (hγper : ∀ s, γ (s + 1) = γ s) (he₁per : ∀ s, e₁ (s + 1) = e₁ s)
    (he₂per : ∀ s, e₂ (s + 1) = e₂ s) (hγunit : ∀ s, euclidNorm (γ s) = 1)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (hdet : ∀ s, 0 < Matrix.det (Matrix.of ![γ s, deriv γ s, e₁ s, e₂ s]))
    (r θ : ℝ → ℝ) (hr : ContDiff ℝ 2 r) (hθ : ContDiff ℝ 2 θ) (hr0 : ∀ s, 0 < r s)
    (hrper : ∀ s, r (s + 1) = r s) (k : ℤ) (hθper : ∀ s, θ (s + 1) = θ s + 2 * Real.pi * k) :
    ∃ N : R4, euclidNorm N = 1 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ s, γ s + ε • e₁ s ≠ 0) ∧
      (∀ s t, γ s ≠ radialNormalize (γ t + ε • e₁ t)) ∧
      (∀ s, γ s ≠ N ∧ radialNormalize (γ s + ε • e₁ s) ≠ N ∧
        radialNormalize (γ s + ε • (r s • (Real.cos (θ s) • e₁ s + Real.sin (θ s) • e₂ s))) ≠ N) ∧
      gaussLinkingIntegral N γ
          (fun s => radialNormalize (γ s + ε • (r s • (Real.cos (θ s) • e₁ s + Real.sin (θ s) • e₂ s)))) =
        gaussLinkingIntegral N γ (fun s => radialNormalize (γ s + ε • e₁ s)) + k := by sorry
