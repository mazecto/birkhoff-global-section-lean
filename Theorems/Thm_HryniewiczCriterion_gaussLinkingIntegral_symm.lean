import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.gaussLinkingIntegral_symm (N : R4) (γ₁ γ₂ : ℝ → R4)
    (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂)
    (hunit₁ : ∀ s, euclidNorm (γ₁ s) = 1) (hunit₂ : ∀ s, euclidNorm (γ₂ s) = 1)
    (hdisj : ∀ s t, γ₁ s ≠ γ₂ t) (hN : euclidNorm N = 1) (hNγ : ∀ s, γ₁ s ≠ N ∧ γ₂ s ≠ N) :
    gaussLinkingIntegral N γ₁ γ₂ = gaussLinkingIntegral N γ₂ γ₁ := by sorry
