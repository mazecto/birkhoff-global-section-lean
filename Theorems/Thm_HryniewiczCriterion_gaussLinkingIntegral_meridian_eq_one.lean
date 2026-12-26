import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.gaussLinkingIntegral_meridian_eq_one (γ : ℝ → R4)
    (hγ : ContDiff ℝ 2 γ) (hγper : ∀ s, γ (s + 1) = γ s) (hγunit : ∀ s, euclidNorm (γ s) = 1)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) (f₁ f₂ : R4)
    (hdet : 0 < Matrix.det (Matrix.of ![γ 0, deriv γ 0, f₁, f₂]))
    (N : R4) (hN : euclidNorm N = 1) (hNγ : ∀ s, γ s ≠ N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      gaussLinkingIntegral N γ (fun t => radialNormalize (γ 0 +
        ε • (Real.cos (2 * Real.pi * t) • f₁ + Real.sin (2 * Real.pi * t) • f₂))) = 1 := by sorry
