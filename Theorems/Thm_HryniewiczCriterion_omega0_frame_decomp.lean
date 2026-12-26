import Definitions.Def_HryniewiczCriterion_GraphAngle

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.omega0_frame_decomp (x X Z₁ Z₂ : R4) (μ : ℝ) (hμ : omega0 x X = μ) (hμ0 : μ ≠ 0)
    (h12 : omega0 Z₁ Z₂ = 1) (h1a : omega0 Z₁ x = 0) (h1b : omega0 Z₁ X = 0)
    (h2a : omega0 Z₂ x = 0) (h2b : omega0 Z₂ X = 0) (v : R4) :
    v = (omega0 v X / μ) • x + (omega0 x v / μ) • X + omega0 v Z₂ • Z₁ + omega0 Z₁ v • Z₂ := by sorry
