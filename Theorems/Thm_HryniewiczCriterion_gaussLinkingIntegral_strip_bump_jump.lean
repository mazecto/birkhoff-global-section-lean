import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.gaussLinkingIntegral_strip_bump_jump (E : Plane → R4) (U : Set Plane) (hU : IsOpen U) (hDU : closedUnitDisk ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hEunit : ∀ v ∈ closedUnitDisk, euclidNorm (E v) = 1)
    (γ : ℝ → R4) (hγ : ContDiff ℝ 2 γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (hγunit : ∀ t, euclidNorm (γ t) = 1)
    (Z : Finset Plane) (hmiss : ∀ v ∈ closedUnitDisk, v ∉ Z → ∀ t, E v ≠ γ t)
    (N : R4) (hN : euclidNorm N = 1) (hNγ : ∀ t, γ t ≠ N)
    (hNE : ∀ v ∈ closedUnitDisk, E v ≠ N)
    (c : Plane) (hc : c ∈ openUnitDisk) (z : Plane) (a₀ s₀ δ : ℝ)
    (hz : z = c + a₀ • (circlePoint s₀ - c)) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (g b : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ContDiff ℝ 2 b)
    (hgper : ∀ s, g (s + 1) = g s) (hbper : ∀ s, b (s + 1) = b s)
    (hgb : ∀ s, 0 ≤ g s ∧ 0 ≤ b s ∧ g s + b s ≤ 1)
    (hbsupp : ∀ s, b s ≠ 0 → ∃ n : ℤ, |s - s₀ - n| < δ)
    (hlow : g s₀ < a₀) (hhigh : a₀ < g s₀ + b s₀)
    (hstrip : ∀ s μ : ℝ, |s - s₀| ≤ 2 * δ → 0 ≤ μ → μ ≤ 1 →
      c + μ • (circlePoint s - c) ∈ Z → c + μ • (circlePoint s - c) = z)
    (hgZ : ∀ s, c + g s • (circlePoint s - c) ∉ Z)
    (hgbZ : ∀ s, c + (g s + b s) • (circlePoint s - c) ∉ Z) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      gaussLinkingIntegral N (fun s => E (c + (g s + b s) • (circlePoint s - c))) γ =
        gaussLinkingIntegral N (fun s => E (c + g s • (circlePoint s - c))) γ +
          gaussLinkingIntegral N (fun s => E (z + ρ • circlePoint s)) γ := by sorry
