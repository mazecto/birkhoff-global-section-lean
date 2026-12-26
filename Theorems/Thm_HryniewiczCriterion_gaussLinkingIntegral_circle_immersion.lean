import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.gaussLinkingIntegral_circle_immersion (E : Plane → R4) (U : Set Plane) (hU : IsOpen U) (hCU : unitCircle ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hEunit : ∀ v ∈ unitCircle, euclidNorm (E v) = 1)
    (u : ℝ → Plane) (hu : ContDiff ℝ 2 u) (huper : ∀ s, u (s + 1) = u s)
    (hucirc : ∀ s, u s ∈ unitCircle) (hu' : ∀ s, deriv u s ≠ 0)
    (γ : ℝ → R4) (hγ : ContDiff ℝ 2 γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (hγunit : ∀ t, euclidNorm (γ t) = 1) (hbd : ∀ s t, E (u s) ≠ γ t)
    (N : R4) (hN : euclidNorm N = 1) (hNγ : ∀ t, γ t ≠ N) (hNE : ∀ s, E (u s) ≠ N) :
    (∀ w ∈ unitCircle, ∃ s, u s = w) ∧ ∃ k : ℤ, k ≠ 0 ∧
      gaussLinkingIntegral N (fun s => E (u s)) γ =
        k * gaussLinkingIntegral N (fun s => E (circlePoint s)) γ := by sorry
