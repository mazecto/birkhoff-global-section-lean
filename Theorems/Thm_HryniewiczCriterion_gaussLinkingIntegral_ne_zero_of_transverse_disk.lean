import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.gaussLinkingIntegral_ne_zero_of_transverse_disk (E : Plane → R4) (U : Set Plane) (hU : IsOpen U) (hDU : closedUnitDisk ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hEunit : ∀ v ∈ closedUnitDisk, euclidNorm (E v) = 1)
    (u : ℝ → Plane) (hu : ContDiff ℝ 2 u) (huper : ∀ s, u (s + 1) = u s)
    (hucirc : ∀ s, u s ∈ unitCircle) (hu' : ∀ s, deriv u s ≠ 0)
    (γ : ℝ → R4) (hγ : ContDiff ℝ 2 γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (hγunit : ∀ t, euclidNorm (γ t) = 1) (hγinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (hbd : ∀ s t, E (u s) ≠ γ t) (σ : ℝ)
    (htr : ∀ t, ∀ v ∈ closedUnitDisk, E v = γ t →
      0 < σ * Matrix.det (Matrix.of ![γ t, deriv γ t,
        fderiv ℝ E v (Pi.single 0 1), fderiv ℝ E v (Pi.single 1 1)]))
    (hcross : ∃ t, ∃ v ∈ closedUnitDisk, E v = γ t) :
    ∃ N : R4, euclidNorm N = 1 ∧ (∀ s, E (u s) ≠ N ∧ γ s ≠ N) ∧
      ∃ n : ℤ, n ≠ 0 ∧ gaussLinkingIntegral N (fun s => E (u s)) γ = n := by sorry
