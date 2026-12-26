import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

open HryniewiczCriterion

theorem HryniewiczCriterion.gaussLinkingIntegral_planar_homotopy (E : Plane → R4) (U : Set Plane) (hU : IsOpen U) (K : Set Plane) (hKU : K ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hEunit : ∀ v ∈ K, euclidNorm (E v) = 1)
    (γ : ℝ → R4) (hγ : ContDiff ℝ 2 γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (hγunit : ∀ t, euclidNorm (γ t) = 1) (hKγ : ∀ v ∈ K, ∀ t, E v ≠ γ t)
    (N : R4) (hN : euclidNorm N = 1) (hNγ : ∀ t, γ t ≠ N) (hNE : ∀ v ∈ K, E v ≠ N)
    (L : ℝ → ℝ → Plane) (hL : ContDiff ℝ 2 (Function.uncurry L))
    (hLper : ∀ τ s, L τ (s + 1) = L τ s) (hLK : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s, L τ s ∈ K) :
    gaussLinkingIntegral N (fun s => E (L 0 s)) γ = gaussLinkingIntegral N (fun s => E (L 1 s)) γ := by sorry
