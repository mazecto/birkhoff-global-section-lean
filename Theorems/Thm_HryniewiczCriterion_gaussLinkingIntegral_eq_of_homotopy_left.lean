import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- The Gauss linking integral in `S³` from a fixed pole `N` is invariant when the first loop moves through a `C²` family of closed
loops that miss the second loop and `N`. -/
theorem gaussLinkingIntegral_eq_of_homotopy_left (N : R4) (hN : euclidNorm N = 1)
    (F : ℝ → ℝ → R4) (γ : ℝ → R4) (hF : ContDiff ℝ 2 (Function.uncurry F)) (hγ : ContDiff ℝ 2 γ)
    (hFper : ∀ τ s, F τ (s + 1) = F τ s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hFunit : ∀ τ s, euclidNorm (F τ s) = 1) (hγunit : ∀ t, euclidNorm (γ t) = 1)
    (hFN : ∀ τ s, F τ s ≠ N) (hγN : ∀ t, γ t ≠ N) (hne : ∀ τ s t, F τ s ≠ γ t) :
    gaussLinkingIntegral N (F 0) γ = gaussLinkingIntegral N (F 1) γ := by
  sorry

end HryniewiczCriterion
