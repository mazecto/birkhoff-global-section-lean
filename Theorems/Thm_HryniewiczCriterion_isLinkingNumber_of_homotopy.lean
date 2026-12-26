import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- The linking number in `S³` is invariant when the first loop moves through a `C²` family of closed loops that miss the second
loop. -/
theorem isLinkingNumber_of_homotopy (F : ℝ → ℝ → R4) (γ : ℝ → R4)
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hγ : ContDiff ℝ 2 γ)
    (hFper : ∀ τ s, F τ (s + 1) = F τ s) (hγper : ∀ t, γ (t + 1) = γ t)
    (hFunit : ∀ τ s, euclidNorm (F τ s) = 1) (hγunit : ∀ t, euclidNorm (γ t) = 1)
    (hne : ∀ τ s t, F τ s ≠ γ t) (n : ℤ) (h : IsLinkingNumber (F 0) γ n) :
    IsLinkingNumber (F 1) γ n := by
  sorry

end HryniewiczCriterion
