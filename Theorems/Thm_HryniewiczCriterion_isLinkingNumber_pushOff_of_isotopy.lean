import Mathlib
import Definitions.Def_HryniewiczCriterion_Basic
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

/-- Linking numbers with a push-off under a framed isotopy. -/
theorem isLinkingNumber_pushOff_of_isotopy (Γ E : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hE : ContDiff ℝ ∞ (Function.uncurry E))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hEper : ∀ τ s, E τ (s + 1) = E τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s, E τ s]) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ n : ℤ,
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • E 0 s)) n →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • E 1 s)) n := by
  sorry

end HryniewiczCriterion
