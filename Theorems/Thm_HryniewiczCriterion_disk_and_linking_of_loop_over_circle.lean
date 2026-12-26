import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- Transverse loops over a round circle. Let `γ` be a smooth `1`-periodic loop in `ℝ⁴` whose
`(p₁, p₂)`-part runs once counterclockwise around a round circle of radius `r > 0`. If `γ` is positively
transverse to `ker λ₀`, then its radial projection bounds a smoothly embedded closed disk in the unit
sphere, and `γ` has linking number `-1` with its small push-offs along `Q₂ γ`. -/
theorem disk_and_linking_of_loop_over_circle (r α : ℝ) (hr : 0 < r) (w₁ w₂ : ℝ → ℝ)
    (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) (hp₁ : ∀ s, w₁ (s + 1) = w₁ s)
    (hp₂ : ∀ s, w₂ (s + 1) = w₂ s) (γ : ℝ → R4)
    (hγ : ∀ s, γ s = ![w₁ s, r * Real.cos (2 * Real.pi * s + α), w₂ s,
      r * Real.sin (2 * Real.pi * s + α)])
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s)) :
    (∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (γ s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) (-1) := by sorry

end HryniewiczCriterion
