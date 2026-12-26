import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Group law of the flow of a smooth compactly supported vector field on `ℂ`: if `ψ` is a flow of `X`
(`ψ_0 = id` and `∂ₛ ψ_s y = X(ψ_s y)`), then `ψ_s ∘ ψ_r = ψ_{s+r}`. -/
theorem flow_add_apply (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXK : HasCompactSupport X)
    (ψ : ℝ → ℂ → ℂ) (hψ0 : ∀ y, ψ 0 y = y)
    (hψd : ∀ t y, HasDerivAt (fun s => ψ s y) (X (ψ t y)) t) (s r : ℝ) (y : ℂ) :
    ψ s (ψ r y) = ψ (s + r) y := by
  sorry

end FiniteEnergyPlane
