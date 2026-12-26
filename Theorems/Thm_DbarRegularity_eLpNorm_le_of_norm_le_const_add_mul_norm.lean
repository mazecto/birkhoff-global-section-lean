import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- `L^p` bound from a pointwise bound: if `1 ≤ p < ∞` and `‖g x‖ ≤ c₀ + c₁ ‖u x‖ + c₂ ‖w x‖` for
`μ`-a.e. `x`, with `c₀, c₁, c₂ ≥ 0` and `u, w` a.e. strongly measurable, then
`‖g‖_p ≤ c₀ μ(univ)^{1/p} + c₁ ‖u‖_p + c₂ ‖w‖_p`. -/
theorem eLpNorm_le_of_norm_le_const_add_mul_norm {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (g : α → E) (u : α → F) (w : α → G)
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) (c₀ c₁ c₂ : ℝ)
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ c₀ + c₁ * ‖u x‖ + c₂ * ‖w x‖) :
    eLpNorm g p μ ≤ ENNReal.ofReal c₀ * μ Set.univ ^ (1 / p.toReal) +
      ENNReal.ofReal c₁ * eLpNorm u p μ + ENNReal.ofReal c₂ * eLpNorm w p μ := by
  sorry

end DbarRegularity
