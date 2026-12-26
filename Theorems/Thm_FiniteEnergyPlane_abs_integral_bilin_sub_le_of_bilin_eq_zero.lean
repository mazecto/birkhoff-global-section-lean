import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Interval

/-- Bound for the boundary term of an open curve. Let `σ` be a continuous bilinear form on a Banach
space `F`, `q ∈ F`, and let `γ` be continuous on `[a, b]` with derivative `γ'` on `(a, b)`, where
`γ'` is continuous on `[a, b]`. If `σ(γ a - q, γ b - γ a) = 0` (for instance `γ a = γ b`), then
`|∫_a^b σ(γ - q, γ')| ≤ ‖σ‖ (b - a) ∫_a^b ‖γ'‖²`. -/
theorem abs_integral_bilin_sub_le_of_bilin_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) {γ γ' : ℝ → F} {a b : ℝ}
    (hab : a ≤ b) (hγc : ContinuousOn γ (Icc a b)) (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) (q : F) (h0 : σ (γ a - q) (γ b - γ a) = 0) :
    |∫ t in a..b, σ (γ t - q) (γ' t)| ≤ ‖σ‖ * (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
