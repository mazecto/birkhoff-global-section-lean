import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Bound for the boundary term of a closed curve. Let `σ` be a continuous bilinear form on a Banach
space `F`, let `γ` be `C¹` on `[a, b]` with derivative `γ'` and `γ a = γ b`, and let `q ∈ F`. Then
`|∫ₐᵇ σ(γ - q, γ')| ≤ ‖σ‖ (b - a) ∫ₐᵇ ‖γ'‖²`. -/
theorem abs_integral_bilin_sub_le_of_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) {γ γ' : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc a b))
    (hper : γ a = γ b) (q : F) :
    |∫ t in a..b, σ (γ t - q) (γ' t)| ≤ ‖σ‖ * (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
