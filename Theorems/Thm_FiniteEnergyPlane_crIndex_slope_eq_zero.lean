import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For slopes `a, b ∈ (0, 2π)` of a smooth weight `χ`, the operator `∂ₛ + J₀ ∂ₜ + χ'(s)` on the
cylinder has Fredholm index `0`. -/
theorem crIndex_slope_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (a b : ℝ) (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχa : ∀ s ≤ -1, deriv χ s = a)
    (hχb : ∀ s ≥ 1, deriv χ s = b) :
    crIndex p (fun x => deriv χ x.1 • (1 : Mat 1)) = 0 := by
  sorry

end FiniteEnergyPlane
