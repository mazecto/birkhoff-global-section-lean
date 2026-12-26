import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Compact

namespace JHolomorphic

open MeasureTheory Set Filter Topology

/-- Let `g : ℝ → E` be continuous with compact support and differentiable at every point other
than `r₀`, with derivative `g'` there, and suppose `g'` is integrable on `ℝ`. Then `∫ g' = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_off {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 := by
  sorry

end JHolomorphic
