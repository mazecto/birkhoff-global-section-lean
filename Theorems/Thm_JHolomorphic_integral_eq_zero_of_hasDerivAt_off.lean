import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Compact

section




namespace JHolomorphic

open MeasureTheory Set Filter Topology

private theorem integral_eq_zero_of_hasDerivAt_off_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 := by
  have h0 : Tendsto g (Filter.cocompact ℝ) (𝓝 0) := hgc.is_zero_at_infty
  have htop : Tendsto g atTop (𝓝 0) := h0.mono_left atTop_le_cocompact
  have hbot : Tendsto g atBot (𝓝 0) := h0.mono_left atBot_le_cocompact
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto hg.continuousWithinAt
    (fun r hr => hd r (ne_of_lt hr)) hi.integrableOn hbot
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto hg.continuousWithinAt
    (fun r hr => hd r (ne_of_gt hr)) hi.integrableOn htop
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn, h1, h2]
  abel

end JHolomorphic

open JHolomorphic

open MeasureTheory Set Filter Topology

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 :=
  integral_eq_zero_of_hasDerivAt_off_aux r₀ hg hgc hd hi

end

namespace JHolomorphic

open MeasureTheory Set Filter Topology

/-- Let `g : ℝ → E` be continuous with compact support and differentiable at every point other
than `r₀`, with derivative `g'` there, and suppose `g'` is integrable on `ℝ`. Then `∫ g' = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_off {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 := by
  first
  | exact _root_.solution r₀ hg hgc hd hi
  | (apply _root_.solution <;> assumption)

end JHolomorphic
