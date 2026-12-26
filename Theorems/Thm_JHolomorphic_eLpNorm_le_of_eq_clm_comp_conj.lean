import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic

namespace JHolomorphic

open MeasureTheory
open scoped ENNReal

/-- Let `1 ≤ p ≤ ∞`, let `A : E → E` be a continuous linear map and let `f, g : ℂ → E` with `f`
a.e. strongly measurable and `g` a.e. strongly measurable on the upper half-plane
`H = {Im z > 0}`. If `f = g` on `H` and `f(z) = A (g (z̄))` for `Im z < 0`, then
`‖f‖_{L^p(ℂ)} ≤ (1 + ‖A‖) ‖g‖_{L^p(H)}`. -/
theorem eLpNorm_le_of_eq_clm_comp_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (A : E →L[ℝ] E) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g (volume.restrict {z : ℂ | 0 < z.im}))
    (h₁ : ∀ z : ℂ, 0 < z.im → f z = g z)
    (h₂ : ∀ z : ℂ, z.im < 0 → f z = A (g ((starRingEnd ℂ) z))) :
    eLpNorm f p volume ≤ (1 + ‖A‖ₑ) * eLpNorm g p (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end JHolomorphic
