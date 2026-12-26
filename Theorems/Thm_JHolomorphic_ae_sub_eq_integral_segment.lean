import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `G` be the weak derivative of `f : ℂ → E` in the direction `a` on `W`: `∫ (Dφ · a) f = -∫ φ G`
for every real `C^∞` function `φ` with compact support in `W`. Assume `f` and `G` are integrable on
compact subsets of `W`, `G` is strongly measurable, and `B(c, r + ‖a‖) ⊆ W`. Then
`f (z + a) - f z = ∫₀¹ G (z + t a) dt` for almost every `z ∈ B(c, r)`. -/
theorem ae_sub_eq_integral_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set ℂ} {f G : ℂ → E} (a : ℂ)
    (hd : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, fderiv ℝ φ z a • f z = -∫ z, φ z • G z)
    (hf : ∀ K ⊆ W, IsCompact K → IntegrableOn f K) (hG : StronglyMeasurable G)
    (hGi : ∀ K ⊆ W, IsCompact K → IntegrableOn G K) (c : ℂ) (r : ℝ)
    (hb : ball c (r + ‖a‖) ⊆ W) :
    ∀ᵐ z ∂(volume.restrict (ball c r)), f (z + a) - f z = ∫ t in (0:ℝ)..1, G (z + (t:ℂ) * a) := by
  sorry

end JHolomorphic
