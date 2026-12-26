import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace WeakDerivative

open MeasureTheory
open scoped ContDiff

/-- **A weak directional derivative of a `C¹` map is the classical one.** Let `u` be `C¹` on an open
subset `S` of a finite-dimensional real normed space `E`, let `v ∈ E`, and let `h` be locally integrable
on `S` with `∫ (∂_v φ) u = - ∫ φ h` for all real test functions `φ` with compact support in `S`. Then
`Du(x) v = h x` for almost every `x ∈ S`. -/
theorem ae_fderiv_eq_of_integral_smul_eq_neg {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {S : Set E} (hS : IsOpen S)
    {u h : E → G} (hu : ContDiffOn ℝ 1 u S) (v : E) (hh : LocallyIntegrableOn h S μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ x, fderiv ℝ φ x v • u x ∂μ = -∫ x, φ x • h x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ S → fderiv ℝ u x v = h x := by
  sorry

end WeakDerivative
