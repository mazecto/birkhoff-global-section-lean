import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

section




namespace DbarRegularity

open MeasureTheory FourierTransform
open scoped ENNReal

/-- `‖𝓕 f‖_∞ ≤ ‖f‖₁`, pointwise. -/
private theorem enorm_fourier_le_proof {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖𝓕 f ξ‖ₑ ≤ eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hf,
    ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal
    (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)

end DbarRegularity

open DbarRegularity

open MeasureTheory FourierTransform
open scoped ENNReal

private theorem solution {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖𝓕 f ξ‖ₑ ≤ eLpNorm f 1 volume :=
  enorm_fourier_le_proof f hf ξ

end

namespace DbarRegularity

open MeasureTheory FourierTransform
open scoped ENNReal

/-- `‖𝓕 f‖_∞ ≤ ‖f‖₁`, pointwise. -/
theorem enorm_fourier_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖𝓕 f ξ‖ₑ ≤ eLpNorm f 1 volume := by
  first
  | exact _root_.solution f hf ξ
  | (apply _root_.solution <;> assumption)

end DbarRegularity
