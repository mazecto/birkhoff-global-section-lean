import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory FourierTransform
open scoped ENNReal

/-- `‖𝓕 f‖_∞ ≤ ‖f‖₁`, pointwise. -/
theorem enorm_fourier_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f volume)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖𝓕 f ξ‖ₑ ≤ eLpNorm f 1 volume := by sorry

end DbarRegularity
