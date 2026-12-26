import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory FourierTransform
open scoped ENNReal

/-- Plancherel on `L¹ ∩ L²` for the Fourier integral. -/
theorem eLpNorm_fourier_two_eq {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by sorry

end DbarRegularity
