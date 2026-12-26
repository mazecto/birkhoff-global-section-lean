import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The convolution-type integral `x ↦ ∫ K(x - y) f(y) dy` of a.e.-strongly measurable functions
is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_integral_mul_sub {d : ℕ} (K f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x => ∫ y, K (x - y) * f y) volume := by sorry

end DbarRegularity
