import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- Integrability of `y ↦ K (x - y) * f y` for `K, f ∈ L²`. -/
theorem integrable_mul_sub_of_memLp_two {d : ℕ} {K f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : MemLp K 2 volume) (hf : MemLp f 2 volume) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => K (x - y) * f y) volume := by sorry

end DbarRegularity
