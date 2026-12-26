import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- For `K ∈ L²(ℝ^d)` and `f ∈ L¹(ℝ^d)`, the integrand `y ↦ K(x - y) f(y)` is integrable for almost
every `x`. -/
theorem ae_integrable_mul_sub_of_memLp_two_of_integrable {d : ℕ}
    {K f : EuclideanSpace ℝ (Fin d) → ℂ} (hK : MemLp K 2 volume) (hf : Integrable f volume) :
    ∀ᵐ x, Integrable (fun y => K (x - y) * f y) volume := by sorry

end DbarRegularity
