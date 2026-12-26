import Theorems.Thm_DbarRegularity_lintegral_sq_lintegral_mul_le
import Mathlib.MeasureTheory.Integral.Prod

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- `‖∫ h(· - y) f(y) dy‖_{L²} ≤ ‖h‖_{L²} ‖f‖_{L¹}`. -/
theorem eLpNorm_integral_mul_sub_le {d : ℕ} (h f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hh : AEStronglyMeasurable h volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫ y, h (x - y) * f y) 2 volume ≤ eLpNorm h 2 volume * eLpNorm f 1 volume := by sorry

end DbarRegularity
