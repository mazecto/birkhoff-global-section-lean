import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- For `K, g ∈ L²(ℝ^d)` and `f ∈ L¹(ℝ^d)`:
`∫ (∫ K(x - y) f(y) dy) g(x) dx = ∫ (∫ K(x - y) g(x) dx) f(y) dy`. -/
theorem integral_integral_mul_sub_mul_comm {d : ℕ} {K f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : MemLp K 2 volume) (hf : Integrable f volume) (hg : MemLp g 2 volume) :
    ∫ x, (∫ y, K (x - y) * f y) * g x = ∫ y, (∫ x, K (x - y) * g x) * f y := by sorry

end DbarRegularity
