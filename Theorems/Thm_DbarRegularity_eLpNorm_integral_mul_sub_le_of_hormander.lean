import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Set
open scoped ENNReal NNReal

/-- `L^p` bound, `1 < p < ∞`, on `L¹ ∩ L^p` for convolution with an `L²` kernel `K` on `ℝ^d` that
satisfies the Hörmander condition with constant `B₁` and is bounded on `L²` with norm `B₂`; the
constant depends only on `d`, `p`, `B₁`, `B₂`. -/
theorem eLpNorm_integral_mul_sub_le_of_hormander {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : 1 < p)
    (B₁ B₂ : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ K : EuclideanSpace ℝ (Fin d) → ℂ, MemLp K 2 volume →
      (∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ B₁) →
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (x - y) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      ∀ f, Integrable f volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun x => ∫ y, K (x - y) * f y) (ENNReal.ofReal p) volume ≤
          A * eLpNorm f (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
