import Definitions.Def_DbarRegularity_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Weak type `(1, 1)` for convolution with an `L²` kernel `K` on `ℝ^d` that satisfies the
Hörmander condition with constant `B₁` and is bounded on `L²` with norm `B₂`:
`|{|K * f| > α}| ≤ C (1 + B₁ + B₂²) ‖f‖₁ / α`, with `C` depending only on `d`. -/
theorem weakType_one_integral_mul_sub_of_hormander {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ≥0, ∀ (K : EuclideanSpace ℝ (Fin d) → ℂ), MemLp K 2 volume → ∀ B₁ B₂ : ℝ≥0,
      (∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ B₁) →
      (∀ g, MemLp g 2 volume →
        eLpNorm (fun x => ∫ y, K (x - y) * g y) 2 volume ≤ B₂ * eLpNorm g 2 volume) →
      ∀ f, MemLp f 1 volume → ∀ α : ℝ≥0, 0 < α →
        volume {x | (α : ℝ≥0∞) < ‖∫ y, K (x - y) * f y‖ₑ} ≤
          ((C * (1 + B₁ + B₂ ^ 2) : ℝ≥0) : ℝ≥0∞) / α * eLpNorm f 1 volume := by sorry

end DbarRegularity
