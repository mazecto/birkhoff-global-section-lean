import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace DbarRegularity

open MeasureTheory Metric Set
open scoped ENNReal ContDiff

/-- The kernel `1 / (y₀ + i y₁)²` on `ℝ²` satisfies Stein's size, Hörmander and cancellation
conditions for some constant `B`. -/
theorem inv_sq_kernel_conditions (K : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hK : ∀ y, K y = 1 / ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) ^ 2) :
    ∃ B : ℝ, AEStronglyMeasurable K volume ∧
      (∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ 2) ∧
      (∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal B) ∧
      (∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ → ∫ x in {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}, K x = 0) := by sorry

end DbarRegularity
