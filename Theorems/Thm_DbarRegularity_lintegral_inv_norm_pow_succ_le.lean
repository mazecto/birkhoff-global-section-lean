import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace DbarRegularity

open MeasureTheory Set
open scoped ENNReal

/-- In `ℝ^d`, the tail integral of `|x|^{-(d+1)}` over `{|x| ≥ R}` is bounded by `C / R`, with a
constant `C` depending only on `d`. -/
theorem lintegral_inv_norm_pow_succ_le (d : ℕ) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | R ≤ ‖x‖}, ENNReal.ofReal ((‖x‖ ^ (d + 1))⁻¹)
        ≤ ENNReal.ofReal (C / R) := by sorry

end DbarRegularity
