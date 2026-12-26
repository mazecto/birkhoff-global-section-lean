import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace DbarRegularity

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- `∫_{t > 0, t ≥ a} s t^(-s-1) dt = a^(-s)` for every `a ∈ [0, ∞]` and `s > 0`
(as a lower Lebesgue integral in `[0, ∞]`, with `0^(-s) = ∞` and `∞^(-s) = 0`). -/
theorem lintegral_Ioi_indicator_rpow_neg (a : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | a ≤ ENNReal.ofReal t}.indicator
      (fun t => ENNReal.ofReal (s * t ^ (-s - 1))) t = a ^ (-s) := by sorry

end DbarRegularity
