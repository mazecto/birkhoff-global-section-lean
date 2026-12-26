import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace DbarRegularity

open MeasureTheory Set
open scoped ENNReal

/-- For every `a ∈ [0, ∞]` and every real `q > 0`,
`∫_{t > 0, t < a} q t^(q-1) dt = a^q` (as a lower Lebesgue integral in `[0, ∞]`). -/
theorem lintegral_Ioi_indicator_rpow (a : ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < a}.indicator
      (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t = a ^ q := by sorry

end DbarRegularity
