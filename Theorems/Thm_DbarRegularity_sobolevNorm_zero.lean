import Definitions.Def_DbarRegularity_Setting

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The `W^{k,p}(U)` norm of the zero map vanishes. -/
theorem sobolevNorm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : ℝ≥0∞)
    (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 := by
  sorry

end DbarRegularity
