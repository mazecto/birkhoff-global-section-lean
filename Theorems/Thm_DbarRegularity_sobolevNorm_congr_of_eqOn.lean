import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- On an open set `U`, the `W^{k,p}(U)` norm only depends on the values on `U`: maps that agree on `U`
have the same `W^{k,p}(U)` norm. -/
theorem sobolevNorm_congr_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g := by
  sorry

end DbarRegularity
