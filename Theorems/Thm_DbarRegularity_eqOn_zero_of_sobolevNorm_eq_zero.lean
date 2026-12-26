import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

/-- A map continuous on an open set `U` whose `W^{k,p}(U)` norm vanishes (`p ≠ 0`) is zero on `U`. -/
theorem eqOn_zero_of_sobolevNorm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0) (U : Set ℂ) (hU : IsOpen U) (f : ℂ → E)
    (hf : ContinuousOn f U) (h0 : sobolevNorm k p U f = 0) :
    Set.EqOn f 0 U := by
  sorry

end DbarRegularity
