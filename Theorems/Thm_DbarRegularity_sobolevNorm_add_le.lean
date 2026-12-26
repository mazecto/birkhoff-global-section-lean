import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The triangle inequality for the `W^{k,p}(U)` norm on an open set `U`, for `p ≥ 1` and maps that are
`C^k` on `U`: `‖f + g‖_{W^{k,p}(U)} ≤ ‖f‖_{W^{k,p}(U)} + ‖g‖_{W^{k,p}(U)}`. -/
theorem sobolevNorm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U) :
    sobolevNorm k p U (f + g) ≤ sobolevNorm k p U f + sobolevNorm k p U g := by
  sorry

end DbarRegularity
