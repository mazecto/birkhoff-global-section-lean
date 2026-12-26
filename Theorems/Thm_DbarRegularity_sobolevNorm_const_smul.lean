import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

/-- Homogeneity of the `W^{k,p}(U)` norm on an open set `U` for maps that are `C^k` on `U`:
`‖c • f‖_{W^{k,p}(U)} = |c| ‖f‖_{W^{k,p}(U)}` for every real `c`. -/
theorem sobolevNorm_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (c : ℝ) (f : ℂ → E) (hf : ContDiffOn ℝ k f U) :
    sobolevNorm k p U (c • f) = ‖c‖ₑ * sobolevNorm k p U f := by
  sorry

end DbarRegularity
