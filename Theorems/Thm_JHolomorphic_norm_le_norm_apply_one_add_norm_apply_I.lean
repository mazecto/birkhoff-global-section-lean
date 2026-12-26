import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- The operator norm of a real-linear map `T` on `ℂ` is at most `‖T 1‖ + ‖T i‖`. -/
theorem norm_le_norm_apply_one_add_norm_apply_I {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℂ →L[ℝ] F) : ‖T‖ ≤ ‖T 1‖ + ‖T Complex.I‖ := by
  sorry

end JHolomorphic
