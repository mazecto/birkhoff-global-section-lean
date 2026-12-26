import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open scoped ContDiff

/-- The `j`-th derivative of a directional derivative `x ↦ Dg(x) w` is bounded by `‖w‖` times the
`(j+1)`-st derivative of `g`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {D F : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : D → F} (j : ℕ)
    (hg : ContDiff ℝ (j + 1) g) (w z : D) :
    ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ g x w) z‖
      ≤ ‖w‖ * ‖iteratedFDeriv ℝ (j + 1) g z‖ := by sorry

end DbarRegularity
