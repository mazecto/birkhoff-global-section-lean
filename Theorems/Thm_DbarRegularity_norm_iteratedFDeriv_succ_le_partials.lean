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

/-- The `(j+1)`-st derivative of a map on `ℂ` is bounded pointwise by the `j`-th derivatives of
its two partial derivatives `∂φ/∂s = Dφ(·) 1` and `∂φ/∂t = Dφ(·) i`. -/
theorem norm_iteratedFDeriv_succ_le_partials {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : ℂ → F} (j : ℕ) (hφ : ContDiff ℝ (j + 1) φ) (z : ℂ) :
    ‖iteratedFDeriv ℝ (j + 1) φ z‖
      ≤ ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ φ x 1) z‖
        + ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ φ x Complex.I) z‖ := by sorry

end DbarRegularity
