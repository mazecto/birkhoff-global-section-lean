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

/-- The Cauchy–Riemann operator commutes with a fixed directional derivative on `C²` maps. -/
theorem dbar_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : ℂ → E}
    (hφ : ContDiff ℝ 2 φ) (w : ℂ) :
    dbar (fun z => fderiv ℝ φ z w) = fun z => fderiv ℝ (dbar φ) z w := by sorry

end DbarRegularity
