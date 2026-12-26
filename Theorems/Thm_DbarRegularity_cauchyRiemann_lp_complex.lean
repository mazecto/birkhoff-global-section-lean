import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- For `1 < p < ∞` there is `A` such that every complex-valued `C¹` map `f : ℂ → ℂ` with compact
support satisfies `‖f_s‖_p + ‖f_t‖_p ≤ A ‖∂̄f‖_p`, where `z = s + i t`, `f_s = fderiv ℝ f z 1` and
`f_t = fderiv ℝ f z i`. -/
theorem cauchyRiemann_lp_complex (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      eLpNorm (fun z => fderiv ℝ f z 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => fderiv ℝ f z Complex.I) (ENNReal.ofReal p) volume
        ≤ A * eLpNorm (dbar f) (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
