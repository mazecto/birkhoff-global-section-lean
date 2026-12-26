import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- For `1 < p < ∞` and `n : ℕ` there is `A` such that every `C¹` map `φ : ℂ → ℂⁿ` with compact
support satisfies `‖φ_s‖_p + ‖φ_t‖_p ≤ A ‖∂̄φ‖_p`. -/
theorem cauchyRiemann_lp_euclidean (n : ℕ) (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0, ∀ φ : ℂ → EuclideanSpace ℂ (Fin n), ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm (fun z => fderiv ℝ φ z 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => fderiv ℝ φ z Complex.I) (ENNReal.ofReal p) volume
        ≤ A * eLpNorm (dbar φ) (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
