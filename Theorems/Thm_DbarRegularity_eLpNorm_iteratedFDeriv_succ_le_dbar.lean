import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-- Higher-order `L^p` estimate for the Cauchy–Riemann operator on the whole plane: for `1 < p`
there is `A` such that for every `j` and every smooth compactly supported `φ : ℂ → ℂⁿ`,
`‖D^{j+1} φ‖_{L^p} ≤ 2^j A ‖D^j (∂̄φ)‖_{L^p}`. -/
theorem eLpNorm_iteratedFDeriv_succ_le_dbar (n : ℕ) (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0, ∀ (j : ℕ) (φ : ℂ → EuclideanSpace ℂ (Fin n)), ContDiff ℝ ∞ φ →
      HasCompactSupport φ →
      eLpNorm (iteratedFDeriv ℝ (j + 1) φ) (ENNReal.ofReal p) volume
        ≤ ((2 ^ j * A : ℝ≥0) : ℝ≥0∞)
          * eLpNorm (iteratedFDeriv ℝ j (dbar φ)) (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
