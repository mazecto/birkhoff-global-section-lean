import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- Multiplication by an operator-valued map that is `C^k` on the closed unit disk is bounded in
`W^{k,p}` of the open unit disk `D`, `1 ≤ p`: there is a constant `C` such that
`‖h‖_{W^{k,p}(D)} ≤ C ‖f‖_{W^{k,p}(D)}` whenever `f` is `C^k` on `D` and `h(z) = M(z) f(z)` on `D`. -/
theorem sobolevNorm_le_of_eq_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (M : ℂ → E →L[ℝ] F) (hM : ContDiffOn ℝ k M (closedBall 0 1)) :
    ∃ C : ℝ≥0, ∀ (f : ℂ → E) (h : ℂ → F), ContDiffOn ℝ k f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, h z = M z (f z)) →
      sobolevNorm k p (ball 0 1) h ≤ C * sobolevNorm k p (ball 0 1) f := by
  sorry

end DbarRegularity
