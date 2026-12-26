import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal NNReal

/-- For `1 ≤ p < ∞` and a `C¹` map `g : ℝᵐ → F` into a Banach space, the `Lᵖ` norm of the
translation difference `x ↦ g (x + h) - g x` is at most `|h|` times the `Lᵖ` norm of `|Dg|`. -/
theorem eLpNorm_translate_sub_le {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (g : EuclideanSpace ℝ (Fin m) → F) (hg : ContDiff ℝ 1 g) (h : EuclideanSpace ℝ (Fin m)) :
    eLpNorm (fun x => g (x + h) - g x) p volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm (fun x => ‖fderiv ℝ g x‖) p volume := by
  sorry

end CauchyRiemannIndex
