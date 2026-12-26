import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal NNReal

/-- Pointwise bound on the cylinder `ℝ × S¹` for `2 < p < ∞`: there is a constant `C` with
`‖u x‖ ≤ C ‖u‖_{W^{1,p}}` for every test section `u` and every point `x`. -/
theorem enorm_le_w1pNorm_of_isTestSection {n : ℕ} (p : ℝ≥0∞) (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ, ∀ u : ℝ × ℝ → Vec n, IsTestSection u → ∀ x : ℝ × ℝ,
      ‖u x‖ₑ ≤ ENNReal.ofReal C * w1pNorm p u := by
  sorry

end CauchyRiemannIndex
