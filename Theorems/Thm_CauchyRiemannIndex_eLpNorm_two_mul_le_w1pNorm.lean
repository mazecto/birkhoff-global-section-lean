import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal NNReal

/-- Sobolev inequality on the cylinder `ℝ × S¹`: for `1 < p < ∞` there is a constant `C` with
`‖u‖_{L^{2p}} ≤ C ‖u‖_{W^{1,p}}` for every test section `u`. -/
theorem eLpNorm_two_mul_le_w1pNorm (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, IsTestSection u →
      eLpNorm u (2 * p) cylMeasure ≤ C * w1pNorm p u := by
  sorry

end CauchyRiemannIndex
