import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal NNReal

/-- For `2 < p < ∞`, the first component of every `w ∈ W^{1,p}(ℝ × S¹)` has a continuous
representative, `1`-periodic in `t`; every such representative is bounded by `C ‖w‖` (with `C`
independent of `w`) and tends to `0` as `|s| → ∞`, uniformly in `t`. -/
theorem exists_continuous_representative_of_mem_W1p (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (n : ℕ) :
    ∃ C : ℝ, ∀ w ∈ W1p p n,
      (∃ g : ℝ × ℝ → Vec n, Continuous g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
        (w.1 : ℝ × ℝ → Vec n) =ᵐ[cylMeasure] g) ∧
      ∀ g : ℝ × ℝ → Vec n, Continuous g → (∀ s t, g (s, t + 1) = g (s, t)) →
        (w.1 : ℝ × ℝ → Vec n) =ᵐ[cylMeasure] g →
        (∀ x, ‖g x‖ ≤ C * ‖w‖) ∧ ∀ ε > 0, ∃ R : ℝ, ∀ s t, R < |s| → ‖g (s, t)‖ < ε := by
  sorry

end CauchyRiemannIndex
