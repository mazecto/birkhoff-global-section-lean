import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix
open scoped ENNReal NNReal

/-- For `1 < p < ∞` there is `A` such that every `C¹` map `u : ℝ × ℝ → ℝ²ⁿ` that is `1`-periodic
in `t` and vanishes for large `|s|` satisfies, on the cylinder `ℝ × S¹`,
`‖∂ₛu‖_p + ‖∂ₜu‖_p ≤ A ‖∂ₛu + J₀ ∂ₜu‖_p + A ‖u‖_p`. -/
theorem periodic_cauchyRiemann_estimate (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ A : ℝ≥0, ∀ u : ℝ × ℝ → Vec n, ContDiff ℝ 1 u → (∀ s t, u (s, t + 1) = u (s, t)) →
      (∃ R : ℝ, ∀ s t, R < |s| → u (s, t) = 0) →
      eLpNorm (partialS u) p cylMeasure + eLpNorm (partialT u) p cylMeasure ≤
        A * eLpNorm (fun x => partialS u x + Matrix.toEuclideanLin (J₀ n) (partialT u x)) p
            cylMeasure + A * eLpNorm u p cylMeasure := by
  sorry

end CauchyRiemannIndex
