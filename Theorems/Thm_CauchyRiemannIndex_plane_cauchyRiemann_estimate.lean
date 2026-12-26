import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix
open scoped ENNReal NNReal

/-- For `1 < p < ∞` there is `A` such that every `C¹` map `v : ℝ × ℝ → ℝ²ⁿ` with compact support
satisfies `‖∂ₛv‖_p + ‖∂ₜv‖_p ≤ A ‖∂ₛv + J₀ ∂ₜv‖_p` on the plane. -/
theorem plane_cauchyRiemann_estimate (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ A : ℝ≥0, ∀ v : ℝ × ℝ → Vec n, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm (partialS v) p volume + eLpNorm (partialT v) p volume ≤
        A * eLpNorm (fun x => partialS v x + Matrix.toEuclideanLin (J₀ n) (partialT v x)) p volume := by
  sorry

end CauchyRiemannIndex
