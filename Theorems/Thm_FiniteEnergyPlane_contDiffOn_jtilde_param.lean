import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- Joint smoothness of `J̃` in a parameter. If `S = H⁻¹(1)` is strictly star-shaped and
`(p, y) ↦ J p y` is smooth on `Λ × V n` (no compatibility is assumed), then
`(p, y) ↦ J̃_{J p}(y) = Jtilde H (J p) y` is smooth on `Λ × (V n \ {0})`. -/
theorem contDiffOn_jtilde_param {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V n → V n →L[ℝ] V n)
    (hJ : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)) :
    ContDiffOn ℝ ∞ (fun q : Λ × V n => Jtilde H (J q.1) q.2) (univ ×ˢ {y | y ≠ 0}) := by
  sorry

end FiniteEnergyPlane
