import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a slab of the symplectization the Euclidean size of the derivative is controlled by the
`ℝ`-invariant one. For a strictly star-shaped level and `A ∈ ℝ` there is `M` such that for every
map `u : ℂ → ℝ^{2n+2}` differentiable at `z` with `u(z) ≠ 0` and `|a(u(z))| ≤ A`,
`‖Du(z)‖ ≤ M |∇u(z)|`, where `|∇u| = ‖D(a ∘ u)‖ + ‖D(proj ∘ u)‖` is `gradNorm`. -/
theorem norm_fderiv_le_mul_gradNorm {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (A : ℝ) :
    ∃ M : ℝ, ∀ (u : ℂ → V n) (z : ℂ), DifferentiableAt ℝ u z → u z ≠ 0 →
      |aCoord H (u z)| ≤ A → ‖fderiv ℝ u z‖ ≤ M * gradNorm H u z := by
  sorry

end FiniteEnergyPlane
