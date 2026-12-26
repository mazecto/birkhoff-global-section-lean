import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A fast plane approaches its asymptotic orbit at a window rate. Let `u` be a fast finite-energy
plane asymptotic to `P` at `∞`, and let `δ < 0` be such that every eigenvalue of `A_P` below `δ`
has winding number at most `1` and every eigenvalue above `δ` has winding number at least `2`.
Then for some `C` the distance from `proj (u z)` to the image of `P` is at most
`C (1 + ‖z‖)^{δ/2π}` for all `z`. -/
theorem infDist_proj_le_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (δ : ℝ) (hδ : δ < 0)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k)) :
    ∃ C : ℝ, ∀ z : ℂ, infDist (proj H (u z)) (Set.range P.x) ≤
      C * (1 + ‖z‖) ^ (δ / (2 * π)) := by
  sorry

end FiniteEnergyPlane
