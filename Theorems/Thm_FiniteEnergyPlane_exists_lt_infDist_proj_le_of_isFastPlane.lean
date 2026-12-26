import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A fast plane approaches its orbit faster than the window rate. Let `u` be a fast
finite-energy plane with a nondegenerate end at `P`, and let `δ` be such that every eigenvalue of
`A_P` below `δ` has winding at most `1` and every eigenvalue above `δ` has winding at least `2`.
Then for some `μ < δ` and `C` the distance from `proj (u z)` to the image of `P` is at most
`C (1 + ‖z‖)^{μ/2π}` for all `z`. -/
theorem exists_lt_infDist_proj_le_of_isFastPlane (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (δ : ℝ)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k)) :
    ∃ μ < δ, ∃ C : ℝ, ∀ z : ℂ, infDist (proj H (u z)) (Set.range P.x) ≤
      C * (1 + ‖z‖) ^ (μ / (2 * π)) := by
  sorry

end FiniteEnergyPlane
