import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Distance to a prime orbit in the tube around it. For a prime periodic Reeb orbit `P = (x, T)`
there are `c, ρ > 0` such that for every `τ` and every `h ∈ ξ_{x(τ)}` with `‖h‖ ≤ ρ`, the point
`proj (x(τ) + h)` has distance at least `c ‖h‖` from the image of `P`. -/
theorem exists_mul_norm_le_infDist_proj_add_of_isPrime {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime) :
    ∃ c > 0, ∃ ρ > 0, ∀ (τ : ℝ) (h : V n), IsInXi H (P.x τ) h → ‖h‖ ≤ ρ →
      c * ‖h‖ ≤ infDist (proj H (P.x τ + h)) (Set.range P.x) := by
  sorry

end FiniteEnergyPlane
