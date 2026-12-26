import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A disk in `S` is totally real for `J̃` away from the zeros of its characteristic field. Let `e`
embed the disk of radius `ρ` into `S` and let `z ∈ B_ρ` with `charField e z ≠ 0`. Then the tangent plane
`P = De(z)(ℂ)` and its image `J̃(e z) P` are complementary subspaces of `ℝ⁴`. -/
theorem isCompl_range_fderiv_map_jtilde (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (hc : charField e z ≠ 0) :
    IsCompl (LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] V 1))
      ((LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] V 1)).map (Jtilde H J (e z) : V 1 →ₗ[ℝ] V 1)) := by
  sorry

end FiniteEnergyPlane
