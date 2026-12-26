import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A `C¹` map on a finite-dimensional space that separates the off-diagonal pairs of a compact set
`Q` of pairs of points, and has injective derivative at the diagonal pairs of `Q`, satisfies a
uniform lower Lipschitz bound on `Q`. -/
theorem exists_mul_norm_sub_le_of_isCompact_pairs {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (hG : ContDiff ℝ 1 G) (Q : Set (E × E)) (hQ : IsCompact Q)
    (hne : ∀ p ∈ Q, p.1 ≠ p.2 → G p.1 ≠ G p.2)
    (hd : ∀ p ∈ Q, p.1 = p.2 → Function.Injective (fderiv ℝ G p.1)) :
    ∃ c > 0, ∀ p ∈ Q, c * ‖p.1 - p.2‖ ≤ ‖G p.1 - G p.2‖ := by
  sorry

end FiniteEnergyPlane
