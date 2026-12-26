import Mathlib

open Filter Topology
open scoped ContDiff

namespace SmoothAnalysis

/-- If a compact set `K` meets every open ray from the origin exactly once, and a function `H`, smooth near `K`, vanishes on `K` with nonzero
radial derivative, then the scaling factor onto `K` is smooth away from the origin. -/
theorem exists_contDiffAt_ray_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∉ K) {H : E → ℝ} (hH : ∀ s ∈ K, ContDiffAt ℝ ∞ H s)
    (hz : ∀ s ∈ K, H s = 0) (hr : ∀ s ∈ K, fderiv ℝ H s s ≠ 0) (hex : ∀ y : E, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • y ∈ K)
    (huniq : ∀ (y : E) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t) :
    ∃ l : E → ℝ, (∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y) ∧ ∀ s ∈ K, l s = 1 := by sorry

end SmoothAnalysis
