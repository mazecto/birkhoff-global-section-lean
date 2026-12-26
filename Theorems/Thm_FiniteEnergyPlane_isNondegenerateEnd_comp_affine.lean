import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u` has a nondegenerate end at the puncture `z₀` (cylindrical coordinates `cylEndAt z₀`)
over `P` with sign `ε`, then `z ↦ u (z₀ + r z)` (`r > 0`) has a nondegenerate end at `0` (cylindrical
coordinates `cylEnd`) over the same `P` with the same sign. -/
theorem isNondegenerateEnd_comp_affine {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (z₀ : ℂ) (r : ℝ)
    (hr : 0 < r) (P : ReebOrbit H) (ε : ℝ) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P ε) :
    IsNondegenerateEnd H (fun z => u (z₀ + (r : ℂ) * z)) cylEnd P ε := by
  sorry

end FiniteEnergyPlane
