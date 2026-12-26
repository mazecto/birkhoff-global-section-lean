import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A periodic Reeb orbit lying in an embedded disk misses the points where the Reeb field is
transverse to the disk: if `e` embeds a disk of radius `ρ > 1` into `S`, the periodic orbit `Q` lies
in `e(D̄)`, and `R(e z) ∉ im De(z)` at a point `z` of the closed unit disk, then `e z` is not on `Q`. -/
theorem notMem_range_reebOrbit_of_reeb_notMem_range_fderiv (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Q : ReebOrbit H) (hQ : Set.range Q.x ⊆ e '' closedBall 0 1) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) (hR : reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    e z ∉ Set.range Q.x := by
  sorry

end FiniteEnergyPlane
