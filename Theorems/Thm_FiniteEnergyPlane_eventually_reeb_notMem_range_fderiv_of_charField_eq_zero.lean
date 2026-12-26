import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Near a point where its characteristic field vanishes, an embedded disk in `S` is transverse to
the Reeb field: if `charField e z₀ = 0` for a point `z₀` of the embedded disk `e`, then for all `z`
close to `z₀` the Reeb vector `R(e z)` does not lie in the image of `De(z)`. -/
theorem eventually_reeb_notMem_range_fderiv_of_charField_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) (h0 : charField e z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, reeb H (e z) ∉ Set.range (fderiv ℝ e z) := by
  sorry

end FiniteEnergyPlane
