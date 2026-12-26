import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, III), § 11. Let the characteristic field of the disk `e` have exactly one zero `z₀` in the disk of radius
`ρ`, in the open unit disk, positive and nicely elliptic, let the unit circle be positively transverse to `ξ`, and
suppose there is no nonconstant periodic leaf in the open unit disk. Then every leaf of the closed unit disk issues from `z₀` and
reaches the unit circle. -/
theorem leavesRadiateFrom_of_hasNicelyEllipticPoint (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ)
    (hρ : 1 < ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (hper : ∀ (σ : ℝ → ℂ) (T : ℝ), IsPeriodicLeaf e σ T → ¬ Set.range σ ⊆ ball 0 1) :
    LeavesRadiateFrom e z₀ := by
  sorry

end FiniteEnergyPlane
