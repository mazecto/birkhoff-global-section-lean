import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `e` embed the disk of radius `r` into the round sphere, and let a closed leaf bound the domain `Ω ∋ z₀`, as in `IsClosedLeafDisk`, such that `e(closure Ω)` lies in an open
half-space not containing the origin. Then no embedded holomorphic disk has a boundary loop in `e(Ω)` that winds once around `e z₀`. -/
theorem not_isEmbeddedHoloDisk_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (p : V 1) (u : ℂ → V 1) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀)
    (hp : ∀ z ∈ closure Ω, 0 < dot p (e z)) : ¬ IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u := by
  sorry

end FiniteEnergyPlane
