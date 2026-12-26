import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- If the characteristic field of `e'` is a smooth positive multiple of that of `e` on the disk of radius `r`, and a closed leaf of `e` bounds `Ω` as in
`IsClosedLeafDisk`, then so does a closed leaf of `e'`, with the same `Ω` and `z₀`. -/
theorem exists_isClosedLeafDisk_of_charField_eq_smul (e e' : ℂ → V 1) (g : ℂ → ℝ) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ)
    (Ω : Set ℂ) (z₀ : ℂ) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e') (hg : ContDiffOn ℝ ∞ g (ball 0 r))
    (hgV : ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z)
    (hD : IsClosedLeafDisk e r σ T Ω z₀) : ∃ σ' T', IsClosedLeafDisk e' r σ' T' Ω z₀ := by
  sorry

end FiniteEnergyPlane
