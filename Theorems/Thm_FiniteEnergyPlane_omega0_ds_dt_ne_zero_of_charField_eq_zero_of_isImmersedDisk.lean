import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- At a zero of its characteristic field in the disk of radius `ρ`, a disk immersed into a strictly star-shaped level has nonzero area density. -/
theorem omega0_ds_dt_ne_zero_of_charField_eq_zero_of_isImmersedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsImmersedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (h0 : charField e z = 0) : omega0 (ds e z) (dt e z) ≠ 0 := by
  sorry

end FiniteEnergyPlane
