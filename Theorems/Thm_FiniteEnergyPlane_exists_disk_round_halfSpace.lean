import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `e` embed the disk of radius `ρ` into a strictly star-shaped level, and let `1 < r < ρ`. There is a disk `e'`,
embedded on the disk of radius `r` in the round sphere, whose characteristic field there is a smooth positive
multiple of that of `e`, and whose image of that disk lies in an open half-space at distance `1/2` from the origin. -/
theorem exists_disk_round_halfSpace (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) :
    ∃ (e' : ℂ → V 1) (g : ℂ → ℝ) (p : V 1), IsEmbeddedDisk roundH e' r ∧
      ContDiffOn ℝ ∞ g (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z) ∧
      dot p p = 1 ∧ ∀ z ∈ ball (0 : ℂ) r, 1 / 2 < dot p (e' z) := by
  sorry

end FiniteEnergyPlane
