import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Half-disk coordinates at a boundary point of the closed unit disk. For `|z₀| = 1` and `δ > 0` there is a map
`g`, holomorphic at every point of `H = {|w| < 1, Im w ≥ 0}`, with bounded derivative on `H`, mapping `H` into the
`δ`-neighbourhood of `z₀` in the closed unit disk, its interior into the open disk and its real points into the unit
circle, and a right inverse `h` of `g`, smooth near `z₀`, that maps the points of the closed unit disk near `z₀` into
`{|w| ≤ 1/2, Im w ≥ 0}`. -/
theorem exists_halfDisk_coordinate_of_mem_sphere (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (g h : ℂ → ℂ) (C r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g {w : ℂ | ‖w‖ < 1 ∧ 0 ≤ w.im} ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 ≤ w.im → DifferentiableAt ℂ g w ∧ ‖fderiv ℝ g w‖ ≤ C ∧
        g w ∈ closedBall (0 : ℂ) 1 ∧ ‖g w - z₀‖ < δ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 < w.im → g w ∈ ball (0 : ℂ) 1) ∧
      (∀ w : ℂ, ‖w‖ < 1 → w.im = 0 → g w ∈ sphere (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ h (ball z₀ (2 * r)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r → ‖h z‖ ≤ 1 / 2 ∧ 0 ≤ (h z).im ∧ g (h z) = z := by
  sorry

end FiniteEnergyPlane
