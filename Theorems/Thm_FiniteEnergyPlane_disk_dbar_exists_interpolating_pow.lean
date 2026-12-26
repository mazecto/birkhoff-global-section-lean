import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For `k ≥ 0`, every smooth `f` on the closed unit disk `D`, `k` distinct points `z₁, …, z_k` of
the open disk, values `c₁, …, c_k ∈ ℂ` and `r ∈ ℝ`, there is a smooth `w` on `D` with
`∂ₛw + i ∂ₜw = f` in the open disk, `w(ζ) ∈ ℝ ζ^k` for `|ζ| = 1`, `w(z_j) = c_j` and `w(1) = r`. -/
theorem disk_dbar_exists_interpolating_pow (k : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ = f ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∃ s : ℝ, w ζ = s • ζ ^ k) ∧
      (∀ j, w (z j) = c j) ∧ w 1 = r := by
  sorry

end FiniteEnergyPlane
