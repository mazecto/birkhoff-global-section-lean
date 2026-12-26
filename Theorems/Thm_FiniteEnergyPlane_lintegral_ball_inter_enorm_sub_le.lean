import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Let `p > 2`. There is `C₀` such that every `C¹` function `u` on the closed unit disk `D`
satisfies, for `x ∈ D` and `r > 0`,
`∫_{B(x,r) ∩ D°} |u z - u x| dz ≤ C₀ r^{3 - 2/p} ‖Du‖_{L^p(D°)}`. -/
theorem lintegral_ball_inter_enorm_sub_le (p : ℝ) (hp : 2 < p) :
    ∃ C₀ : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ r : ℝ, 0 < r →
        ∫⁻ z in ball x r ∩ ball 0 1, ‖u z - u x‖ₑ ≤
          C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) *
            eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  sorry

end FiniteEnergyPlane
