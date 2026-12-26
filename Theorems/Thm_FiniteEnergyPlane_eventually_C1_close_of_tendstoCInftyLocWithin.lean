import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter

/-- If `v k → u` in `C^∞` on the closed unit disk (derivatives within the disk), then for every `δ > 0`,
eventually `v k` and its derivative within the disk are uniformly `δ`-close to `u` and its derivative on the
closed disk. -/
theorem eventually_C1_close_of_tendstoCInftyLocWithin (v : ℕ → ℂ → V 1) (u : ℂ → V 1)
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖v k z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ (v k) (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
