import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- (b) Gradient bound near a puncture: `|z| · |∇u(z)| ≤ C` near `0` (bubbling off would produce a
nonconstant finite-energy plane whose positive `dλ`-energy is captured in arbitrarily small
punctured discs about `0`). -/
theorem exists_norm_mul_gradNorm_le_near_puncture {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * gradNorm H u z ≤ C := by
  sorry

end FiniteEnergyPlane
