import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Gradient bound of a finite-energy plane in cylindrical coordinates (Hofer 1993, Prop. 30,
p. 537). For a finite-energy `J̃`-holomorphic plane `u`, the quantity `|z| · |∇u(z)|`, with the
`ℝ`-invariant norm `gradNorm`, is bounded on `ℂ`. -/
theorem exists_norm_mul_gradNorm_le_of_plane {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J Set.univ u) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ * gradNorm H u z ≤ C := by
  sorry

end FiniteEnergyPlane
