import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Local structure of the zeros of `π ∂ₛu`: let `u` be a smooth `J̃`-holomorphic map into
`V 1 \ {0}` on an open set `U ⊆ ℂ` and `z₀ ∈ U`. Then on some disc `B(z₀, r) ⊆ U` either `π ∂ₛu`
vanishes identically, or `π ∂ₛu` has no zero in `B(z₀, r) \ {z₀}` and, if `z₀` is a zero, it is
a zero of local index at least `1`. -/
theorem exists_ball_piDs_eq_zero_or_isolated (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u U)
    (hu0 : ∀ z ∈ U, u z ≠ 0) (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ r > (0 : ℝ), ball z₀ r ⊆ U ∧
      ((∀ z ∈ ball z₀ r, piDs H u z = 0) ∨
        ((∀ z ∈ ball z₀ r, z ≠ z₀ → piDs H u z ≠ 0) ∧
          (piDs H u z₀ = 0 → ∃ m : ℤ, 1 ≤ m ∧ HasZeroIndex (piDs H u) z₀ m))) := by
  sorry

end FiniteEnergyPlane
