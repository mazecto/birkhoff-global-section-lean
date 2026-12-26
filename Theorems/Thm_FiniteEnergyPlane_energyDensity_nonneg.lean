import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz 2014, § 2.2.1 and (17); Hofer 1993, (42). For a finite-energy `J̃`-holomorphic
curve on an open set `U ⊆ ℂ`, the integrand of `u*d(φ(a) λ)` is nonnegative for every admissible
`φ`, so is the integrand of `u*dλ`, and the `dλ`-energy is at most the Hofer energy. If `U` is
preconnected and the Hofer energy vanishes, `u` is constant on `U`. -/
theorem energyDensity_nonneg {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) :
    (∀ φ : ℝ → ℝ, Admissible φ → ∀ z ∈ U, 0 ≤ energyDensity H φ u z) ∧
      (∀ z ∈ U, 0 ≤ dlambdaDensity H u z) ∧ dlambdaEnergy H U u ≤ energy H U u ∧
      (IsPreconnected U → energy H U u = 0 → ∃ c : V n, ∀ z ∈ U, u z = c) := by
  sorry

end FiniteEnergyPlane
