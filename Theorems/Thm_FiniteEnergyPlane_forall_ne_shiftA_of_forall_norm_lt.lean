import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Translations of one immersed fast plane against another. Let `u, v` be fast finite-energy
planes that are immersions, and let `τ₀ ∈ ℝ` be such that for every `ε > 0` the intersections
`u z = (τ · v)(w)` with `|τ - τ₀| ≥ ε` all have `z, w` in a fixed ball. Then `u` meets no
translate `τ · v = shiftA τ v` with `τ > τ₀`. -/
theorem forall_ne_shiftA_of_forall_norm_lt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u v : ℂ → V 1)
    (hu : IsFastPlane H J u) (hv : IsFastPlane H J v)
    (hui : ∀ z, Function.Injective (fderiv ℝ u z)) (hvi : ∀ w, Function.Injective (fderiv ℝ v w))
    (τ₀ : ℝ)
    (hF : ∀ ε > 0, ∃ R : ℝ, ∀ (τ : ℝ) (z w : ℂ), u z = shiftA τ v w → ε ≤ |τ - τ₀| →
      ‖z‖ < R ∧ ‖w‖ < R) :
    ∀ τ > τ₀, ∀ z w : ℂ, u z ≠ shiftA τ v w := by
  sorry

end FiniteEnergyPlane
