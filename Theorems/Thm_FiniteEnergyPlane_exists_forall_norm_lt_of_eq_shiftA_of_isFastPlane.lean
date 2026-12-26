import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Two fast planes over the same orbit meet their translates only in a bounded region, away
from one exceptional translation. Let `u, v` be fast finite-energy planes asymptotic to the same
orbit `P` at `∞` whose `S`-components do not meet `x(ℝ)`. Then there is `τ₀ ∈ ℝ` such that for
every `ε > 0` there is `R` with: whenever `u z = (τ · v)(w)` (`τ · v = shiftA τ v`) and
`|τ - τ₀| ≥ ε`, both `‖z‖ < R` and `‖w‖ < R`. -/
theorem exists_forall_norm_lt_of_eq_shiftA_of_isFastPlane (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u v : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hv : IsFastPlane H J v) (hvP : IsNondegenerateEnd H v cylInf P 1)
    (humiss : ∀ z, proj H (u z) ∉ Set.range P.x) (hvmiss : ∀ z, proj H (v z) ∉ Set.range P.x) :
    ∃ τ₀ : ℝ, ∀ ε > 0, ∃ R : ℝ, ∀ (τ : ℝ) (z w : ℂ), u z = shiftA τ v w → ε ≤ |τ - τ₀| →
      ‖z‖ < R ∧ ‖w‖ < R := by
  sorry

end FiniteEnergyPlane
