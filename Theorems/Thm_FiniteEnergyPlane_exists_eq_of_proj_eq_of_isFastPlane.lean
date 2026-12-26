import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), (100), for fast planes. Let `u` be a fast finite-energy plane
asymptotic to `P` at `∞` whose `S`-component `proj H ∘ u` does not meet `x(ℝ)`. Then there is
`R` such that every point `z` with `‖z‖ ≥ R` is the only point of `ℂ` at which `proj H ∘ u` takes
the value `proj H (u z)`. -/
theorem exists_eq_of_proj_eq_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) (hmiss : ∀ z, proj H (u z) ∉ Set.range P.x) :
    ∃ R : ℝ, ∀ z z' : ℂ, R ≤ ‖z‖ → proj H (u z) = proj H (u z') → z = z' := by
  sorry

end FiniteEnergyPlane
