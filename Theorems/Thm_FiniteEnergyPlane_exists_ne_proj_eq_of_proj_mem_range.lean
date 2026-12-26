import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A fast plane whose `S`-component meets its asymptotic orbit has a double point in `S`. Let
`u` be a fast finite-energy plane asymptotic to `P` at `∞` with `proj H (u z₀) ∈ x(ℝ)` for some
`z₀`. Then there are `z ≠ w` with `proj H (u z) = proj H (u w)`. -/
theorem exists_ne_proj_eq_of_proj_mem_range (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) (z₀ : ℂ)
    (hz₀ : proj H (u z₀) ∈ Set.range P.x) :
    ∃ z w : ℂ, z ≠ w ∧ proj H (u z) = proj H (u w) := by
  sorry

end FiniteEnergyPlane
