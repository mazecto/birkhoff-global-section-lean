import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- An injective continuous plane avoiding `0` and asymptotic to a Reeb orbit at `∞` stays away from
its value at `0` in the symplectization coordinates, outside any ball around `0`. -/
theorem exists_pos_le_aCoord_add_proj_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (u : ℂ → V n) (hu0 : ∀ z, u z ≠ 0)
    (huc : Continuous u) (hui : Function.Injective u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η > 0, ∀ z, ρ ≤ ‖z‖ →
      η ≤ |aCoord H (u z) - aCoord H (u 0)| + ‖proj H (u z) - proj H (u 0)‖ := by
  sorry

end FiniteEnergyPlane
