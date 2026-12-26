import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Logarithmic growth of the `ℝ`-coordinate at a positive end: if `u` is asymptotic at `∞` to the
periodic Reeb orbit `P` of period `T` (in the sense of `IsNondegenerateEnd H u cylInf P 1`), then
there are `d` and `R > 0` with `|a(u(z)) - T log ‖z‖ / (2π) - d| ≤ 1` for all `‖z‖ ≥ R`. -/
theorem exists_abs_aCoord_sub_log_le_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (P : ReebOrbit H) (u : ℂ → V n) (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ d R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      |aCoord H (u z) - P.T * Real.log ‖z‖ / (2 * π) - d| ≤ 1 := by
  sorry

end FiniteEnergyPlane
