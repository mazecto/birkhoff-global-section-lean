import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Coincidences of a fast plane with its bounded nontrivial translates stay in a compact set.
Let `u` be a fast finite-energy plane asymptotic to `P` at `∞`. For every `C` there is `R` such
that whenever `u z = (τ · u) w` with `τ ≠ 0` and `|τ| ≤ C`, both `‖z‖ < R` and `‖w‖ < R`. -/
theorem exists_forall_norm_lt_of_eq_shiftA_self (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∀ C : ℝ, ∃ R : ℝ, ∀ (τ : ℝ) (z w : ℂ), u z = shiftA τ u w → τ ≠ 0 → |τ| ≤ C →
      ‖z‖ < R ∧ ‖w‖ < R := by
  sorry

end FiniteEnergyPlane
