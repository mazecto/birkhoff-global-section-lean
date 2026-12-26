import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The asymptotic eigenvalue of a fast plane lies below the window. Let `u` be a fast
finite-energy plane with a nondegenerate end at `P`, and let `δ` be such that every eigenvalue of
`A_P` below `δ` has winding at most `1` and every eigenvalue above `δ` has winding at least `2`.
Then `u` has an asymptotic eigenvalue `μ < δ` with an asymptotic eigenvector at `∞`, in the
cylindrical coordinates `cylInf`. -/
theorem exists_hasAsymptoticEigenvector_lt_of_isFastPlane (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (δ : ℝ)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k)) :
    ∃ μ < δ, ∃ v : ℝ → V 1, HasAsymptoticEigenvector H J u cylInf P 1 μ v := by
  sorry

end FiniteEnergyPlane
