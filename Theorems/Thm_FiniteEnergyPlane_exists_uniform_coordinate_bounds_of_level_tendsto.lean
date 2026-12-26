import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Uniform bounds in the symplectizations of converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`, with
strictly star-shaped levels. For every `A` there are a compact set `K` not containing `0` and `M` such that for large `k`, every
`y ≠ 0` with `|aCoord (Hs k) y| ≤ A` lies in `K`, and `‖Du(z)‖ ≤ M · gradNorm (Hs k) u z` whenever `|aCoord (Hs k) (u z)| ≤ A`. -/
theorem exists_uniform_coordinate_bounds_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (A : ℝ) :
    ∃ K : Set (V n), IsCompact K ∧ K ⊆ {y | y ≠ 0} ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
      (∀ y : V n, y ≠ 0 → |aCoord (Hs k) y| ≤ A → y ∈ K) ∧
      ∀ (u : ℂ → V n) (z : ℂ), DifferentiableAt ℝ u z → u z ≠ 0 → |aCoord (Hs k) (u z)| ≤ A →
        ‖fderiv ℝ u z‖ ≤ M * gradNorm (Hs k) u z := by
  sorry

end FiniteEnergyPlane
