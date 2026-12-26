import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Convergence of the symplectization coordinates of converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`,
with strictly star-shaped levels. Then the radial projections `proj (Hs k)` and the coordinates `aCoord (Hs k)` converge to
`proj H` and `aCoord H` in `C^∞_loc(V n \ {0})`. -/
theorem tendstoCInftyLocOn_proj_aCoord_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => proj (Hs k)) (proj H) {y : V n | y ≠ 0} ∧
      JHolomorphic.TendstoCInftyLocOn (fun k => aCoord (Hs k)) (aCoord H) {y : V n | y ≠ 0} := by
  sorry

end FiniteEnergyPlane
