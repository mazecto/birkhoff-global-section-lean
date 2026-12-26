import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The radial projections of converging star-shaped levels converge (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`,
with strictly star-shaped levels. Then the scaling functions `y ↦ scaleToS (Hs k) y`, i.e. the `r > 0` with `Hs k (r • y) = 1`,
converge to `scaleToS H` in `C^∞_loc(V n \ {0})`. -/
theorem tendstoCInftyLocOn_scaleToS_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => scaleToS (Hs k)) (scaleToS H) {y : V n | y ≠ 0} := by
  sorry

end FiniteEnergyPlane
