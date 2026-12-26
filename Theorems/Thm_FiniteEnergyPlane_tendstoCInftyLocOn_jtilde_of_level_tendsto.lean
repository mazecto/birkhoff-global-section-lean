import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Convergence of the symplectization structures of converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` and
`Js k → J` in `C^∞_loc`, with strictly star-shaped levels and compatible structures. Then `Jtilde (Hs k) (Js k) → Jtilde H J` in
`C^∞_loc(V n \ {0})`. -/
theorem tendstoCInftyLocOn_jtilde_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde (Hs k) (Js k)) (Jtilde H J) {y : V n | y ≠ 0} := by
  sorry

end FiniteEnergyPlane
